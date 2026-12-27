(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Work on the machine code before its registers are chosen (section 11.7, pipeline step 4):
   loads read where they are used, and copies between registers that never hold different values
   at once removed by making the two one register.

   Two virtual registers can be one when neither is written while the other still holds a value
   that will be read, the copy between them aside. That is checked against exact liveness, one
   instruction at a time, so a loop counter and its next value, or a sum and what is added to it,
   end as a single register changed in place. *)

open Mach
module X = X86

let bw = 62
let bs_make n = Array.make ((n + bw - 1) / bw + 1) 0
let bs_set s i = s.(i / bw) <- s.(i / bw) lor (1 lsl (i mod bw))
let bs_clear s i = s.(i / bw) <- s.(i / bw) land lnot (1 lsl (i mod bw))
let bs_mem s i = s.(i / bw) land (1 lsl (i mod bw)) <> 0

(* the blocks of a function's machine code: where each starts, and which follow which *)
let blocks (code : mi array) : int array * int list array =
  let n = Array.length code in
  let leader = Array.make (n + 1) false in
  leader.(0) <- true;
  let label_at = Hashtbl.create 64 in
  Array.iteri (fun k mi ->
      match mi.ins with
      | X.Label l -> leader.(k) <- true; Hashtbl.replace label_at l k
      | X.Jmp _ | X.Jcc _ | X.Ret | X.Ud2 | X.JmpInd _ -> leader.(k + 1) <- true
      | _ -> ()) code;
  let starts = ref [] in
  for k = n - 1 downto 0 do if leader.(k) then starts := k :: !starts done;
  let starts = Array.of_list !starts in
  let nb = Array.length starts in
  let block_of = Array.make (n + 1) 0 in
  Array.iteri (fun b s -> let e = if b + 1 < nb then starts.(b + 1) else n in for k = s to e - 1 do block_of.(k) <- b done) starts;
  let bend b = if b + 1 < nb then starts.(b + 1) else n in
  let succs b =
    let e = bend b in
    if e = starts.(b) then (if b + 1 < nb then [ b + 1 ] else [])
    else
      match code.(e - 1).ins with
      | X.Jmp l -> [ block_of.(Hashtbl.find label_at l) ]
      | X.Jcc (_, l) -> block_of.(Hashtbl.find label_at l) :: (if b + 1 < nb then [ b + 1 ] else [])
      | X.Ret | X.Ud2 | X.JmpInd _ -> []
      | _ -> if b + 1 < nb then [ b + 1 ] else [] in
  (starts, Array.init nb succs)

(* ---- loads read where they are used ---- *)

let writes_memory (i : X.insn) : bool =
  match i with
  | X.Mov (_, X.Mem _, _) | X.Alu ((X.Add | X.Or | X.Adc | X.Sbb | X.And | X.Sub | X.Xor), _, X.Mem _, _)
  | X.Neg (_, X.Mem _) | X.Not (_, X.Mem _) | X.Sh (_, _, X.Mem _) | X.ShImm (_, _, X.Mem _, _) | X.Setcc (_, X.Mem _)
  | X.LockXadd _ | X.Call _ | X.CallInd _ | X.Push _ | X.Pop _ | X.Fmov (_, X.Mem _, _) | X.Vmov (X.Mem _, _) | X.RepMovsb | X.RepStosb -> true
  | _ -> false

let ends_block (i : X.insn) : bool =
  match i with X.Label _ | X.Jmp _ | X.Jcc _ | X.Ret | X.Ud2 | X.JmpInd _ -> true | _ -> false

(* A register loaded from memory and read once, by an instruction that can read memory itself,
   with nothing between the two that writes memory or changes the address: the instruction reads
   the memory and the load goes. *)
let fold_loads (nreg : int) (code : mi array) : mi array =
  let n = Array.length code in
  let ndef = Array.make nreg 0 and nuse = Array.make nreg 0 in
  Array.iter (fun mi ->
      let u, d = du mi.ins in
      List.iter (fun x -> if x >= 32 then nuse.(x) <- nuse.(x) + 1) u;
      List.iter (fun x -> if x >= 32 then ndef.(x) <- ndef.(x) + 1) d) code;
  let dead = Array.make n false in
  for k = 0 to n - 1 do
    let cand =
      match code.(k).ins with
      | X.Mov (((X.L | X.Q) as s), X.Reg t, X.Mem m) when t >= 32 && ndef.(t) = 1 && nuse.(t) = 1 && not code.(k).keep -> Some (t, m, `Int s)
      | X.Fmov (z, X.Reg t, X.Mem m) when t >= 32 && ndef.(t) = 1 && nuse.(t) = 1 -> Some (t, m, `Float z)
      | _ -> None in
    match cand with
    | None -> ()
    | Some (t, m, kind) ->
        let addr = mem_regs m in
        let j = ref (k + 1) and go = ref true in
        while !go && !j < n && !j <= k + 12 do
          let mi = code.(!j) in
          if dead.(!j) then incr j
          else begin
            let u, d = du mi.ins in
            if List.mem t u then begin
              go := false;
              let src = X.Mem m in
              let folded =
                match kind, mi.ins with
                | `Int s, X.Alu (op, s', X.Reg a, X.Reg b) when b = t && a <> t && s = s' -> Some (X.Alu (op, s, X.Reg a, src))
                | `Int s, X.Alu (X.Cmp, s', X.Reg a, ((X.Imm _ | X.Reg _) as o)) when a = t && s = s' && o <> X.Reg t -> Some (X.Alu (X.Cmp, s, src, o))
                | `Int s, X.Test (s', X.Reg a, X.Reg b) when a = t && b = t && s = s' -> Some (X.Alu (X.Cmp, s, src, X.Imm 0L))
                | `Int s, X.Imul (s', a, X.Reg b) when b = t && a <> t && s = s' -> Some (X.Imul (s, a, src))
                | `Int s, X.Imul3 (s', a, X.Reg b, c) when b = t && s = s' -> Some (X.Imul3 (s, a, src, c))
                | `Int s, X.Cmov (c, s', a, X.Reg b) when b = t && a <> t && s = s' -> Some (X.Cmov (c, s, a, src))
                | `Int s, X.Cvtsi2f (z, s', a, X.Reg b) when b = t && s = s' -> Some (X.Cvtsi2f (z, s, a, src))
                | `Int X.Q, X.Mov (X.Q, X.Reg a, X.Reg b) when b = t && a < 32 -> Some (X.Mov (X.Q, X.Reg a, src))
                | `Float z, X.Fop (op, z', a, X.Reg b) when b = t && a <> t && z = z' -> Some (X.Fop (op, z, a, src))
                | `Float z, X.Fcmp (z', a, X.Reg b) when b = t && a <> t && z = z' -> Some (X.Fcmp (z, a, src))
                | `Float z, X.Cvttf2si (z', s, a, X.Reg b) when b = t && z = z' -> Some (X.Cvttf2si (z, s, a, src))
                | `Float z, X.Cvtf2f (z', a, X.Reg b) when b = t && z = z' -> Some (X.Cvtf2f (z, a, src))
                | _ -> None in
              (match folded with
               | Some i when not mi.keep || (match i with X.Alu _ | X.Imul _ -> true | _ -> false) ->
                   code.(!j) <- { mi with ins = i };
                   dead.(k) <- true
               | _ -> ())
            end
            else if ends_block mi.ins || writes_memory mi.ins || List.exists (fun x -> List.mem x addr) (d @ mi.xdef) then go := false
            else incr j
          end
        done
  done;
  Array.of_list (List.filteri (fun k _ -> not dead.(k)) (Array.to_list code))

(* ---- copies ---- *)

(* one round of merging; None when nothing could be merged *)
let round (f : Ir.func) (code : mi array) : mi array option =
  let n = Array.length code in
  let nv = f.Ir.vty.Ir.len in
  let ty x = Ir.get f.Ir.vty (x - 32) in
  let partners = Array.make (nv + 1) [] in
  let cands = ref [] in
  let copy_of (mi : mi) =
    if mi.keep then None
    else
      match mi.ins with
      | X.Mov (_, X.Reg a, X.Reg b) | X.Fmov (_, X.Reg a, X.Reg b) when a >= 32 && b >= 32 && a <> b && Ir.is_float (ty a) = Ir.is_float (ty b) && (ty a = Ir.V128) = (ty b = Ir.V128) -> Some (a, b)
      | _ -> None in
  Array.iter (fun mi ->
      match copy_of mi with
      | Some (a, b) ->
          cands := (mi.freq, a, b) :: !cands;
          if not (List.mem b partners.(a - 32)) then partners.(a - 32) <- b :: partners.(a - 32);
          if not (List.mem a partners.(b - 32)) then partners.(b - 32) <- a :: partners.(b - 32)
      | None -> ()) code;
  if !cands = [] then None
  else begin
    let starts, succ = blocks code in
    let nb = Array.length starts in
    let bend b = if b + 1 < nb then starts.(b + 1) else n in
    let gen = Array.init nb (fun _ -> bs_make nv) and kill = Array.init nb (fun _ -> bs_make nv) in
    let live_in = Array.init nb (fun _ -> bs_make nv) and live_out = Array.init nb (fun _ -> bs_make nv) in
    for b = 0 to nb - 1 do
      for k = starts.(b) to bend b - 1 do
        let u, d = du code.(k).ins in
        List.iter (fun x -> if x >= 32 && not (bs_mem kill.(b) (x - 32)) then bs_set gen.(b) (x - 32)) u;
        List.iter (fun x -> if x >= 32 then bs_set kill.(b) (x - 32)) d
      done
    done;
    let changed = ref true in
    while !changed do
      changed := false;
      for b = nb - 1 downto 0 do
        let out = live_out.(b) in
        List.iter (fun s -> let li = live_in.(s) in Array.iteri (fun w x -> out.(w) <- out.(w) lor x) li) succ.(b);
        let li = live_in.(b) in
        Array.iteri (fun w o ->
            let v = gen.(b).(w) lor (o land lnot kill.(b).(w)) in
            if v <> li.(w) then begin li.(w) <- v; changed := true end) out
      done
    done;
    (* pairs that hold different values at once *)
    let bad = Hashtbl.create 64 in
    for b = 0 to nb - 1 do
      let live = Array.copy live_out.(b) in
      for k = bend b - 1 downto starts.(b) do
        let mi = code.(k) in
        let u, d = du mi.ins in
        let from = (match copy_of mi with Some (_, s) -> s | None -> -1) in
        List.iter (fun x ->
            if x >= 32 then
              List.iter (fun p -> if p <> from && p <> x && bs_mem live (p - 32) then Hashtbl.replace bad (min x p, max x p) ()) partners.(x - 32)) d;
        List.iter (fun x -> if x >= 32 then bs_clear live (x - 32)) d;
        List.iter (fun x -> if x >= 32 then bs_set live (x - 32)) u
      done
    done;
    (* the copies that run most often first; a register joins one merge a round *)
    let taken = Array.make (nv + 1) false in
    let into = Array.make (nv + 1) (-1) in
    let merged = ref 0 in
    List.iter (fun (_, a, b) ->
        if not taken.(a - 32) && not taken.(b - 32) && not (Hashtbl.mem bad (min a b, max a b)) then begin
          taken.(a - 32) <- true; taken.(b - 32) <- true;
          (* the one that is left is the wider of the two *)
          let wide x = (match ty x with Ir.I64 | Ir.F64 | Ir.V128 -> true | _ -> false) in
          let keep, gone = if wide a || not (wide b) then (a, b) else (b, a) in
          into.(gone - 32) <- keep;
          incr merged
        end) (List.sort (fun (x, _, _) (y, _, _) -> compare y x) !cands);
    if !merged = 0 then None
    else begin
      let g x = if x >= 32 && into.(x - 32) >= 0 then into.(x - 32) else x in
      let out = ref [] in
      Array.iter (fun mi ->
          let i = map_regs g mi.ins in
          let self = (match i with X.Mov (_, X.Reg a, X.Reg b) | X.Fmov (_, X.Reg a, X.Reg b) -> a = b && not mi.keep | _ -> false) in
          if not self then out := { mi with ins = i } :: !out) code;
      Some (Array.of_list (List.rev !out))
    end
  end

let run (f : Ir.func) (code : mi array) : mi array =
  let code = ref (fold_loads (32 + f.Ir.vty.Ir.len) code) in
  let rounds = ref 0 and go = ref true in
  while !go && !rounds < 10 do
    incr rounds;
    match round f !code with
    | Some c -> code := c
    | None -> go := false
  done;
  !code
