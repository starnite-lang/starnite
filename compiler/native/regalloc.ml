(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Register allocation by linear scan, frame layout, and the final instruction list (section 11.7,
   pipeline step 4).

   Every virtual register gets one interval, from where it first lives to where it last does, and
   either one machine register for all of it or a place in the frame. Machine registers that
   instructions name outright (arguments, results, the operands of a division or a shift) and the
   registers a call destroys are busy over their own stretches, which an interval must miss to
   take that register. A register that lives in the frame is read or written in place where the
   instruction allows, and otherwise passes through one of four registers kept aside: r10, r11,
   xmm14 and xmm15. *)

open Mach
module X = X86

(* ---- sets of small integers ---- *)

let bw = 62
let bs_make n = Array.make ((n + bw - 1) / bw + 1) 0
let bs_set s i = s.(i / bw) <- s.(i / bw) lor (1 lsl (i mod bw))
let bs_clear s i = s.(i / bw) <- s.(i / bw) land lnot (1 lsl (i mod bw))
let bs_mem s i = s.(i / bw) land (1 lsl (i mod bw)) <> 0
let bs_iter f s =
  Array.iteri (fun w x ->
      if x <> 0 then
        for b = 0 to bw - 1 do
          if x land (1 lsl b) <> 0 then f ((w * bw) + b)
        done) s

type interval = {
  vreg : int;
  mutable start : int;
  mutable stop : int;
  mutable weight : float;
  mutable phys : int;
  mutable spilled : bool;
  mutable hints : int list;
}

let int_order = [| X.rax; X.rcx; X.rdx; X.rsi; X.rdi; X.r8; X.r9; X.rbx; X.r12; X.r13; X.r14; X.r15; X.rbp |]
let float_order = Array.init 14 X.xmm
let int_scratch = [| X.r10; X.r11 |]
let float_scratch = [| X.xmm 14; X.xmm 15 |]

let run (m : Isel.mfunc) : X.insn list =
  let f = m.Isel.mf in
  let is_float v = Ir.is_float (Ir.get f.Ir.vty (v - 32)) in
  let natural v = if Ir.get f.Ir.vty (v - 32) = Ir.I64 then X.Q else X.L in
  let fnatural v = if Ir.get f.Ir.vty (v - 32) = Ir.F32 then X.FS else X.FD in
  let is_vec v = v >= 32 && Ir.get f.Ir.vty (v - 32) = Ir.V128 in
  (* a register of the SSE kind to or from its place in the frame *)
  let fload p v (m : X.opnd) = if is_vec v then X.Vmov (X.Reg p, m) else X.Fmov (fnatural v, X.Reg p, m) in
  let fstore v p (m : X.opnd) = if is_vec v then X.Vmov (m, X.Reg p) else X.Fmov (fnatural v, m, X.Reg p) in
  let nreg = 32 + f.Ir.vty.Ir.len in
  (* ---- instructions whose results nobody reads ---- *)
  let code = Array.copy m.Isel.code in
  let n = Array.length code in
  let alive = Array.make n true in
  let count = Array.make nreg 0 in
  let plain k = removable code.(k).ins && not code.(k).keep in
  let uses_of k =
    let u, d = du code.(k).ins in
    let d = List.filter (fun x -> x >= 32) d in
    if plain k then List.filter (fun x -> x >= 32 && not (List.mem x d)) u else List.filter (fun x -> x >= 32) u in
  for k = 0 to n - 1 do List.iter (fun x -> count.(x) <- count.(x) + 1) (uses_of k) done;
  for _ = 1 to 2 do
    for k = n - 1 downto 0 do
      if alive.(k) && plain k then begin
        let _, d = du code.(k).ins in
        if d <> [] && List.for_all (fun x -> x >= 32 && count.(x) = 0) d then begin
          alive.(k) <- false;
          List.iter (fun x -> count.(x) <- count.(x) - 1) (uses_of k)
        end
      end
    done
  done;
  let code = Array.of_list (List.filteri (fun k _ -> alive.(k)) (Array.to_list code)) in
  let n = Array.length code in
  (* ---- blocks of the machine code ---- *)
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
  (* ---- which registers live across blocks ---- *)
  let home = Array.make nreg (-1) and global = Array.make nreg false in
  let defined = Array.make nreg (-1) in
  for k = 0 to n - 1 do
    let b = block_of.(k) in
    let u, d = du code.(k).ins in
    List.iter (fun x ->
        if x >= 32 then begin
          if home.(x) < 0 then home.(x) <- b else if home.(x) <> b then global.(x) <- true;
          if defined.(x) <> b then global.(x) <- true
        end) u;
    List.iter (fun x ->
        if x >= 32 then begin
          if home.(x) < 0 then home.(x) <- b else if home.(x) <> b then global.(x) <- true;
          defined.(x) <- b
        end) d
  done;
  let gidx = Array.make nreg (-1) and gcount = ref 0 in
  let gname = ref [] in
  for x = 32 to nreg - 1 do if global.(x) then begin gidx.(x) <- !gcount; incr gcount; gname := x :: !gname end done;
  let gname = Array.of_list (List.rev !gname) in
  let ng = !gcount in
  let gen = Array.init nb (fun _ -> bs_make ng) and kill = Array.init nb (fun _ -> bs_make ng) in
  let live_in = Array.init nb (fun _ -> bs_make ng) and live_out = Array.init nb (fun _ -> bs_make ng) in
  for b = 0 to nb - 1 do
    for k = starts.(b) to bend b - 1 do
      let u, d = du code.(k).ins in
      List.iter (fun x -> if x >= 32 && global.(x) && not (bs_mem kill.(b) gidx.(x)) then bs_set gen.(b) gidx.(x)) u;
      List.iter (fun x -> if x >= 32 && global.(x) then bs_set kill.(b) gidx.(x)) d
    done
  done;
  let succ = Array.init nb succs in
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
  (* ---- intervals ---- *)
  let iv = Array.make nreg None in
  let touch x pos w =
    match iv.(x) with
    | Some i -> if pos < i.start then i.start <- pos; if pos > i.stop then i.stop <- pos; i.weight <- i.weight +. w
    | None -> iv.(x) <- Some { vreg = x; start = pos; stop = pos; weight = w; phys = -1; spilled = false; hints = [] } in
  let hint a b = match iv.(a) with Some i -> i.hints <- b :: i.hints | None -> () in
  let fixed : (int * int) list array = Array.make 32 [] in
  let calls = ref [] in                       (* each call: its place and how often it runs *)
  for b = 0 to nb - 1 do
    let s = starts.(b) and e = bend b in
    if e > s then begin
      bs_iter (fun g -> touch gname.(g) (2 * s) 0.0) live_in.(b);
      bs_iter (fun g -> touch gname.(g) (2 * (e - 1) + 1) 0.0) live_out.(b);
      let live_end = Array.make 32 (-1) in
      for k = e - 1 downto s do
        let mi = code.(k) in
        let u, d = du mi.ins in
        let w = mi.freq in
        let is_call = (match mi.ins with X.Call _ | X.CallInd _ -> true | _ -> false) in
        (* a call that does not come back leaves nothing to bring back after it *)
        if is_call && not (k + 1 < n && code.(k + 1).ins = X.Ud2) then calls := (2 * k + 1, w) :: !calls;
        List.iter (fun x ->
            if x >= 32 then touch x (2 * k + 1) w
            else begin
              (* a register a call destroys is busy there only if what the call left in it is read;
                 otherwise whoever holds it across the call saves it around the call *)
              if live_end.(x) >= 0 then fixed.(x) <- (2 * k + 1, live_end.(x)) :: fixed.(x)
              else if not is_call then fixed.(x) <- (2 * k + 1, 2 * k + 1) :: fixed.(x);
              live_end.(x) <- -1
            end) (d @ mi.xdef);
        List.iter (fun x -> if x >= 32 then touch x (2 * k) w else if live_end.(x) < 0 then live_end.(x) <- 2 * k) (u @ mi.xuse)
      done;
      for x = 0 to 31 do if live_end.(x) >= 0 then fixed.(x) <- (2 * s, live_end.(x)) :: fixed.(x) done
    end
  done;
  for k = 0 to n - 1 do
    match code.(k).ins with
    | X.Mov (_, X.Reg a, X.Reg b) | X.Fmov (_, X.Reg a, X.Reg b) ->
        if a >= 32 then hint a b;
        if b >= 32 then hint b a
    | _ -> ()
  done;
  (* The calls each register lives across, exactly: an interval is one stretch from a register's
     first place to its last, and may pass calls the register holds nothing over. *)
  let across : (int * float) list array = Array.make nreg [] in       (* by register: the calls, and how often each runs *)
  let at_call : (int, int list) Hashtbl.t = Hashtbl.create 16 in       (* by call: the registers *)
  let lv = Array.make nreg false in
  for b = 0 to nb - 1 do
    let s = starts.(b) and e = bend b in
    let has_call = ref false in
    for k = s to e - 1 do
      match code.(k).ins with
      | (X.Call _ | X.CallInd _) when not (k + 1 < n && code.(k + 1).ins = X.Ud2) -> has_call := true
      | _ -> ()
    done;
    if !has_call then begin
      let live = Hashtbl.create 32 in
      let add x = if not lv.(x) then begin lv.(x) <- true; Hashtbl.replace live x () end in
      let del x = if lv.(x) then begin lv.(x) <- false; Hashtbl.remove live x end in
      bs_iter (fun g -> add gname.(g)) live_out.(b);
      for k = e - 1 downto s do
        let mi = code.(k) in
        let u, d = du mi.ins in
        (match mi.ins with
         | (X.Call _ | X.CallInd _) when not (k + 1 < n && code.(k + 1).ins = X.Ud2) ->
             let l = Hashtbl.fold (fun x () acc -> x :: acc) live [] in
             Hashtbl.replace at_call k l;
             List.iter (fun x -> across.(x) <- (k, mi.freq) :: across.(x)) l
         | _ -> ());
        List.iter (fun x -> if x >= 32 then del x) d;
        List.iter (fun x -> if x >= 32 then add x) u
      done;
      Hashtbl.iter (fun x () -> lv.(x) <- false) live
    end
  done;
  let fixed = Array.map (fun l -> Array.of_list (List.sort compare l)) fixed in
  (* whether a machine register is free of its own uses over all of [s, e] *)
  let fixed_free p s e =
    let a = fixed.(p) in
    let lo = ref 0 and hi = ref (Array.length a) in
    (* the first stretch that ends at or after s *)
    while !lo < !hi do
      let mid = (!lo + !hi) / 2 in
      if snd a.(mid) < s then lo := mid + 1 else hi := mid
    done;
    (* stretches of one register never overlap, so they are in order of their ends too *)
    !lo >= Array.length a || fst a.(!lo) > e in
  let calls = Array.of_list (List.sort compare !calls) in
  (* the calls an interval lives across: the first of them, and one past the last *)
  let crossed (i : interval) : int * int =
    let first_after pos =
      let lo = ref 0 and hi = ref (Array.length calls) in
      while !lo < !hi do
        let mid = (!lo + !hi) / 2 in
        if fst calls.(mid) <= pos then lo := mid + 1 else hi := mid
      done;
      !lo in
    let a = first_after i.start in
    let b = ref a in
    while !b < Array.length calls && fst calls.(!b) < i.stop do incr b done;
    (a, !b) in
  let is_callee_saved p = List.mem p callee_saved in
  let intervals = List.sort (fun a b -> compare (a.start, a.stop) (b.start, b.stop)) (List.filter_map (fun x -> x) (Array.to_list iv)) in
  let holder : interval option array = Array.make 32 None in
  let active = ref [] in
  let used = Array.make 32 false in
  List.iter (fun cur ->
      active := List.filter (fun a ->
          if a.stop < cur.start then begin (if a.phys >= 0 then holder.(a.phys) <- None); false end else true) !active;
      let fl = is_float cur.vreg in
      let order = if fl then float_order else int_order in
      let ok p = holder.(p) = None && fixed_free p cur.start cur.stop in
      (* what holding a register costs beyond the register itself: saved and brought back around
         each call lived across, or, for one the callee must preserve, pushed and popped once *)
      let around = ref 0.0 in
      List.iter (fun (_, w) -> around := !around +. 2.0 *. w) across.(cur.vreg);
      let price p = if is_callee_saved p then (if used.(p) then 0.0 else 2.0) else !around in
      let best = ref (-1) and best_price = ref infinity in
      Array.iter (fun p -> if ok p && price p < !best_price then begin best := p; best_price := price p end) order;
      let hinted =
        List.find_map (fun h ->
            let p = if h < 32 then h else (match iv.(h) with Some i -> i.phys | None -> -1) in
            if p >= 0 && Array.exists (fun q -> q = p) order && ok p && price p <= !best_price +. 0.5 then Some p else None) cur.hints in
      let choice = match hinted with Some p -> p | None -> !best in
      let choice = if choice >= 0 && price choice > cur.weight && cur.weight > 0.0 then -1 else choice in
      if choice >= 0 then begin
        cur.phys <- choice; holder.(choice) <- Some cur; used.(choice) <- true; active := cur :: !active
      end else begin
        (* nothing free, or nothing worth its price: the cheapest of this one and the holders it
           could replace goes to the frame *)
        let victim = ref None in
        List.iter (fun a ->
            if a.phys >= 0 && is_float a.vreg = fl && fixed_free a.phys cur.start cur.stop && price a.phys <= cur.weight then
              match !victim with
              | Some v when v.weight <= a.weight -> ()
              | _ -> victim := Some a) !active;
        match !victim with
        | Some v when v.weight < cur.weight ->
            let p = v.phys in
            v.phys <- -1; v.spilled <- true;
            active := List.filter (fun a -> a != v) !active;
            cur.phys <- p; holder.(p) <- Some cur; active := cur :: !active
        | _ -> cur.spilled <- true
      end) intervals;
  (* ---- the frame ---- *)
  let nslots = f.Ir.slots.Ir.len in
  let spill_slot = Array.make nreg (-1) in
  let extra = ref [] in
  (* the registers to save before each call and bring back after it *)
  let saves : (int, interval list) Hashtbl.t = Hashtbl.create 16 in
  List.iter (fun i ->
      if i.phys >= 0 && not (is_callee_saved i.phys) then begin
        List.iter (fun (k, _) -> Hashtbl.replace saves k (i :: (try Hashtbl.find saves k with Not_found -> []))) across.(i.vreg);
        if across.(i.vreg) <> [] then begin spill_slot.(i.vreg) <- nslots + List.length !extra; extra := i.vreg :: !extra end
      end) intervals;
  List.iter (fun i -> if i.spilled then begin spill_slot.(i.vreg) <- nslots + List.length !extra; extra := i.vreg :: !extra end) intervals;
  let total = nslots + List.length !extra in
  let slot_off = Array.make (max 1 total) 0 in
  let off = ref m.Isel.out_size in
  for s = 0 to nslots - 1 do
    let sl = Ir.get f.Ir.slots s in
    if sl.Ir.ssize > 0 then begin
      let a = max 1 (min 16 sl.Ir.salign) in
      let a = if sl.Ir.ssize >= 16 then 16 else if sl.Ir.ssize >= 8 then max a 8 else a in
      off := (!off + a - 1) / a * a;
      slot_off.(s) <- !off;
      off := !off + sl.Ir.ssize
    end
  done;
  off := (!off + 7) / 8 * 8;
  List.iteri (fun k v -> slot_off.(nslots + k) <- !off; off := !off + (if is_vec v then 16 else 8)) (List.rev !extra);
  let saved = List.filter (fun p -> used.(p)) callee_saved in
  let npush = List.length saved in
  let frame = ref ((!off + 15) / 16 * 16) in
  (* the stack is a multiple of 16 bytes at every call; a function that makes none need not care *)
  let is_call k = (match code.(k).ins with X.Call _ | X.CallInd _ -> true | _ -> false) in
  let returns k = not (k + 1 < n && code.(k + 1).ins = X.Ud2) in
  let has_call = ref false and has_trap = ref false in
  for k = 0 to n - 1 do
    if is_call k then (if returns k || (match code.(k).ins with X.CallInd _ -> true | _ -> false) then has_call := true else has_trap := true)
  done;
  (* A function whose only calls are of traps, which do not come back, lines the stack up at
     each of them, off the path that runs: unless one of them takes arguments on the stack,
     which are placed from where the stack is before that. *)
  let late_pad =
    if not !has_call && !has_trap && m.Isel.out_size = 0 && (8 + 8 * npush + !frame) mod 16 <> 0 then 8 else 0 in
  if (!has_call || (!has_trap && late_pad = 0)) && (8 + 8 * npush + !frame) mod 16 <> 0 then frame := !frame + 8;
  let frame = !frame in
  (* ---- the final instructions ---- *)
  let out = ref [] in
  let put i = out := i :: !out in
  let fix_mem (mm : X.mem) : X.mem =
    if is_slot_base mm.X.base then { mm with X.base = X.rsp; disp = mm.X.disp + slot_off.(slot_of_base mm.X.base) }
    else if mm.X.base = incoming_base then { mm with X.base = X.rsp; disp = mm.X.disp + frame + 8 * npush + 8 }
    else mm in
  let fix_opnd = function X.Mem mm -> X.Mem (fix_mem mm) | o -> o in
  let fix (i : X.insn) : X.insn =
    match i with
    | X.Mov (s, a, b) -> X.Mov (s, fix_opnd a, fix_opnd b)
    | X.Movzx (s, d, t, a) -> X.Movzx (s, d, t, fix_opnd a)
    | X.Movsx (s, d, t, a) -> X.Movsx (s, d, t, fix_opnd a)
    | X.Lea (s, d, mm) -> X.Lea (s, d, fix_mem mm)
    | X.Alu (k, s, a, b) -> X.Alu (k, s, fix_opnd a, fix_opnd b)
    | X.Test (s, a, b) -> X.Test (s, fix_opnd a, fix_opnd b)
    | X.Imul (s, d, a) -> X.Imul (s, d, fix_opnd a)
    | X.Imul3 (s, d, a, k) -> X.Imul3 (s, d, fix_opnd a, k)
    | X.Mul1 (s, a) -> X.Mul1 (s, fix_opnd a)
    | X.Imul1 (s, a) -> X.Imul1 (s, fix_opnd a)
    | X.Div (s, a) -> X.Div (s, fix_opnd a)
    | X.Idiv (s, a) -> X.Idiv (s, fix_opnd a)
    | X.Neg (s, a) -> X.Neg (s, fix_opnd a)
    | X.Not (s, a) -> X.Not (s, fix_opnd a)
    | X.Sh (k, s, a) -> X.Sh (k, s, fix_opnd a)
    | X.ShImm (k, s, a, c) -> X.ShImm (k, s, fix_opnd a, c)
    | X.Setcc (c, a) -> X.Setcc (c, fix_opnd a)
    | X.Cmov (c, s, d, a) -> X.Cmov (c, s, d, fix_opnd a)
    | X.Bsr (s, d, a) -> X.Bsr (s, d, fix_opnd a)
    | X.Bsf (s, d, a) -> X.Bsf (s, d, fix_opnd a)
    | X.Popcnt (s, d, a) -> X.Popcnt (s, d, fix_opnd a)
    | X.LockXadd (s, mm, r) -> X.LockXadd (s, fix_mem mm, r)
    | X.JmpInd a -> X.JmpInd (fix_opnd a)
    | X.CallInd a -> X.CallInd (fix_opnd a)
    | X.Fmov (z, a, b) -> X.Fmov (z, fix_opnd a, fix_opnd b)
    | X.Fop (k, z, d, a) -> X.Fop (k, z, d, fix_opnd a)
    | X.Fcmp (z, d, a) -> X.Fcmp (z, d, fix_opnd a)
    | X.Cvtsi2f (z, s, d, a) -> X.Cvtsi2f (z, s, d, fix_opnd a)
    | X.Cvttf2si (z, s, d, a) -> X.Cvttf2si (z, s, d, fix_opnd a)
    | X.Cvtf2f (z, d, a) -> X.Cvtf2f (z, d, fix_opnd a)
    | X.Fxor (z, d, a) -> X.Fxor (z, d, fix_opnd a)
    | X.Fand (z, d, a) -> X.Fand (z, d, fix_opnd a)
    | X.Vmov (a, b) -> X.Vmov (fix_opnd a, fix_opnd b)
    | X.Vop (k, d, a) -> X.Vop (k, d, fix_opnd a)
    | X.Pshufd (d, a, k) -> X.Pshufd (d, fix_opnd a, k)
    | i -> i in
  let phys_of x = if x < 32 then x else (match iv.(x) with Some i -> i.phys | None -> -1) in
  let spilled x = x >= 32 && (match iv.(x) with Some i -> i.spilled | None -> false) in
  let home_of x = { no_mem with X.base = slot_base spill_slot.(x) } in
  (* the prologue *)
  List.iter (fun p -> put (X.Push p)) saved;
  let nlabel = ref (Array.fold_left (fun acc mi -> match mi.ins with X.Label l | X.Jmp l | X.Jcc (_, l) -> max acc (l + 1) | _ -> acc) 0 code) in
  if frame > 0 then begin
    if frame < 4096 then put (X.Alu (X.Sub, X.Q, X.Reg X.rsp, X.Imm (Int64.of_int frame)))
    else begin
      (* a frame of more than a page touches each page on the way down, so that a stack that
         runs out faults on the page just past its end, where the runtime reports it *)
      let pages = frame / 4096 in
      let l = !nlabel in
      incr nlabel;
      put (X.Mov (X.Q, X.Reg X.r11, X.Imm (Int64.of_int pages)));
      put (X.Label l);
      put (X.Alu (X.Sub, X.Q, X.Reg X.rsp, X.Imm 4096L));
      put (X.Alu (X.Or, X.Q, X.Mem { no_mem with X.base = X.rsp }, X.Imm 0L));
      put (X.Alu (X.Sub, X.Q, X.Reg X.r11, X.Imm 1L));
      put (X.Jcc (X.NE, l));
      if frame mod 4096 > 0 then put (X.Alu (X.Sub, X.Q, X.Reg X.rsp, X.Imm (Int64.of_int (frame mod 4096))))
    end
  end;
  let emit_final (mi : mi) (i : X.insn) =
    match i with
    | X.Mov (X.Q, X.Reg a, X.Reg b) when a = b -> ()
    | X.Mov (X.L, X.Reg a, X.Reg b) when a = b && not mi.keep -> ()
    | X.Fmov (_, X.Reg a, X.Reg b) when a = b -> ()
    | X.Align 1 -> ()
    | X.Ret ->
        if frame > 0 then put (X.Alu (X.Add, X.Q, X.Reg X.rsp, X.Imm (Int64.of_int frame)));
        List.iter (fun p -> put (X.Pop p)) (List.rev saved);
        put X.Ret
    | i -> put (fix i) in
  Array.iteri (fun k mi ->
      let around = (match mi.ins with X.Call _ | X.CallInd _ -> (try Hashtbl.find saves k with Not_found -> []) | _ -> []) in
      List.iter (fun i ->
          if is_float i.vreg then put (fix (fstore i.vreg i.phys (X.Mem (home_of i.vreg))))
          else put (fix (X.Mov (natural i.vreg, X.Mem (home_of i.vreg), X.Reg i.phys)))) around;
      let restore () =
        List.iter (fun i ->
            if is_float i.vreg then put (fix (fload i.phys i.vreg (X.Mem (home_of i.vreg))))
            else put (fix (X.Mov (natural i.vreg, X.Reg i.phys, X.Mem (home_of i.vreg))))) around in
      if late_pad > 0 && is_call k then put (X.Alu (X.Sub, X.Q, X.Reg X.rsp, X.Imm (Int64.of_int late_pad)));
      let u, d = du mi.ins in
      let sp = List.sort_uniq compare (List.filter spilled (u @ d)) in
      if sp = [] then emit_final mi (map_regs phys_of mi.ins)
      else begin
        let slot x = X.Mem (home_of x) in
        let ph = phys_of in
        let nat x = natural x and fnat x = fnatural x in
        (* a read of the register's place in the frame must not be wider than what was written there *)
        let reads s x = not (s = X.Q && nat x = X.L) in
        (* in place, where one register that lives in the frame can be named as memory *)
        let folded =
          if List.exists is_vec sp then None else
          match sp, mi.ins with
          | [ v ], X.Mov (s, X.Reg a, X.Reg b) when a = v && b <> v && s = nat v -> Some (X.Mov (s, slot v, X.Reg (ph b)))
          | [ v ], X.Mov (s, X.Reg a, X.Imm k) when a = v && s = nat v && Isel.fits32 k -> Some (X.Mov (s, slot v, X.Imm k))
          | [ v ], X.Mov (s, X.Reg a, X.Reg b) when b = v && a <> v && reads s v -> Some (X.Mov (s, X.Reg (ph a), slot v))
          | [ v ], X.Alu (k, s, X.Reg a, X.Reg b) when b = v && a <> v && reads s v -> Some (X.Alu (k, s, X.Reg (ph a), slot v))
          | [ v ], X.Alu (k, s, X.Reg a, ((X.Reg _ | X.Imm _) as src)) when a = v && (s = nat v || (k = X.Cmp && reads s v)) && (match src with X.Reg b -> b <> v | _ -> true) ->
              Some (X.Alu (k, s, slot v, map_opnd ph src))
          | [ v ], X.Test (s, X.Reg a, X.Reg b) when a = v && b = v && reads s v -> Some (X.Alu (X.Cmp, s, slot v, X.Imm 0L))
          | [ v ], X.Imul (s, a, X.Reg b) when b = v && a <> v && reads s v -> Some (X.Imul (s, ph a, slot v))
          | [ v ], X.Imul3 (s, a, X.Reg b, k) when b = v && a <> v && reads s v -> Some (X.Imul3 (s, ph a, slot v, k))
          | [ v ], X.Movzx (s, a, t, X.Reg b) when b = v && a <> v -> Some (X.Movzx (s, ph a, t, slot v))
          | [ v ], X.Movsx (s, a, t, X.Reg b) when b = v && a <> v -> Some (X.Movsx (s, ph a, t, slot v))
          | [ v ], X.Cmov (c, s, a, X.Reg b) when b = v && a <> v && reads s v -> Some (X.Cmov (c, s, ph a, slot v))
          | [ v ], X.Fmov (z, X.Reg a, X.Reg b) when a = v && b <> v && z = fnat v -> Some (X.Fmov (z, slot v, X.Reg (ph b)))
          | [ v ], X.Fmov (z, X.Reg a, X.Reg b) when b = v && a <> v -> Some (X.Fmov (fnat v, X.Reg (ph a), slot v))
          | [ v ], X.Fop (k, z, a, X.Reg b) when b = v && a <> v -> Some (X.Fop (k, z, ph a, slot v))
          | [ v ], X.Fcmp (z, a, X.Reg b) when b = v && a <> v -> Some (X.Fcmp (z, ph a, slot v))
          | [ v ], X.Cvtsi2f (z, s, a, X.Reg b) when b = v -> Some (X.Cvtsi2f (z, s, ph a, slot v))
          | [ v ], X.Cvttf2si (z, s, a, X.Reg b) when b = v -> Some (X.Cvttf2si (z, s, ph a, slot v))
          | [ v ], X.Cvtf2f (z, a, X.Reg b) when b = v && a <> v -> Some (X.Cvtf2f (z, ph a, slot v))
          | _ -> None in
        match folded with
        | Some i -> emit_final mi i
        | None ->
            (* through the registers kept aside *)
            let assigned = Hashtbl.create 4 in
            let ni = ref 0 and nf = ref 0 in
            let ins = ref mi.ins in
            let ints_spilled = List.filter (fun x -> not (is_float x)) sp in
            (* three integer registers from the frame in one instruction: its address is made first *)
            if List.length ints_spilled > 2 then begin
              let rewrite_mem (mm : X.mem) =
                if mm.X.base >= 32 && mm.X.index >= 32 && spilled mm.X.base && spilled mm.X.index then begin
                  put (fix (X.Mov (X.Q, X.Reg X.r10, slot mm.X.base)));
                  put (fix (X.Mov (X.Q, X.Reg X.r11, slot mm.X.index)));
                  put (X.Lea (X.Q, X.r10, { mm with X.base = X.r10; index = X.r11 }));
                  ni := 1;
                  { no_mem with X.base = X.r10 }
                end else mm in
              let ro = function X.Mem mm -> X.Mem (rewrite_mem mm) | o -> o in
              ins := (match !ins with
                  | X.Mov (s, a, b) -> X.Mov (s, ro a, ro b)
                  | X.Alu (k, s, a, b) -> X.Alu (k, s, ro a, ro b)
                  | X.Movzx (s, d, t, a) -> X.Movzx (s, d, t, ro a)
                  | X.Movsx (s, d, t, a) -> X.Movsx (s, d, t, ro a)
                  | X.Lea (s, d, mm) -> X.Lea (s, d, rewrite_mem mm)
                  | X.LockXadd (s, mm, r) -> X.LockXadd (s, rewrite_mem mm, r)
                  | X.Fmov (z, a, b) -> X.Fmov (z, ro a, ro b)
                  | X.Test (s, a, b) -> X.Test (s, ro a, ro b)
                  | X.Imul (s, d, a) -> X.Imul (s, d, ro a)
                  | X.Imul3 (s, d, a, c) -> X.Imul3 (s, d, ro a, c)
                  | X.Cmov (c, s, d, a) -> X.Cmov (c, s, d, ro a)
                  | X.Cvttf2si (z, s, d, a) -> X.Cvttf2si (z, s, d, ro a)
                  | i -> i)
            end;
            let u, d = du !ins in
            let scratch x =
              match Hashtbl.find_opt assigned x with
              | Some p -> p
              | None ->
                  let p =
                    if is_float x then begin
                      if !nf >= 2 then failwith "regalloc: too many spilled float registers in one instruction";
                      incr nf; float_scratch.(!nf - 1)
                    end else begin
                      if !ni >= 2 then failwith "regalloc: too many spilled registers in one instruction";
                      incr ni; int_scratch.(!ni - 1)
                    end in
                  Hashtbl.replace assigned x p;
                  p in
            let load x =
              let p = scratch x in
              if is_float x then put (fix (fload p x (slot x))) else put (fix (X.Mov (nat x, X.Reg p, slot x))) in
            List.iter (fun x -> if spilled x && not (Hashtbl.mem assigned x) then load x) u;
            (* a register that is only written can share a scratch register with one that is only read *)
            List.iter (fun x ->
                if spilled x && not (Hashtbl.mem assigned x) then
                  Hashtbl.replace assigned x (if is_float x then float_scratch.(0) else int_scratch.(0))) d;
            let g x = if spilled x then Hashtbl.find assigned x else phys_of x in
            emit_final mi (map_regs g !ins);
            List.iter (fun x ->
                if spilled x then begin
                  let p = Hashtbl.find assigned x in
                  if is_float x then put (fix (fstore x p (slot x))) else put (fix (X.Mov (nat x, slot x, X.Reg p)))
                end) (List.sort_uniq compare d)
      end;
      restore ()) code;
  (* A register set to zero is cleared with an exclusive or, which is shorter, where the flags
     that destroys are not read: the next instruction that touches the flags writes them, with
     no jump or label on the way. *)
  (* a jump to what comes next is nothing (the list is still last first here) *)
  let tidy = List.fold_left (fun acc i ->
      match i, acc with
      | X.Jmp l, X.Label l' :: _ when l = l' -> acc
      | _ -> i :: acc) [] !out in
  (* the top of a loop, which a jump further down comes back to, starts on a 16-byte boundary:
     how fast a short loop runs depends on where it lies *)
  let seen = Hashtbl.create 16 and tops = Hashtbl.create 16 in
  List.iter (fun i ->
      match i with
      | X.Label l -> Hashtbl.replace seen l ()
      | X.Jmp l | X.Jcc (_, l) -> if Hashtbl.mem seen l then Hashtbl.replace tops l ()
      | _ -> ()) tidy;
  let tidy = List.concat_map (fun i -> match i with X.Label l when Hashtbl.mem tops l -> [ X.Align 16; i ] | _ -> [ i ]) tidy in
  let final = Array.of_list tidy in
  let nf = Array.length final in
  let flags_dead k =
    let rec go j steps =
      if j >= nf || steps > 8 then false
      else
        match final.(j) with
        | X.Jcc _ | X.Setcc _ | X.Cmov _ | X.Alu ((X.Adc | X.Sbb), _, _, _) -> false
        | X.Alu _ | X.Test _ | X.Imul _ | X.Imul3 _ | X.Neg _ | X.ShImm _ | X.Fcmp _ | X.Call _ | X.CallInd _ | X.Ret | X.Bsr _ | X.Bsf _ | X.Popcnt _ | X.LockXadd _ -> true
        | X.Label _ | X.Jmp _ | X.JmpInd _ | X.Ud2 | X.Sh _ | X.Mul1 _ | X.Imul1 _ | X.Div _ | X.Idiv _ -> false
        | _ -> go (j + 1) (steps + 1) in
    go (k + 1) 0 in
  Array.iteri (fun k i ->
      match i with
      | X.Mov ((X.L | X.Q), X.Reg p, X.Imm 0L) when flags_dead k -> final.(k) <- X.Alu (X.Xor, X.L, X.Reg p, X.Reg p)
      | _ -> ()) final;
  Array.to_list final
