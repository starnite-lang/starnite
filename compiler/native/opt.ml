(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Simplification of the SSA form (section 11.7): constants folded through instructions and
   branches, copies and phis that say nothing removed, the graph tidied, and what nothing reads
   dropped. Each of the other passes leaves work for this one, so it runs between them. *)

open Ir

let is_pow2 k = Int64.compare k 0L > 0 && Int64.logand k (Int64.pred k) = 0L
let log2 k = let rec go n k = if k = 1L then n else go (n + 1) (Int64.shift_right_logical k 1) in go 0 k

let invert = function
  | Eq -> Some Ne | Ne -> Some Eq | Slt -> Some Sge | Sge -> Some Slt | Sle -> Some Sgt | Sgt -> Some Sle
  | Ult -> Some Uge | Uge -> Some Ult | Ule -> Some Ugt | Ugt -> Some Ule
  | _ -> None

type outcome = Val of operand | Op of op | Same

(* what a load from data that is never written gives: set for the program being compiled *)
let const_load : (string -> int -> ty -> operand option) ref = ref (fun _ _ _ -> None)

(* one instruction, its operands already what they stand for *)
let simp ?(nz : bool array = [||]) (f : func) (def : instr option array) (i : instr) : outcome =
  let ty = i.ty in
  match Fold.op ty i.op with
  | Some o -> Val o
  | None -> (
      let dop = function V x when x < Array.length def -> (match def.(x) with Some d -> d.op | None -> Nop) | _ -> Nop in
      let known_byte y = (match y with
          | C k -> Int64.compare k 0L >= 0 && Int64.compare k 255L <= 0
          | _ -> (match dop y with
              | Cmp _ | Conv (Zext, I8, _) -> true
              | Bin (And, _, C k) -> Int64.compare k 0L >= 0 && Int64.compare k 255L <= 0
              | _ -> false)) in
      match i.op with
      | Mov o -> Val o
      | Bin (op, a, b) -> (
          let swapped, a, b = (match op, a, b with
              | (Add | Mul | And | Or | Xor), C _, (V _ | A _ | G _) -> (true, b, a)
              | _ -> (false, a, b)) in
          let keep = if swapped then Op (Bin (op, a, b)) else Same in
          match op, a, b with
          | (Add | Sub | Or | Xor | Shl | LShr | AShr), x, C 0L -> Val x
          | Add, A (s, o), C k -> Val (A (s, o + Int64.to_int k))
          | Add, G (s, o), C k -> Val (G (s, o + Int64.to_int k))
          | Sub, A (s, o), C k -> Val (A (s, o - Int64.to_int k))
          | Sub, x, C k when k <> Fold.norm ty (Int64.shift_left 1L (Fold.bits ty - 1)) -> Op (Bin (Add, x, C (Fold.norm ty (Int64.neg k))))
          | Add, x, C k -> (
              match dop x with
              | Bin (Add, y, C k2) -> Op (Bin (Add, y, C (Fold.norm ty (Int64.add k k2))))
              | _ -> keep)
          | Mul, x, C 1L -> Val x
          | (Mul | And), _, C 0L -> Val (C 0L)
          | Mul, x, C k when is_pow2 k -> Op (Bin (Shl, x, C (Int64.of_int (log2 k))))
          | And, x, C (-1L) -> Val x
          | And, x, C 0xFFL when (match dop x with Conv (Zext, I8, _) | Cmp _ -> true | _ -> false) -> Val x
          | (Sub | Xor), V x, V y when x = y -> Val (C 0L)
          | (And | Or), V x, V y when x = y -> Val (V x)
          | UDiv, x, C k when is_pow2 k -> Op (Bin (LShr, x, C (Int64.of_int (log2 k))))
          | URem, x, C k when is_pow2 k -> Op (Bin (And, x, C (Int64.pred k)))
          | SDiv, x, C 1L -> Val x
          | SRem, _, C 1L -> Val (C 0L)
          (* a remainder only ever compared with zero: the low bits say as much *)
          | SRem, x, C k when is_pow2 k && i.dst >= 0 && i.dst < Array.length nz && nz.(i.dst) -> Op (Bin (And, x, C (Int64.pred k)))
          | _ -> keep)
      | Conv (Zext, I8, x) when ty = I32 -> (
          match dop x with
          | Conv (Trunc, I32, y) -> if known_byte y then Val y else Op (Bin (And, y, C 0xFFL))
          | _ -> Same)
      | Conv (Zext, I16, x) when ty = I32 -> (
          match dop x with
          | Conv (Trunc, I32, y) -> Op (Bin (And, y, C 0xFFFFL))
          | _ -> Same)
      | Conv (Sext, ((I8 | I16) as n), x) when ty = I32 -> (
          match dop x with
          | Conv (Trunc, I32, y) -> (match dop y with Conv (Sext, m, _) when m = n -> Val y | _ -> Same)
          | _ -> Same)
      | Conv (Trunc, I64, x) when ty = I32 -> (
          match dop x with
          | Conv ((Zext | Sext), I32, y) -> Val y
          | _ -> Same)
      | Cmp (Ne, I32, x, C 0L) when (match dop x with Cmp _ -> true | _ -> false) -> Val x
      | Cmp (Eq, I32, x, C 0L) -> (
          match dop x with
          | Cmp (c, t, a, b) -> (match invert c with Some c' -> Op (Cmp (c', t, a, b)) | None -> Same)
          | _ -> Same)
      | Select (_, a, b) when a = b -> Val a
      | _ -> Same)

(* an overflow check of two constants: the wrapped result and whether it overflowed *)
let fold_ovf ty k signed a b : (int64 * bool) option =
  if not signed then None
  else
    match ty, k with
    | I32, _ ->
        let r = (match k with OAdd -> Int64.add a b | OSub -> Int64.sub a b | OMul -> Int64.mul a b) in
        Some (Fold.norm I32 r, Fold.norm I32 r <> r)
    | I64, OAdd -> let r = Int64.add a b in Some (r, Int64.compare (Int64.logand (Int64.logxor a r) (Int64.logxor b r)) 0L < 0)
    | I64, OSub -> let r = Int64.sub a b in Some (r, Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a r)) 0L < 0)
    | I64, OMul ->
        let r = Int64.mul a b in
        Some (r, a <> 0L && ((a = -1L && b = Int64.min_int) || Int64.div r a <> b))
    | _ -> None

(* drops what nothing with an effect depends on *)
let dce (f : func) : bool =
  let n = f.vty.len in
  let live = Array.make n false in
  let def : instr option array = Array.make n None and defphi : phi option array = Array.make n None in
  iter_blocks f (fun b ->
      List.iter (fun p -> defphi.(p.pdst) <- Some p) b.phis;
      List.iter (fun i -> if i.dst >= 0 then def.(i.dst) <- Some i; if i.dst2 >= 0 then def.(i.dst2) <- Some i) b.body);
  let work = ref [] in
  let mark = function V x when not live.(x) -> live.(x) <- true; work := x :: !work | _ -> () in
  iter_blocks f (fun b ->
      List.iter (fun i -> if not (pure i.op) then List.iter mark (op_operands i.op)) b.body;
      List.iter mark (term_operands b.term));
  while !work <> [] do
    match !work with
    | x :: rest ->
        work := rest;
        (match def.(x) with Some i -> List.iter mark (op_operands i.op) | None -> ());
        (match defphi.(x) with Some p -> List.iter (fun (_, o) -> mark o) p.pargs | None -> ())
    | [] -> ()
  done;
  let changed = ref false in
  iter_blocks f (fun b ->
      let nb = List.filter (fun i -> i.op <> Nop && not (pure i.op && (i.dst < 0 || not live.(i.dst)) && (i.dst2 < 0 || not live.(i.dst2)))) b.body in
      if List.compare_lengths nb b.body <> 0 then begin changed := true; b.body <- nb end;
      let np = List.filter (fun p -> live.(p.pdst)) b.phis in
      if List.compare_lengths np b.phis <> 0 then begin changed := true; b.phis <- np end);
  !changed

let retarget_phis (f : func) (blk : block) ~from ~to_ =
  List.iter (fun s ->
      List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> ((if pr = from then to_ else pr), o)) p.pargs) f.blocks.(s).phis) (succs blk.term)

(* one round; says whether anything changed *)
let round (f : func) : bool =
  compute_preds f;
  let changed = ref false in
  let n = f.vty.len in
  let sub : operand option array = Array.make n None in
  let rec res o =
    match o with
    | V x when x < n -> (match sub.(x) with Some o' -> let r = res o' in sub.(x) <- Some r; r | None -> o)
    | _ -> o in
  let def : instr option array = Array.make n None in
  iter_blocks f (fun b -> List.iter (fun i -> if i.dst >= 0 then def.(i.dst) <- Some i) b.body);
  let cfg = Cfg.compute f in
  (* the registers whose every use is a comparison with zero *)
  let nz = Array.make n true in
  let other = function V x when x < n -> nz.(x) <- false | _ -> () in
  iter_blocks f (fun b ->
      List.iter (fun p -> List.iter (fun (_, o) -> other o) p.pargs) b.phis;
      List.iter (fun i -> match i.op with Cmp ((Eq | Ne), _, V _, C 0L) -> () | op -> List.iter other (op_operands op)) b.body;
      List.iter other (term_operands b.term));
  Array.iter (fun bid ->
      let b = f.blocks.(bid) in
      b.phis <- List.filter (fun p ->
          p.pargs <- List.map (fun (pr, o) -> (pr, res o)) p.pargs;
          (* a phi all of whose values, itself aside, are one value is that value *)
          let others = List.filter (fun (_, o) -> o <> V p.pdst) p.pargs in
          match others with
          | (_, o) :: rest when List.for_all (fun (_, o') -> o' = o) rest -> sub.(p.pdst) <- Some o; changed := true; false
          | _ -> true) b.phis;
      List.iter (fun i ->
          if i.op <> Nop then begin
            i.op <- map_op res i.op;
            match i.op with
            | Ovf (k, signed, C x, C y) when (match fold_ovf i.ty k signed x y with Some _ -> true | None -> false) ->
                (match fold_ovf i.ty k signed x y with
                 | Some (r, o) ->
                     sub.(i.dst) <- Some (C r);
                     if i.dst2 >= 0 then sub.(i.dst2) <- Some (C (if o then 1L else 0L));
                     i.op <- Nop; changed := true
                 | None -> ())
            | Ovf ((OAdd | OSub), _, x, C 0L) ->
                sub.(i.dst) <- Some x;
                if i.dst2 >= 0 then sub.(i.dst2) <- Some (C 0L);
                i.op <- Nop; changed := true
            | Call ({ callee = Indirect (G (s, 0)) } as c) -> i.op <- Call { c with callee = Direct s }; changed := true
            | Load (G (s, o), off) when (match !const_load s (o + off) i.ty with Some _ -> true | None -> false) ->
                (match !const_load s (o + off) i.ty with
                 | Some v -> sub.(i.dst) <- Some v; i.op <- Nop; changed := true
                 | None -> ())
            | Ovf _ | Call _ | Store _ | Memcpy _ | AtomicAdd _ | Load _ -> ()
            | _ -> (
                match simp ~nz f def i with
                | Val o -> sub.(i.dst) <- Some o; i.op <- Nop; changed := true
                | Op op -> i.op <- op; changed := true
                | Same -> ())
          end) b.body;
      b.term <- map_term res b.term;
      (match b.term with
       | Br (C k, x, y, _) -> b.term <- Jmp (if k <> 0L then x else y); changed := true
       | Br ((A _ | G _), x, _, _) -> b.term <- Jmp x; changed := true
       | Br (_, x, y, _) when x = y -> b.term <- Jmp x; changed := true
       | Switch (C k, cases, d) -> b.term <- Jmp (match List.assoc_opt k cases with Some x -> x | None -> d); changed := true
       | _ -> ())) cfg.Cfg.rpo;
  (* uses met before their definitions, round a loop *)
  iter_blocks f (fun b ->
      List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> (pr, res o)) p.pargs) b.phis;
      List.iter (fun i -> if i.op <> Nop then i.op <- map_op res i.op) b.body;
      b.body <- List.filter (fun i -> i.op <> Nop) b.body;
      b.term <- map_term res b.term);
  (* a branch one side of which cannot be reached takes the other *)
  let never b = (let blk = f.blocks.(b) in blk.term = Unreachable && blk.body = [] && blk.phis = [] && b <> 0) in
  iter_blocks f (fun b ->
      match b.term with
      | Br (_, x, y, _) when never x && not (never y) -> b.term <- Jmp y; changed := true
      | Br (_, x, y, _) when never y && not (never x) -> b.term <- Jmp x; changed := true
      | Switch (c, cases, d) when List.exists (fun (_, x) -> never x) cases && not (never d) ->
          b.term <- Switch (c, List.filter (fun (_, x) -> not (never x)) cases, d); changed := true
      | _ -> ());
  compute_preds f;
  (* a block with one way in, from a block with one way out, is the end of that block *)
  iter_blocks f (fun b ->
      let continue = ref true in
      while !continue do
        continue := false;
        match b.term with
        | Jmp s when s <> 0 && s <> b.bid && not f.blocks.(s).dead && f.blocks.(s).preds = [ b.bid ] ->
            let sb = f.blocks.(s) in
            if sb.phis = [] then begin
              b.body <- b.body @ sb.body;
              b.term <- sb.term;
              retarget_phis f b ~from:s ~to_:b.bid;
              List.iter (fun t -> let tb = f.blocks.(t) in tb.preds <- List.map (fun p -> if p = s then b.bid else p) tb.preds) (succs b.term);
              sb.dead <- true; sb.body <- []; sb.term <- Unreachable; sb.preds <- [];
              changed := true;
              continue := true
            end
        | _ -> ()
      done);
  (* an empty block that only jumps on is passed over *)
  iter_blocks f (fun e ->
      match e.term with
      | Jmp t when e.bid <> 0 && e.body = [] && e.phis = [] && t <> e.bid && not f.blocks.(t).dead ->
          let tb = f.blocks.(t) in
          let movable = List.filter (fun p -> tb.phis = [] || not (List.mem p tb.preds)) e.preds in
          if movable <> [] && not (List.mem e.bid movable) then begin
            List.iter (fun p ->
                let pb = f.blocks.(p) in
                let re x = if x = e.bid then t else x in
                pb.term <- (match pb.term with
                    | Jmp x -> Jmp (re x)
                    | Br (c, x, y, h) -> Br (c, re x, re y, h)
                    | Switch (c, cases, d) -> Switch (c, List.map (fun (k, x) -> (k, re x)) cases, re d)
                    | tm -> tm);
                List.iter (fun ph -> match List.assoc_opt e.bid ph.pargs with Some o -> ph.pargs <- (p, o) :: ph.pargs | None -> ()) tb.phis;
                if not (List.mem p tb.preds) then tb.preds <- p :: tb.preds) movable;
            e.preds <- List.filter (fun p -> not (List.mem p movable)) e.preds;
            changed := true
          end
      | _ -> ());
  compute_preds f;
  if dce f then changed := true;
  !changed

let simplify (f : func) =
  let rounds = ref 0 in
  while round f && !rounds < 12 do incr rounds done

(* A branch round nothing, or round an instruction that costs next to nothing, whose only effect
   is which value a phi takes, becomes the choice of that value: no branch to predict. A branch
   marked likely or unlikely is left as it is. *)
let ifconv (f : func) : bool =
  compute_preds f;
  let changed = ref false in
  let cheap (i : instr) =
    not (is_float i.ty) && i.dst2 < 0
    && (match i.op with
        | Mov _ | Bin ((Add | Sub | And | Or | Xor | Shl | LShr | AShr), _, _) | Cmp _ | Conv ((Zext | Sext | Trunc), _, _) -> true
        | _ -> false) in
  iter_blocks f (fun b ->
      match b.term with
      | Br (c, t, e, 0) when t <> e && not f.blocks.(t).dead && not f.blocks.(e).dead ->
          let side x j =
            let xb = f.blocks.(x) in
            x <> 0 && xb.preds = [ b.bid ] && xb.phis = [] && xb.term = Jmp j && List.compare_length_with xb.body 1 <= 0 && List.for_all cheap xb.body in
          let tb = f.blocks.(t) and eb = f.blocks.(e) in
          (* the block where the two ways meet, and the block each way comes from *)
          let shape =
            match tb.term, eb.term with
            | Jmp j, _ when j = e && side t e -> Some (e, t, b.bid)
            | _, Jmp j when j = t && side e t -> Some (t, b.bid, e)
            | Jmp j, Jmp j' when j = j' && j <> t && j <> e && j <> b.bid && side t j && side e j -> Some (j, t, e)
            | _ -> None in
          (match shape with
           | Some (j, pt, pe) ->
               let jb = f.blocks.(j) in
               (match jb.phis with
                | [ p ] when List.sort compare jb.preds = List.sort compare [ pt; pe ] && not (is_float p.pty)
                             && List.mem_assoc pt p.pargs && List.mem_assoc pe p.pargs ->
                    if pt <> b.bid then b.body <- b.body @ f.blocks.(pt).body;
                    if pe <> b.bid then b.body <- b.body @ f.blocks.(pe).body;
                    b.body <- b.body @ [ { op = Select (c, List.assoc pt p.pargs, List.assoc pe p.pargs); dst = p.pdst; dst2 = -1; ty = p.pty } ];
                    jb.phis <- [];
                    b.term <- Jmp j;
                    changed := true
                | _ -> ())
           | None -> ())
      | _ -> ());
  if !changed then compute_preds f;
  !changed

(* how many instructions a function is *)
let size (f : func) : int =
  let n = ref 0 in
  iter_blocks f (fun b -> n := !n + List.length b.body + 1);
  !n
