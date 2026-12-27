(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Check elimination (section 11.7, pipeline step 2): the range every integer can take, and the
   overflow checks and comparisons those ranges decide.

   A value has a range where it is made, and a narrower one in the blocks that a branch on it
   leads to: under `i < n`, on the side taken, i is below the most n can be. Ranges of values that
   go round a loop are found by going round until they settle, giving up on a bound that keeps
   moving and then winning back what the branches still say. An addition whose overflow check
   traps is known not to have overflowed in what follows it, which is what bounds a counter from
   below. *)

open Ir

type r = { lo : int64; hi : int64 }

let bottom = { lo = 1L; hi = 0L }                 (* no value at all: code that is never reached *)
let is_bottom r = Int64.compare r.lo r.hi > 0
let full_of = function
  | I32 -> { lo = -0x80000000L; hi = 0x7FFFFFFFL }
  | _ -> { lo = Int64.min_int; hi = Int64.max_int }
let imin (a : int64) b = if Int64.compare a b <= 0 then a else b
let imax (a : int64) b = if Int64.compare a b >= 0 then a else b
let join a b = if is_bottom a then b else if is_bottom b then a else { lo = imin a.lo b.lo; hi = imax a.hi b.hi }
let meet a b = if is_bottom a then a else if is_bottom b then b else { lo = imax a.lo b.lo; hi = imin a.hi b.hi }
let nonneg r = Int64.compare r.lo 0L >= 0
let lt (a : int64) b = Int64.compare a b < 0
let le (a : int64) b = Int64.compare a b <= 0

let add_o a b = let s = Int64.add a b in if (lt a 0L) = (lt b 0L) && (lt s 0L) <> (lt a 0L) then None else Some s
let sub_o a b = let s = Int64.sub a b in if (lt a 0L) <> (lt b 0L) && (lt s 0L) <> (lt a 0L) then None else Some s
let mul_o a b =
  if a = 0L || b = 0L then Some 0L
  else if (a = -1L && b = Int64.min_int) || (b = -1L && a = Int64.min_int) then None
  else let p = Int64.mul a b in if Int64.div p b = a then Some p else None

(* the range of a sum, a difference or a product, when no pair of operands leaves the type *)
let arith ty (k : ovf) (a : r) (b : r) : r option =
  if is_bottom a || is_bottom b then Some bottom
  else begin
    let cands =
      match k with
      | OAdd -> [ add_o a.lo b.lo; add_o a.hi b.hi ]
      | OSub -> [ sub_o a.lo b.hi; sub_o a.hi b.lo ]
      | OMul -> [ mul_o a.lo b.lo; mul_o a.lo b.hi; mul_o a.hi b.lo; mul_o a.hi b.hi ] in
    if List.mem None cands then None
    else begin
      let vs = List.filter_map (fun x -> x) cands in
      let r = { lo = List.fold_left imin (List.hd vs) vs; hi = List.fold_left imax (List.hd vs) vs } in
      let f = full_of ty in
      if le f.lo r.lo && le r.hi f.hi then Some r else None
    end
  end

let swap = function
  | Slt -> Sgt | Sgt -> Slt | Sle -> Sge | Sge -> Sle | Ult -> Ugt | Ugt -> Ult | Ule -> Uge | Uge -> Ule | c -> c

(* what a comparison that holds says of its left side, given the range of its right *)
let one_side (r : r) (k : cmp) (o : r) : r =
  if is_bottom o || is_bottom r then r
  else
    match k with
    | Slt -> if o.hi = Int64.min_int then bottom else meet r { lo = Int64.min_int; hi = Int64.pred o.hi }
    | Sle -> meet r { lo = Int64.min_int; hi = o.hi }
    | Sgt -> if o.lo = Int64.max_int then bottom else meet r { lo = Int64.succ o.lo; hi = Int64.max_int }
    | Sge -> meet r { lo = o.lo; hi = Int64.max_int }
    | Eq -> meet r o
    | Ne -> if o.lo <> o.hi then r else if r.lo = o.lo then { r with lo = Int64.succ r.lo } else if r.hi = o.lo then { r with hi = Int64.pred r.hi } else r
    | Ult -> if nonneg o then meet r { lo = 0L; hi = Int64.pred o.hi } else r
    | Ule -> if nonneg o then meet r { lo = 0L; hi = o.hi } else r
    | Ugt -> if nonneg r && nonneg o then meet r { lo = Int64.succ o.lo; hi = Int64.max_int } else r
    | Uge -> if nonneg r && nonneg o then meet r { lo = o.lo; hi = Int64.max_int } else r
    | _ -> r

(* whether a comparison between two ranges can only come out one way *)
let decide (k : cmp) (a : r) (b : r) : bool option =
  if is_bottom a || is_bottom b then None
  else begin
    let signed k =
      match k with
      | Slt -> if lt a.hi b.lo then Some true else if le b.hi a.lo then Some false else None
      | Sle -> if le a.hi b.lo then Some true else if lt b.hi a.lo then Some false else None
      | Sgt -> if lt b.hi a.lo then Some true else if le a.hi b.lo then Some false else None
      | Sge -> if le b.hi a.lo then Some true else if lt a.hi b.lo then Some false else None
      | Eq -> if lt a.hi b.lo || lt b.hi a.lo then Some false else if a.lo = a.hi && b.lo = b.hi && a.lo = b.lo then Some true else None
      | Ne -> if lt a.hi b.lo || lt b.hi a.lo then Some true else if a.lo = a.hi && b.lo = b.hi && a.lo = b.lo then Some false else None
      | _ -> None in
    match k with
    | Ult | Ule | Ugt | Uge ->
        if nonneg a && nonneg b then signed (match k with Ult -> Slt | Ule -> Sle | Ugt -> Sgt | _ -> Sge)
        else if nonneg a && lt b.hi 0L then Some (k = Ult || k = Ule)     (* a negative number is the larger, unsigned *)
        else if nonneg b && lt a.hi 0L then Some (k = Ugt || k = Uge)
        else None
    | _ -> signed k
  end

(* whether one comparison holding says another, of the same two values, holds *)
let follows (known : cmp) (k : cmp) : bool =
  known = k
  || (match known, k with
      | Slt, (Sle | Ne) | Sgt, (Sge | Ne) | Ult, (Ule | Ne) | Ugt, (Uge | Ne) -> true
      | Eq, (Sle | Sge | Ule | Uge) -> true
      | _ -> false)

type st = {
  f : func;
  cfg : Cfg.t;
  rng : r array;
  defblk : int array;
  def : instr option array;
  checked : bool array;            (* the results of additions whose overflow traps at once *)
}

let base st (o : operand) : r =
  match o with
  | C k -> { lo = k; hi = k }
  | V v -> st.rng.(v)
  | _ -> full_of I64

(* a branch on c that went the given way, as a comparison that holds *)
let edge_cmp st (c : operand) (taken : bool) : (cmp * operand * operand) option =
  match c with
  | V n -> (
      match st.def.(n) with
      | Some { op = Cmp (k, (I32 | I64), a, b) } -> (
          match (if taken then Some k else Opt.invert k) with
          | Some k -> Some (k, a, b)
          | None -> None)
      | _ -> Some ((if taken then Ne else Eq), c, C 0L))
  | _ -> None

(* the branches that lead to a block and to nothing else, nearest first *)
let edges st (blk : int) (stop : int) (k : operand -> bool -> unit) =
  let x = ref blk and steps = ref 0 in
  while !x <> stop && !x <> 0 && !steps < 48 do
    incr steps;
    let p = st.cfg.Cfg.idom.(!x) in
    (* the ways into the block from outside it: a loop's own way back round does not count *)
    let outer = List.filter (fun q -> not (Cfg.dominates st.cfg !x q)) st.f.blocks.(!x).preds in
    (match outer, st.f.blocks.(p).term with
     | [ q ], Br (c, t, e, _) when q = p && t <> e -> k c (!x = t)
     | _ -> ());
    x := p
  done

(* the range of an operand in a block *)
let at st (o : operand) (blk : int) : r =
  match o with
  | C k -> { lo = k; hi = k }
  | V v ->
      let r = ref st.rng.(v) in
      if not (is_bottom !r) then
        edges st blk st.defblk.(v) (fun c taken ->
            match edge_cmp st c taken with
            | Some (k, a, b) ->
                if a = V v then r := one_side !r k (base st b)
                else if b = V v then r := one_side !r (swap k) (base st a)
            | None -> ());
      !r
  | _ -> full_of I64

(* whether the branches that lead to a block decide a comparison between two operands *)
let implied st (blk : int) (k : cmp) (a : operand) (b : operand) : bool option =
  let res = ref None in
  let a_nonneg = lazy (let r = at st a blk in not (is_bottom r) && nonneg r) in
  edges st blk (-1) (fun c taken ->
      if !res = None then
        match edge_cmp st c taken with
        | Some (known, x, y) when (x = a && y = b) || (x = b && y = a) ->
            let known = if x = a then known else swap known in
            (* a is below b, signed, and is not negative: b is not negative either, so the same holds unsigned *)
            let known' = (match known with Slt when Lazy.force a_nonneg -> Some Ult | Sle when Lazy.force a_nonneg -> Some Ule | _ -> None) in
            let test kn =
              if follows kn k then res := Some true
              else (match Opt.invert k with Some nk when follows kn nk -> res := Some false | _ -> ()) in
            test known;
            (match known' with Some kn when !res = None -> test kn | _ -> ())
        | _ -> ());
  !res

let pow2_mask (m : int64) : int64 =
  (* the least number of the form 2^k - 1 that is not below m, for m not negative *)
  let x = ref m in
  List.iter (fun s -> x := Int64.logor !x (Int64.shift_right_logical !x s)) [ 1; 2; 4; 8; 16; 32 ];
  !x

(* the range of what an instruction makes, from the ranges of its operands where it stands *)
let eval st (i : instr) (blk : int) : r =
  let ty = i.ty in
  let full = full_of ty in
  let at o = at st o blk in
  let exact = function Some r -> r | None -> full in
  let bits = if ty = I64 then 64 else 32 in
  match i.op with
  | Mov o -> meet (at o) full
  | Bin (Add, a, b) -> exact (arith ty OAdd (at a) (at b))
  | Bin (Sub, a, b) -> exact (arith ty OSub (at a) (at b))
  | Bin (Mul, a, b) -> exact (arith ty OMul (at a) (at b))
  | Bin (Shl, a, C n) when le 0L n && lt n (Int64.of_int (bits - 1)) -> exact (arith ty OMul (at a) (let p = Int64.shift_left 1L (Int64.to_int n) in { lo = p; hi = p }))
  | Bin (And, a, b) ->
      let ra = at a and rb = at b in
      if is_bottom ra || is_bottom rb then bottom
      else if nonneg ra && nonneg rb then { lo = 0L; hi = imin ra.hi rb.hi }
      else if nonneg ra then { lo = 0L; hi = ra.hi }
      else if nonneg rb then { lo = 0L; hi = rb.hi }
      else full
  | Bin ((Or | Xor), a, b) ->
      let ra = at a and rb = at b in
      if is_bottom ra || is_bottom rb then bottom
      else if nonneg ra && nonneg rb then meet full { lo = 0L; hi = pow2_mask (imax ra.hi rb.hi) }
      else full
  | Bin (LShr, a, C n) when lt 0L n && lt n (Int64.of_int bits) ->
      let ra = at a and n = Int64.to_int n in
      if is_bottom ra then bottom
      else if nonneg ra then { lo = Int64.shift_right ra.lo n; hi = Int64.shift_right ra.hi n }
      else { lo = 0L; hi = Int64.pred (Int64.shift_left 1L (bits - n)) }
  | Bin (AShr, a, C n) when le 0L n && lt n (Int64.of_int bits) ->
      let ra = at a and n = Int64.to_int n in
      if is_bottom ra then bottom else { lo = Int64.shift_right ra.lo n; hi = Int64.shift_right ra.hi n }
  | Bin (URem, a, C k) when lt 0L k ->
      let ra = at a in
      if is_bottom ra then bottom else if nonneg ra && lt ra.hi k then ra else { lo = 0L; hi = Int64.pred k }
  | Bin (SRem, a, C k) when k <> 0L && k <> Int64.min_int ->
      let ra = at a and m = Int64.pred (Int64.abs k) in
      if is_bottom ra then bottom
      else if nonneg ra then { lo = 0L; hi = imin ra.hi m }
      else if le ra.hi 0L then { lo = imax ra.lo (Int64.neg m); hi = 0L }
      else { lo = Int64.neg m; hi = m }
  | Bin (SDiv, a, C k) when lt 0L k ->
      let ra = at a in
      if is_bottom ra then bottom else { lo = Int64.div ra.lo k; hi = Int64.div ra.hi k }
  | Bin (UDiv, a, C k) when lt 0L k ->
      let ra = at a in
      if is_bottom ra then bottom else if nonneg ra then { lo = Int64.div ra.lo k; hi = Int64.div ra.hi k } else full
  | Cmp (k, (I32 | I64), a, b) -> (
      match decide k (at a) (at b) with
      | Some true -> { lo = 1L; hi = 1L }
      | Some false -> { lo = 0L; hi = 0L }
      | None -> { lo = 0L; hi = 1L })
  | Cmp _ -> { lo = 0L; hi = 1L }
  | Conv (Zext, I8, _) -> { lo = 0L; hi = 255L }
  | Conv (Zext, I16, _) -> { lo = 0L; hi = 65535L }
  | Conv (Zext, I32, a) -> let ra = at a in if is_bottom ra then bottom else if nonneg ra then ra else { lo = 0L; hi = 0xFFFFFFFFL }
  | Conv (Sext, I8, _) -> { lo = -128L; hi = 127L }
  | Conv (Sext, I16, _) -> { lo = -32768L; hi = 32767L }
  | Conv (Sext, I32, a) -> at a
  | Conv (Trunc, I64, a) when ty = I32 -> let ra = at a in if is_bottom ra then bottom else if le full.lo ra.lo && le ra.hi full.hi then ra else full
  | Select (_, a, b) -> meet (join (at a) (at b)) full
  | Un ((Clz | Ctz), _) -> { lo = 0L; hi = 64L }
  | Un (VMask, _) -> { lo = 0L; hi = 65535L }
  | Ovf (k, true, a, b) -> (
      match arith ty k (at a) (at b) with
      | Some r -> r
      | None ->
          if i.dst >= 0 && st.checked.(i.dst) then begin
            (* it trapped unless the result fits: what is left of the range the operands allow *)
            let ra = at a and rb = at b in
            match k with
            | OAdd -> meet full { lo = (match add_o ra.lo rb.lo with Some v -> v | None -> if lt ra.lo 0L then Int64.min_int else Int64.max_int);
                                  hi = (match add_o ra.hi rb.hi with Some v -> v | None -> if lt ra.hi 0L then Int64.min_int else Int64.max_int) }
            | OSub -> meet full { lo = (match sub_o ra.lo rb.hi with Some v -> v | None -> if lt ra.lo 0L then Int64.min_int else Int64.max_int);
                                  hi = (match sub_o ra.hi rb.lo with Some v -> v | None -> if lt ra.hi 0L then Int64.min_int else Int64.max_int) }
            | OMul ->
                if nonneg ra && nonneg rb then meet full { lo = (match mul_o ra.lo rb.lo with Some v -> v | None -> Int64.max_int); hi = Int64.max_int } else full
          end else full)
  | _ -> full

let run (f : func) : bool =
  compute_preds f;
  let cfg = Cfg.compute f in
  let n = f.vty.len in
  let rng = Array.make n bottom and defblk = Array.make n 0 and def = Array.make n None in
  let checked = Array.make n false in
  let any = ref false in
  iter_blocks f (fun b ->
      List.iter (fun p -> defblk.(p.pdst) <- b.bid) b.phis;
      List.iter (fun i ->
          if i.dst >= 0 then begin defblk.(i.dst) <- b.bid; def.(i.dst) <- Some i end;
          if i.dst2 >= 0 then begin defblk.(i.dst2) <- b.bid; def.(i.dst2) <- Some i end;
          match i.op, b.term with
          | Ovf (_, true, _, _), Br (V c, t, _, _) when i.dst >= 0 && c = i.dst2 && f.blocks.(t).term = Unreachable -> any := true; checked.(i.dst) <- true
          | (Ovf _ | Cmp _), _ -> any := true
          | Bin ((SDiv | SRem), _, C _), _ -> any := true
          | _ -> ()) b.body);
  if not !any then false
  else begin
    let st = { f; cfg; rng; defblk; def; checked } in
    (* parameters and whatever else has no instruction can be anything *)
    let has_def = Array.make n false in
    iter_blocks f (fun b ->
        List.iter (fun p -> has_def.(p.pdst) <- true) b.phis;
        List.iter (fun i -> if i.dst >= 0 then has_def.(i.dst) <- true; if i.dst2 >= 0 then has_def.(i.dst2) <- true) b.body);
    for v = 0 to n - 1 do if not has_def.(v) then rng.(v) <- full_of (get f.vty v) done;
    let set v r changed = if r <> rng.(v) then begin rng.(v) <- r; changed := true end in
    let instr_pass b changed =
      List.iter (fun i ->
          if i.dst >= 0 then set i.dst (eval st i b.bid) changed;
          if i.dst2 >= 0 then
            set i.dst2 (match i.op with Ovf _ -> { lo = 0L; hi = 1L } | _ -> full_of (get f.vty i.dst2)) changed) b.body in
    let passes = ref 0 and changed = ref true in
    while !changed && !passes < 60 do
      changed := false;
      incr passes;
      Array.iter (fun bid ->
          let b = f.blocks.(bid) in
          List.iter (fun p ->
              let old = rng.(p.pdst) in
              let nw = join old (List.fold_left (fun acc (pr, o) -> join acc (at st o pr)) bottom p.pargs) in
              let full = full_of p.pty in
              (* a bound that is still moving after a few rounds is given up *)
              let nw =
                if !passes > 3 && nw <> old && not (is_bottom old)
                then { lo = (if lt nw.lo old.lo then full.lo else nw.lo); hi = (if lt old.hi nw.hi then full.hi else nw.hi) }
                else nw in
              set p.pdst (meet nw full) changed) b.phis;
          instr_pass b changed) cfg.Cfg.rpo
    done;
    if !changed then false
    else begin
      (* and what the branches still say is won back *)
      for _ = 1 to 3 do
        let ch = ref false in
        Array.iter (fun bid ->
            let b = f.blocks.(bid) in
            List.iter (fun p ->
                let nw = List.fold_left (fun acc (pr, o) -> join acc (at st o pr)) bottom p.pargs in
                if not (is_bottom nw) then set p.pdst (meet rng.(p.pdst) nw) ch) b.phis;
            instr_pass b ch) cfg.Cfg.rpo
      done;
      let did = ref false in
      iter_blocks f (fun b ->
          let extra = ref [] in
          let at o = at st o b.bid in
          List.iter (fun i ->
              (match i.op with
               | Ovf (k, true, x, y) when i.dst >= 0 -> (
                   match arith i.ty k (at x) (at y) with
                   | Some _ ->
                       i.op <- Bin ((match k with OAdd -> Add | OSub -> Sub | OMul -> Mul), x, y);
                       if i.dst2 >= 0 then extra := (i, { op = Mov (C 0L); dst = i.dst2; dst2 = -1; ty = I32 }) :: !extra;
                       i.dst2 <- -1;
                       did := true
                   | None -> ())
               | Cmp (k, (I32 | I64), x, y) -> (
                   let known = (match decide k (at x) (at y) with Some v -> Some v | None -> implied st b.bid k x y) in
                   match known with
                   | Some v -> i.op <- Mov (C (if v then 1L else 0L)); did := true
                   | None -> ())
               | Bin (SRem, x, C k) when Opt.is_pow2 k && (let r = at x in not (is_bottom r) && nonneg r) -> i.op <- Bin (URem, x, C k); did := true
               | Bin (SDiv, x, C k) when Opt.is_pow2 k && (let r = at x in not (is_bottom r) && nonneg r) -> i.op <- Bin (UDiv, x, C k); did := true
               | _ -> ())) b.body;
          if !extra <> [] then
            b.body <- List.concat_map (fun i -> match List.assq_opt i !extra with Some z -> [ i; z ] | None -> [ i ]) b.body;
          (* a branch on what a branch that leads here already went one way on *)
          (match b.term with
           | Br ((V _ as c), t, e, _) when t <> e ->
               let known = ref None in
               edges st b.bid (-1) (fun c' taken -> if !known = None && c' = c then known := Some taken);
               (match !known with
                | Some taken -> b.term <- Jmp (if taken then t else e); did := true
                | None -> ())
           | _ -> ()));
      !did
    end
  end
