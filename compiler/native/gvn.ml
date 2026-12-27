(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Value numbering (section 11.7): a computation whose operands are the same as an earlier one's
   that dominates it is that earlier value, and a load of memory that nothing can have written
   since it was last read or written is the value last seen there. Computations are followed
   down the dominator tree; memory only along a path with no other way in, so that what holds
   at the end of a block holds at the start of the next. *)

open Ir

module M = Map.Make (struct type t = operand * int * ty let compare = compare end)

type base = Slot of int | Glob of string | Ptr of int | Other

let base_of = function
  | A (s, o) -> (Slot s, o)
  | G (s, o) -> (Glob s, o)
  | V x -> (Ptr x, 0)
  | _ -> (Other, 0)

let run (f : func) : bool =
  compute_preds f;
  let cfg = Cfg.compute f in
  let n = f.vty.len in
  (* slots whose address is used as a value: a pointer may reach them *)
  let escaped = Array.make (max 1 f.slots.len) false in
  let esc = function A (s, _) -> escaped.(s) <- true | _ -> () in
  iter_blocks f (fun b ->
      List.iter (fun p -> List.iter (fun (_, o) -> esc o) p.pargs) b.phis;
      List.iter (fun i ->
          match i.op with
          | Load (A _, _) -> ()
          | Store (_, A _, _, v) -> esc v
          | op -> List.iter esc (op_operands op)) b.body;
      List.iter esc (term_operands b.term));
  let may_alias (a1, o1, s1) (a2, o2, s2) =
    let b1, k1 = base_of a1 and b2, k2 = base_of a2 in
    let o1 = o1 + k1 and o2 = o2 + k2 in
    let overlap () = o1 < o2 + s2 && o2 < o1 + s1 in
    match b1, b2 with
    | Slot x, Slot y -> x = y && overlap ()
    | Glob x, Glob y -> x = y && overlap ()
    | Ptr x, Ptr y when x = y -> overlap ()
    | Slot _, Glob _ | Glob _, Slot _ -> false
    | Slot x, _ | _, Slot x -> escaped.(x)
    | _ -> true in
  let sub : operand option array = Array.make n None in
  let rec res o =
    match o with
    | V x when x < n -> (match sub.(x) with Some o' -> let r = res o' in sub.(x) <- Some r; r | None -> o)
    | _ -> o in
  let changed = ref false in
  let table : (ty * op, operand) Hashtbl.t = Hashtbl.create 256 in
  let ovf : (ty * op, int * int) Hashtbl.t = Hashtbl.create 64 in
  let end_mem : operand M.t array = Array.make f.nblocks M.empty in
  let operand_ty t = function V x -> get f.vty x | C _ -> t | F _ -> t | _ -> I64 in
  let visit bid : (ty * op) list * (ty * op) list =
    let b = f.blocks.(bid) in
    let added = ref [] and added_ovf = ref [] in
    let mem = ref (match b.preds with [ p ] when cfg.Cfg.num.(p) >= 0 && cfg.Cfg.num.(p) < cfg.Cfg.num.(bid) -> end_mem.(p) | _ -> M.empty) in
    let kill region = mem := M.filter (fun (a, o, t) _ -> not (may_alias (a, o, size_of t) region)) !mem in
    List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> (pr, res o)) p.pargs) b.phis;
    List.iter (fun i ->
        i.op <- map_op res i.op;
        match i.op with
        | Bin _ | Un _ | Cmp _ | Conv _ | Select _ ->
            let op = (match i.op with
                | Bin (((Add | Mul | And | Or | Xor | FAdd | FMul) as k), x, y) when compare x y > 0 -> Bin (k, y, x)
                | op -> op) in
            let key = (i.ty, op) in
            (match Hashtbl.find_opt table key with
             | Some o -> sub.(i.dst) <- Some o; i.op <- Nop; changed := true
             | None -> Hashtbl.add table key (V i.dst); added := key :: !added)
        | Load (a, off) -> (
            let key = (a, off, i.ty) in
            match M.find_opt key !mem with
            | Some o -> sub.(i.dst) <- Some o; i.op <- Nop; changed := true
            | None -> if M.cardinal !mem < 64 then mem := M.add key (V i.dst) !mem)
        | Store (t, a, off, v) ->
            kill (a, off, size_of t);
            if operand_ty t v = t && M.cardinal !mem < 64 then
              mem := M.add (a, off, t) (match v with C k -> C (Fold.norm t k) | v -> v) !mem
        | Memcpy (d, _, sz) -> kill (d, 0, sz)
        | AtomicAdd (a, _) -> kill (a, 0, 4)
        | Call _ -> mem := M.filter (fun (a, _, _) _ -> (match a with A (s, _) -> not escaped.(s) | _ -> false)) !mem
        | Ovf (k, signed, x, y) when i.dst >= 0 ->
            (* the same checked arithmetic again: the same result and the same flag *)
            let op = (match k with (OAdd | OMul) when compare x y > 0 -> Ovf (k, signed, y, x) | _ -> i.op) in
            let key = (i.ty, op) in
            (match Hashtbl.find_opt ovf key with
             | Some (d, d2) when i.dst2 < 0 || d2 >= 0 ->
                 sub.(i.dst) <- Some (V d);
                 if i.dst2 >= 0 then sub.(i.dst2) <- Some (V d2);
                 i.op <- Nop; changed := true
             | Some _ -> ()
             | None -> Hashtbl.add ovf key (i.dst, i.dst2); added_ovf := key :: !added_ovf)
        | Ovf _ | Mov _ | Nop -> ()) b.body;
    b.term <- map_term res b.term;
    end_mem.(bid) <- !mem;
    (!added, !added_ovf) in
  let stack = ref [ `Enter 0 ] in
  while !stack <> [] do
    match !stack with
    | `Enter b :: rest ->
        let added = visit b in
        stack := List.fold_left (fun acc c -> `Enter c :: acc) (`Leave added :: rest) cfg.Cfg.children.(b)
    | `Leave (added, added_ovf) :: rest ->
        List.iter (fun k -> Hashtbl.remove table k) added;
        List.iter (fun k -> Hashtbl.remove ovf k) added_ovf;
        stack := rest
    | [] -> ()
  done;
  if !changed then
    iter_blocks f (fun b ->
        List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> (pr, res o)) p.pargs) b.phis;
        List.iter (fun i -> if i.op <> Nop then i.op <- map_op res i.op) b.body;
        b.body <- List.filter (fun i -> i.op <> Nop) b.body;
        b.term <- map_term res b.term);
  !changed
