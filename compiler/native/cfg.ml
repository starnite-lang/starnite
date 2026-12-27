(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The shape of a function's graph: order, dominators, frontiers, loops. Call [Ir.compute_preds]
   first; a pass that changes the graph computes this again. *)

open Ir

type t = {
  rpo : int array;                (* the blocks, each before those it dominates *)
  num : int array;                (* a block's place in rpo *)
  idom : int array;               (* the entry is its own *)
  children : int list array;      (* of the dominator tree *)
  tin : int array;                (* a walk of that tree: when a block is entered and left *)
  tout : int array;
  depth : int array;              (* how many loops a block is in *)
  header : int array;             (* the header of the innermost loop a block is in, or -1 *)
  loops : (int * (int, unit) Hashtbl.t) list;     (* each loop: its header and its blocks, outer loops first *)
}

(* The successors in the order a walk should take them so that the likelier one comes out next
   to its block in the reverse postorder: the one to fall into is walked last. *)
let walk_succs = function
  | Br (_, a, b, h) when a <> b -> if h < 0 then [ a; b ] else [ b; a ]
  | t -> succs t

let compute (f : func) : t =
  let n = f.nblocks in
  let seen = Array.make n false in
  let post = ref [] in
  (* an explicit stack: a function can be thousands of blocks deep *)
  let stack = ref [ (0, walk_succs f.blocks.(0).term) ] in
  seen.(0) <- true;
  while !stack <> [] do
    match !stack with
    | (b, []) :: rest -> post := b :: !post; stack := rest
    | (b, s :: ss) :: rest ->
        stack := (b, ss) :: rest;
        if not seen.(s) then begin seen.(s) <- true; stack := (s, walk_succs f.blocks.(s).term) :: !stack end
    | [] -> ()
  done;
  let rpo = Array.of_list !post in
  let num = Array.make n (-1) in
  Array.iteri (fun i b -> num.(b) <- i) rpo;
  let idom = Array.make n (-1) in
  idom.(0) <- 0;
  let rec intersect a b =
    if a = b then a
    else if num.(a) > num.(b) then intersect idom.(a) b
    else intersect a idom.(b) in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = 1 to Array.length rpo - 1 do
      let b = rpo.(i) in
      let nw = List.fold_left (fun acc p ->
          if num.(p) < 0 || idom.(p) < 0 then acc else if acc < 0 then p else intersect p acc) (-1) f.blocks.(b).preds in
      if nw <> idom.(b) then begin idom.(b) <- nw; changed := true end
    done
  done;
  let children = Array.make n [] in
  for i = Array.length rpo - 1 downto 1 do
    let b = rpo.(i) in
    children.(idom.(b)) <- b :: children.(idom.(b))
  done;
  let tin = Array.make n 0 and tout = Array.make n 0 in
  let clock = ref 0 in
  let stack = ref [ (0, children.(0)) ] in
  tin.(0) <- 0;
  while !stack <> [] do
    match !stack with
    | (b, []) :: rest -> incr clock; tout.(b) <- !clock; stack := rest
    | (b, c :: cs) :: rest ->
        stack := (b, cs) :: rest;
        incr clock; tin.(c) <- !clock;
        stack := (c, children.(c)) :: !stack
    | [] -> ()
  done;
  let dominates a b = tin.(a) <= tin.(b) && tout.(b) <= tout.(a) in
  (* natural loops: the body of a back edge a -> h is what reaches a without passing h *)
  let depth = Array.make n 0 and header = Array.make n (-1) in
  let loops = ref [] in
  Array.iter (fun a ->
      List.iter (fun h -> if dominates h a then loops := (h, a) :: !loops) (succs f.blocks.(a).term)) rpo;
  (* the loops of one header are one loop *)
  let by_header = Hashtbl.create 8 in
  List.iter (fun (h, a) -> Hashtbl.replace by_header h (a :: (try Hashtbl.find by_header h with Not_found -> []))) !loops;
  let bodies = ref [] in
  Hashtbl.iter (fun h latches ->
      let inl = Hashtbl.create 16 in
      Hashtbl.replace inl h ();
      let work = ref latches in
      while !work <> [] do
        match !work with
        | b :: rest ->
            work := rest;
            if not (Hashtbl.mem inl b) then begin
              Hashtbl.replace inl b ();
              List.iter (fun p -> if num.(p) >= 0 then work := p :: !work) f.blocks.(b).preds
            end
        | [] -> ()
      done;
      bodies := (h, inl) :: !bodies) by_header;
  (* outer loops first, so that the innermost header is the one left standing *)
  let sorted = List.sort (fun (_, a) (_, b) -> compare (Hashtbl.length b) (Hashtbl.length a)) !bodies in
  List.iter (fun (h, inl) -> Hashtbl.iter (fun b () -> depth.(b) <- depth.(b) + 1; header.(b) <- h) inl) sorted;
  { rpo; num; idom; children; tin; tout; depth; header; loops = sorted }

let dominates c a b = c.tin.(a) <= c.tin.(b) && c.tout.(b) <= c.tout.(a)

(* dominance frontiers (Cooper, Harvey and Kennedy) *)
let frontiers (f : func) (c : t) : int list array =
  let df = Array.make f.nblocks [] in
  Array.iter (fun b ->
      let preds = List.filter (fun p -> c.num.(p) >= 0) f.blocks.(b).preds in
      if List.length preds >= 2 then
        List.iter (fun p ->
            let r = ref p in
            while !r <> c.idom.(b) do
              if not (List.mem b df.(!r)) then df.(!r) <- b :: df.(!r);
              r := c.idom.(!r)
            done) preds) c.rpo;
  df
