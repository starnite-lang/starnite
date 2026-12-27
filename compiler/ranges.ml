(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Pass 10a: range analysis and check removal (sections 12.3 and 17.2).

   The spec states the pass on Core. This compiler writes C straight from the typed tree, so the
   pass reads the typed tree: each function body is run once in the abstract, and what it finds
   is kept by the node it was found for. The C generator then asks, node by node, whether a
   bounds check, an overflow check, a test of a divisor, the range test of a conversion or the
   test of a ref against its pool can be left out.

   What is known at a point of the program:
   - for an integer variable, a field of one, or the length of an array in scope, a range of
     constants;
   - differences between two of them, x - y <= c, which is how "i is below len(xs)" is said: the
     bounds `len(v) + constant` of section 17.2;
   - the (pool, ref) pairs known to be good (section 12.3).
   Facts come from literals, ranges of for loops, the conditions of if and while, `check`, and
   earlier checks that passed. Loops are run to a fixed point; a bound that still moves on the
   third turn is given up (widened to no bound at all).

   A node is recorded as proven only by a run whose starting facts are settled, and only if every
   such run proves it: one that fails to makes the record a failure for good. A node the pass
   never reaches is not proven. So a mistake here can only be a proof of something false, and a
   debug build (and any build with STN_CHECK_RANGES) keeps every removed check as a test that
   stops with `compiler fault`: the fuzzer runs its programs that way. *)

open Syntax
open Types

let enabled = ref (Sys.getenv_opt "STN_NO_RANGES" = None)

(* ---------- numbers ---------- *)

let ninf = Int64.min_int
let pinf = Int64.max_int
let max_len = Int64.shift_left 1L 40           (* STN_MAX_ALLOC: no array is longer *)
let max_slots = 0xFFFFFFFEL                    (* no pool has more slots *)

type ov = Ok of int64 | Over | Under

let add_ov a b =
  let s = Int64.add a b in
  if Int64.compare (Int64.logand (Int64.logxor a s) (Int64.logxor b s)) 0L < 0 then (if Int64.compare a 0L < 0 then Under else Over)
  else Ok s

let sub_ov a b =
  let s = Int64.sub a b in
  if Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a s)) 0L < 0 then (if Int64.compare a 0L < 0 then Under else Over)
  else Ok s

let mul_ov a b =
  if a = 0L || b = 0L then Ok 0L
  else if (a = -1L && b = Int64.min_int) || (b = -1L && a = Int64.min_int) then Over
  else
    let p = Int64.mul a b in
    if Int64.div p b <> a then (if (Int64.compare a 0L < 0) <> (Int64.compare b 0L < 0) then Under else Over) else Ok p

(* Bounds are numbers of the type's own range: for a 64-bit integer the smallest and the largest
   are bounds like any other, and arithmetic on bounds stops at them. *)
let sat = function Ok s -> s | Over -> pinf | Under -> ninf
let add_s a b = sat (add_ov a b)
let sub_s a b = sat (sub_ov a b)
let mul_s a b = sat (mul_ov a b)
let imin (a : int64) b = if Int64.compare a b <= 0 then a else b
let imax (a : int64) b = if Int64.compare a b >= 0 then a else b
let lt (a : int64) b = Int64.compare a b < 0
let le (a : int64) b = Int64.compare a b <= 0

let krange (k : ikind) : int64 * int64 =
  match k with
  | IInt | I64 -> (ninf, pinf)
  | I8 -> (-128L, 127L) | I16 -> (-32768L, 32767L) | I32 -> (-2147483648L, 2147483647L)
  | U8 -> (0L, 255L) | U16 -> (0L, 65535L) | U32 -> (0L, 4294967295L)
  (* a U64 can be larger than any bound here: it is never tracked (see [tracked_kind]) *)
  | U64 -> (0L, pinf)

let tracked_kind (k : ikind) = k <> U64

(* ---------- what facts are about ---------- *)

(* A place: a variable, then fields, tuple positions and elements. An element is named by the
   variable that indexes it, which is never one that can be assigned. [W] stands for any element,
   in the place a write goes to. *)
type comp = F of string | I of int | W

(* 0: the integer at the place; 1: the length of the array there; 2: the slots of the pool there *)
type sym = int * comp list * int

let k_val = 0 and k_len = 1 and k_slots = 2

module SM = Map.Make (struct type t = sym let compare = compare end)
module DM = Map.Make (struct type t = sym * sym let compare = compare end)

type env = {
  num : (int64 * int64) SM.t;                (* a range for a symbol; none: the range of its type *)
  dif : int64 DM.t;                          (* (x, y) -> c: x - y <= c *)
  valid : ((int * comp list) * (int * comp list)) list;   (* (pool, ref): the pool holds the element of the ref *)
}

type state = Bot | Env of env

let empty = { num = SM.empty; dif = DM.empty; valid = [] }

(* the range a symbol has by its type alone; filled in as symbols are met *)
let sym_range : (sym, int64 * int64) Hashtbl.t = Hashtbl.create 64

let default_range (s : sym) =
  match Hashtbl.find_opt sym_range s with
  | Some r -> r
  | None -> (match s with (_, _, 1) -> (0L, max_len) | (_, _, 2) -> (0L, max_slots) | _ -> (ninf, pinf))

let num_of (e : env) (s : sym) = match SM.find_opt s e.num with Some r -> r | None -> default_range s

let set_num (e : env) (s : sym) (lo, hi) =
  let dl, dh = default_range s in
  let lo = imax lo dl and hi = imin hi dh in
  if lo = dl && hi = dh then { e with num = SM.remove s e.num } else { e with num = SM.add s (lo, hi) e.num }

let meet_num (e : env) (s : sym) (lo, hi) =
  let l, h = num_of e s in
  set_num e s (imax l lo, imin h hi)

let add_dif (e : env) (x : sym) (y : sym) (c : int64) =
  if x = y then e
  else match DM.find_opt (x, y) e.dif with
    | Some c' when le c' c -> e
    | _ -> { e with dif = DM.add (x, y) c e.dif }

(* The best known bound of x - y: said outright, by their ranges, or through one symbol between. *)
let dif_bound (e : env) (x : sym) (y : sym) : int64 option =
  if x = y then Some 0L
  else begin
    let best = ref (DM.find_opt (x, y) e.dif) in
    let take c = match !best with Some b when le b c -> () | _ -> best := Some c in
    let _, xh = num_of e x and yl, _ = num_of e y in
    (match sub_ov xh yl with Ok c when xh <> pinf && yl <> ninf -> take c | _ -> ());
    DM.iter (fun (a, z) c1 ->
        if a = x && z <> y then
          match DM.find_opt (z, y) e.dif with
          | Some c2 -> (match add_ov c1 c2 with Ok c -> take c | _ -> ())
          | None ->
              (* x - z <= c1 and z at most its range's top *)
              let _, zh = num_of e z in
              if zh <> pinf && yl <> ninf then (match add_ov c1 zh with Ok t -> (match sub_ov t yl with Ok c -> take c | _ -> ()) | _ -> ()))
      e.dif;
    !best
  end

(* the least and the most a symbol can be, by its range and by one difference *)
let lower (e : env) (s : sym) : int64 =
  let l, _ = num_of e s in
  DM.fold (fun (a, b) c acc ->
      (* a - s <= c, so s >= a - c *)
      if b = s then (let al, _ = num_of e a in if al = ninf then acc else imax acc (sub_s al c)) else acc)
    e.dif l

let upper (e : env) (s : sym) : int64 =
  let _, h = num_of e s in
  DM.fold (fun (a, b) c acc ->
      if a = s then (let _, bh = num_of e b in if bh = pinf then acc else imin acc (add_s bh c)) else acc)
    e.dif h

(* [p] is a prefix of [q], an element matching any element *)
let rec prefix (p : comp list) (q : comp list) =
  match p, q with
  | [], _ -> true
  | _, [] -> false
  | a :: p', b :: q' -> (a = b || (match a, b with (I _ | W), (I _ | W) -> true | _ -> false)) && prefix p' q'

let mentions (v : int) (path : comp list) = List.exists (function I w -> w = v | _ -> false) path

(* variables that stand for an element of an array a loop visits with mut: a write through one is
   a write to that element *)
let aliases : (int, int * comp list) Hashtbl.t = Hashtbl.create 8

let remove_syms (e : env) (dead : sym -> bool) (dead_place : int * comp list -> bool) : env =
  { num = SM.filter (fun s _ -> not (dead s)) e.num;
    dif = DM.filter (fun (a, b) _ -> not (dead a || dead b)) e.dif;
    valid = List.filter (fun (p, r) -> not (dead_place p || dead_place r)) e.valid }

(* everything at or under the place (root, p) may have changed, but for [keep] *)
let rec kill_prefix ?keep (e : env) ((root, p) : int * comp list) : env =
  let e = remove_syms e (fun ((r, q, _) as s) -> r = root && prefix p q && Some s <> keep) (fun (r, q) -> r = root && prefix p q) in
  match Hashtbl.find_opt aliases root with
  | Some (r, base) -> kill_prefix e (r, base @ p)
  | None -> e

(* One symbol is given up; what followed from it between two others is kept. *)
let kill_sym (e : env) (s : sym) : env =
  let ins = DM.fold (fun (a, b) c acc -> if b = s && a <> s then (a, c) :: acc else acc) e.dif [] in
  let outs = DM.fold (fun (a, b) c acc -> if a = s && b <> s then (b, c) :: acc else acc) e.dif [] in
  let e = if List.length ins * List.length outs > 16 then e
    else List.fold_left (fun e (a, c1) -> List.fold_left (fun e (b, c2) ->
        match add_ov c1 c2 with Ok c -> add_dif e a b c | _ -> e) e outs) e ins in
  { e with num = SM.remove s e.num; dif = DM.filter (fun (a, b) _ -> a <> s && b <> s) e.dif }

(* a variable is declared again, or leaves its scope *)
let kill_var (e : env) (v : int) : env =
  let e = if SM.mem (v, [], k_val) e.num || DM.exists (fun (a, b) _ -> a = (v, [], k_val) || b = (v, [], k_val)) e.dif
    then kill_sym e (v, [], k_val) else e in
  remove_syms e (fun (r, q, _) -> r = v || mentions v q) (fun (r, q) -> r = v || mentions v q)

(* the symbol becomes itself plus something in [dl, dh]; ninf and pinf: no bound on that side *)
let shift (e : env) (s : sym) (dl : int64) (dh : int64) : env =
  let l, h = num_of e s in
  let l' = if dl = ninf || l = ninf then ninf else add_s l dl and h' = if dh = pinf || h = pinf then pinf else add_s h dh in
  let dif = DM.fold (fun (a, b) c acc ->
      if a = s && b = s then acc
      else if a = s then (if dh = pinf then acc else match add_ov c dh with Ok c' -> DM.add (a, b) c' acc | _ -> acc)
      else if b = s then (if dl = ninf then acc else match sub_ov c dl with Ok c' -> DM.add (a, b) c' acc | _ -> acc)
      else DM.add (a, b) c acc) e.dif DM.empty in
  set_num { e with dif; num = SM.remove s e.num } s (l', h')

let join (a : state) (b : state) : state =
  match a, b with
  | Bot, x | x, Bot -> x
  | Env x, Env y ->
      if x == y then a else
      let num = SM.merge (fun s p q ->
          match p, q with
          | Some (l1, h1), Some (l2, h2) -> Some (imin l1 l2, imax h1 h2)
          | Some (l1, h1), None | None, Some (l1, h1) ->
              let l2, h2 = default_range s in
              let l = imin l1 l2 and h = imax h1 h2 in
              if l = l2 && h = h2 then None else Some (l, h)
          | None, None -> None) x.num y.num in
      let side (p : env) (q : env) acc =
        DM.fold (fun (s, t) c acc ->
            if DM.mem (s, t) acc then acc
            else match dif_bound q s t with
              | Some c' -> DM.add (s, t) (imax c c') acc
              | None -> acc) p.dif acc in
      let dif = side y x (side x y DM.empty) in
      Env { num; dif; valid = List.filter (fun p -> List.mem p y.valid) x.valid }

(* [head] with each of its facts that [next] does not bear out given up ([hard]) or loosened to
   what both bear out. The result is [head] itself exactly when [next] bears all of it out. *)
let weaken ~hard (head : env) (next : env) : env =
  let changed = ref false in
  let num = SM.filter_map (fun s (l, h) ->
      let l', h' = num_of next s in
      let dl, dh = default_range s in
      let l2 = if le l l' then l else (changed := true; if hard then dl else l')
      and h2 = if le h' h then h else (changed := true; if hard then dh else h') in
      if l2 = dl && h2 = dh then None else Some (l2, h2)) head.num in
  let dif = DM.filter_map (fun (s, t) c ->
      match dif_bound next s t with
      | Some c' when le c' c -> Some c
      | Some c' when not hard -> changed := true; Some c'
      | _ -> changed := true; None) head.dif in
  let valid = List.filter (fun p -> List.mem p next.valid || (changed := true; false)) head.valid in
  if !changed then { num; dif; valid } else head

(* ---------- abstract values ---------- *)

(* What is known of an integer expression, or of the length of an array expression: a range, and
   symbols it is equal to, at most or at least, each with a constant added. *)
type aval = { lo : int64; hi : int64; eq : (sym * int64) option; ub : (sym * int64) list; lb : (sym * int64) list;
              ubd : (sym * sym * int64) list }   (* (p, q, c): at most p - q + c, as `hi - lo` is and half of it *)

let top = { lo = ninf; hi = pinf; eq = None; ub = []; lb = []; ubd = [] }
let range lo hi = { top with lo; hi }
let const n = range n n
let of_kind k = let l, h = krange k in range l h
let ubs v = match v.eq with Some x -> x :: v.ub | None -> v.ub
let lbs v = match v.eq with Some x -> x :: v.lb | None -> v.lb
let is_const v = v.lo = v.hi
let keep4 l = match l with a :: b :: c :: d :: _ :: _ -> [ a; b; c; d ] | _ -> l
let clamp k v = let l, h = krange k in { v with lo = imax v.lo l; hi = imin v.hi h }

let shift_syms (xs : (sym * int64) list) (d : int64) = List.filter_map (fun (s, k) -> match add_ov k d with Ok k' -> Some (s, k') | _ -> None) xs

let av_add a b =
  { lo = add_s a.lo b.lo; hi = add_s a.hi b.hi;
    eq = (match a.eq, b.eq with
        | Some (s, k), _ when is_const b -> (match add_ov k b.lo with Ok k' -> Some (s, k') | _ -> None)
        | _, Some (s, k) when is_const a -> (match add_ov k a.lo with Ok k' -> Some (s, k') | _ -> None)
        | _ -> None);
    ub = keep4 ((if b.hi = pinf then [] else shift_syms a.ub b.hi) @ (if a.hi = pinf then [] else shift_syms b.ub a.hi)
                @ (if b.hi = pinf || is_const b then [] else shift_syms (Option.to_list a.eq) b.hi)
                @ (if a.hi = pinf || is_const a then [] else shift_syms (Option.to_list b.eq) a.hi));
    lb = keep4 ((if b.lo = ninf then [] else shift_syms a.lb b.lo) @ (if a.lo = ninf then [] else shift_syms b.lb a.lo)
                @ (if b.lo = ninf || is_const b then [] else shift_syms (Option.to_list a.eq) b.lo)
                @ (if a.lo = ninf || is_const a then [] else shift_syms (Option.to_list b.eq) a.lo));
    ubd = [] }
  |> fun v ->
  (* q + (at most p - q + c) is at most p + c *)
  let through x y = List.filter_map (fun (p, q, c) ->
      match x.eq with
      | Some (s, k) when s = q -> (match add_ov c k with Ok c' -> Some (p, c') | _ -> None)
      | _ -> None) y.ubd in
  { v with ub = keep4 (through a b @ through b a @ v.ub) }

let neg_const (c : int64) = if c = Int64.min_int then None else Some (Int64.neg c)

(* a - b; the differences known between their symbols bound it as well *)
let av_sub (e : env) a b =
  let lo = ref (sub_s a.lo b.hi) and hi = ref (sub_s a.hi b.lo) in
  List.iter (fun (sa, ka) -> List.iter (fun (sb, kb) ->
      match dif_bound e sa sb with
      | Some d -> (match add_ov d ka with Ok t -> (match sub_ov t kb with Ok c -> hi := imin !hi c | _ -> ()) | _ -> ())
      | None -> ()) (lbs b)) (ubs a);
  List.iter (fun (sa, ka) -> List.iter (fun (sb, kb) ->
      match dif_bound e sb sa with
      | Some d -> (match neg_const d with
          | Some nd -> (match add_ov nd ka with Ok t -> (match sub_ov t kb with Ok c -> lo := imax !lo c | _ -> ()) | _ -> ())
          | None -> ())
      | None -> ()) (ubs b)) (lbs a);
  let down xs (d : int64) = List.filter_map (fun (s, k) -> match sub_ov k d with Ok k' -> Some (s, k') | _ -> None) xs in
  { lo = !lo; hi = !hi;
    eq = (match a.eq with Some (s, k) when is_const b -> (match sub_ov k b.lo with Ok k' -> Some (s, k') | _ -> None) | _ -> None);
    ub = keep4 ((if b.lo = ninf then [] else down a.ub b.lo) @ (if b.lo = ninf || is_const b then [] else down (Option.to_list a.eq) b.lo));
    lb = keep4 ((if b.hi = pinf then [] else down a.lb b.hi) @ (if b.hi = pinf || is_const b then [] else down (Option.to_list a.eq) b.hi));
    ubd = (match a.eq, b.eq with
        | Some (p, kp), Some (q, kq) when p <> q -> (match sub_ov kp kq with Ok c -> [ (p, q, c) ] | _ -> [])
        | _ -> []) }

let av_mul a b =
  if is_const b && b.lo = 1L then a
  else if is_const a && a.lo = 1L then b
  else begin
    let cs = [ mul_s a.lo b.lo; mul_s a.lo b.hi; mul_s a.hi b.lo; mul_s a.hi b.hi ] in
    range (List.fold_left imin pinf cs) (List.fold_left imax ninf cs)
  end

let div_s a b = if b = 0L then 0L else if a = Int64.min_int && b = -1L then pinf else Int64.div a b

let av_div a b =
  if le 1L b.lo then begin
    let cs = [ div_s a.lo b.lo; div_s a.lo b.hi; div_s a.hi b.lo; div_s a.hi b.hi ] in
    let r = range (List.fold_left imin pinf cs) (List.fold_left imax ninf cs) in
    (* a nonnegative number divided by one or more is no larger than it was, and one of 1 or more
       divided by 2 or more is smaller *)
    let less = if le 1L a.lo && le 2L b.lo then -1L else 0L in
    if le 0L a.lo then { r with ub = keep4 (shift_syms (ubs a) less);
                                ubd = List.filter_map (fun (p, q, c) -> match add_ov c less with Ok c' -> Some (p, q, c') | _ -> None) a.ubd }
    else r
  end
  else if le b.hi (-1L) then begin
    let cs = [ div_s a.lo b.lo; div_s a.lo b.hi; div_s a.hi b.lo; div_s a.hi b.hi ] in
    range (List.fold_left imin pinf cs) (List.fold_left imax ninf cs)
  end
  else top

let av_mod a b =
  if le 1L b.lo then begin
    let m = sub_s b.hi 1L in
    let lo = if le 0L a.lo then 0L else imax a.lo (sub_s 0L m) and hi = if le a.hi 0L then 0L else imin a.hi m in
    { lo; hi; eq = None;
      ub = keep4 (shift_syms (ubs b) (-1L) @ (if le 0L a.lo then ubs a else []));
      lb = []; ubd = [] }
  end
  else top

let av_join a b =
  { lo = imin a.lo b.lo; hi = imax a.hi b.hi;
    eq = (if a.eq = b.eq then a.eq else None);
    ub = List.filter_map (fun (s, k) -> match List.assoc_opt s (ubs b) with Some k' -> Some (s, imax k k') | None -> None) (ubs a)
         |> List.filter (fun x -> Some x <> (if a.eq = b.eq then a.eq else None));
    lb = List.filter_map (fun (s, k) -> match List.assoc_opt s (lbs b) with Some k' -> Some (s, imin k k') | None -> None) (lbs a)
         |> List.filter (fun x -> Some x <> (if a.eq = b.eq then a.eq else None));
    ubd = [] }

(* ---------- the record ---------- *)

type kind = Index | Place | Overflow | Division | Conversion | PoolRef | PoolPlace

let kind_tag = function Index -> 0 | Place -> 1 | Overflow -> 2 | Division -> 3 | Conversion -> 4 | PoolRef -> 5 | PoolPlace -> 6

(* by place in the source and kind, then by the node itself: a node is found by identity, since
   two nodes can stand at one place (what a rewrite of the checker made, a constant used twice) *)
let table : (string * int * int * int, (texpr * bool ref * string ref) list) Hashtbl.t = Hashtbl.create 256

let key (k : kind) (e : texpr) = (e.l.file, e.l.line, e.l.col, kind_tag k)

let find (k : kind) (e : texpr) =
  match Hashtbl.find_opt table (key k e) with
  | Some l -> List.find_opt (fun (n, _, _) -> n == e) l
  | None -> None

let proven (k : kind) (e : texpr) : bool =
  !enabled && (match find k e with Some (_, ok, _) -> !ok | None -> false)

(* why a check was kept, when the pass looked at it *)
let reason (k : kind) (e : texpr) : string option =
  match find k e with Some (_, ok, why) when not !ok -> Some !why | _ -> None

(* --explain-checks: the checks the generated code keeps, each with why (section 19.3) *)
let explaining = ref false
let kept : (loc * kind * string) list ref = ref []

let kind_name = function
  | Index | Place -> "bounds check" | Overflow -> "overflow check" | Division -> "check of the divisor"
  | Conversion -> "range check of a conversion" | PoolRef | PoolPlace -> "ref check"

(* the generator kept the check of this node *)
let keep (k : kind) (e : texpr) =
  if !explaining then
    kept := (e.l, k, (if not !enabled then "the range analysis is off"
                      else match reason k e with Some w -> w | None -> "the range analysis does not follow this code")) :: !kept

(* the list, in the order of the source, each place once *)
let kept_list () : (loc * string) list =
  let rows = List.map (fun ((l : loc), k, why) -> ((l.file, l.line, l.col, kind_tag k), (l, Printf.sprintf "%s kept: %s" (kind_name k) why))) !kept in
  let rows = List.sort_uniq (fun (a, _) (b, _) -> compare a b) rows in
  List.map snd rows

type entry = { node : texpr; ekind : kind; ok : bool; why : string }

(* what the run now going has found; a run whose starting facts turn out not to hold is dropped *)
let buffers : entry list ref list ref = ref []

let record (k : kind) (e : texpr) (ok : bool) (why : unit -> string) =
  match !buffers with
  | b :: _ -> b := { node = e; ekind = k; ok; why = (if ok then "" else why ()) } :: !b
  | [] -> ()

let commit (entries : entry list) =
  match !buffers with
  | b :: _ -> b := entries @ !b
  | [] ->
      List.iter (fun en ->
          match find en.ekind en.node with
          | Some (_, ok, why) -> if not en.ok && !ok then (ok := false; why := en.why)
          | None ->
              let k = key en.ekind en.node in
              Hashtbl.replace table k ((en.node, ref en.ok, ref en.why) :: (try Hashtbl.find table k with Not_found -> [])))
        entries

(* ---------- the tree ---------- *)

let int_kind (t : ty) : ikind option = match repr t with TInt k when tracked_kind k -> Some k | _ -> None
let is_array (t : ty) = match repr t with TArray _ -> true | _ -> false
let is_pool (t : ty) = match repr t with TNamed ("Pool", _) -> true | _ -> false
(* a fixed-size array (section 3.6): its length is the number in its type, where that is known *)
let is_fixed (t : ty) = fixed_parts t <> None
let fixed_len (t : ty) : (int64 * int64) = match fixed_parts t with Some (_, Some n) -> (Int64.of_int n, Int64.of_int n) | _ -> (0L, 65536L)
let is_ref (t : ty) = match repr t with TNamed ("Ref", _) -> true | _ -> false

(* a variable whose value only this function's own statements change *)
let trackable (v : var) = not v.vcell && not (v.vmut && v.vcaptured)
let immutable (v : var) = (not v.vmut) && (not v.vcell) && v.vkind <> VParam MMut

(* the place an expression reads, when its value stays put while nothing writes there *)
let rec place_of (e : texpr) : (int * comp list) option =
  match e.e with
  | XVar v when trackable v -> Some (v.vid, [])
  | XField (b, _, f) -> Option.map (fun (r, p) -> (r, p @ [ F f ])) (place_of b)
  | XTupleGet (b, i) -> Option.map (fun (r, p) -> (r, p @ [ F (string_of_int i) ])) (place_of b)
  | XIndex (b, { e = XVar i; _ }) when immutable i -> Option.map (fun (r, p) -> (r, p @ [ I i.vid ])) (place_of b)
  | _ -> None

(* the place a write through the expression reaches: every element of an array it goes through *)
let rec write_prefix (e : texpr) : (int * comp list) option =
  match e.e with
  | XVar v -> Some (v.vid, [])
  | XField (b, _, f) -> Option.map (fun (r, p) -> (r, p @ [ F f ])) (write_prefix b)
  | XTupleGet (b, i) -> Option.map (fun (r, p) -> (r, p @ [ F (string_of_int i) ])) (write_prefix b)
  | XIndex (b, _) -> Option.map (fun (r, p) -> (r, p @ [ W ])) (write_prefix b)
  (* a place a call lends: somewhere inside what its mut argument, or else its first, names *)
  | XCall (_, args, _) -> (
      match List.find_opt (fun (a : targ) -> a.amode = MMut) args with
      | Some a -> write_prefix a.a
      | None -> (match args with a :: _ -> write_prefix a.a | [] -> None))
  | _ -> None

let place_prefix (p : place) : (int * comp list) option =
  match p.via with
  | Some call -> write_prefix call
  | None -> Some (p.root.vid, List.map (function PField (_, f) -> F f | PTupleIx i -> F (string_of_int i) | PIndex _ -> W) p.path)

let rec pat_vars (p : tpat) : var list =
  match p with
  | TPWild | TPLit _ -> []
  | TPVar v -> [ v ]
  | TPVariant (_, _, _, ps) | TPStruct (_, _, ps) | TPTuple ps | TPArray (ps, _) -> List.concat_map pat_vars ps
  | TPErrType (_, p) -> pat_vars p

(* Everything a piece of the program may write, as places, and the variables it declares. With
   [adds_ok], putting an element into a pool is not counted: it takes nothing out. *)
let cur_mut_params : int list ref = ref []

let writes ?(adds_ok = false) (es : texpr list) : (int * comp list) list * int list =
  let ws = ref [] and vs = ref [] in
  let w p = match p with Some x -> ws := x :: !ws | None -> () in
  let rec ex (e : texpr) =
    match e.e with
    | XLit _ | XVar _ | XFnRef _ | XNone | XLambda _ -> ()
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter ex es
    | XCall (cl, args, _) ->
        (match cl with CClosure f -> ex f | _ -> ());
        List.iter (fun (a : targ) ->
            ex a.a;
            if a.amode = MMut then (match cl with
                | CBuiltin ("add@Pool", _) when adds_ok -> ()
                | _ -> w (write_prefix a.a))) args
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> ex b
    | XIndex (a, b) | XBin (_, a, b) -> ex a; ex b
    | XSlice (a, b, c) | XIf (a, b, c) -> ex a; ex b; ex c
    | XBlock (ss, v) -> List.iter st ss; ex v
    | XMatch (s, arms) ->
        ex s;
        List.iter (fun (a : tarm) -> List.iter (fun (v : var) -> vs := v.vid :: !vs) (pat_vars a.pat); Option.iter ex a.guard; ex a.body) arms
    | XComp (b, comps) ->
        List.iter (fun (c : tcomp) -> List.iter (fun (v : var) -> vs := v.vid :: !vs) (pat_vars c.cvar); it c.csrc; Option.iter ex c.ccond) comps;
        ex b
  and it = function
    | IRange (a, b) -> ex a; ex b
    | IArray (a, m) -> ex a; if m = MMut then w (Option.map (fun (r, p) -> (r, p @ [ W ])) (write_prefix a))
  and st (s : tstmt) =
    match s.st with
    | SLet (p, e) -> List.iter (fun (v : var) -> vs := v.vid :: !vs) (pat_vars p); ex e
    | SVar (v, e) -> vs := v.vid :: !vs; ex e
    | SAssign (p, e) ->
        ex e; Option.iter ex p.via; List.iter (function PIndex i -> ex i | _ -> ()) p.path;
        w (place_prefix p)
    | SYield e ->
        (* while the function waits, its caller may change what it lent as mut *)
        ex e; List.iter (fun v -> ws := (v, []) :: !ws) !cur_mut_params
    | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SLend e -> ex e
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> ex c; ex b
    | SFor (p, src, b) -> List.iter (fun (v : var) -> vs := v.vid :: !vs) (pat_vars p); it src; ex b
    | SLocalFn (v, _) -> vs := v.vid :: !vs
  in
  List.iter ex es;
  (!ws, !vs)

let havoc (st : state) ((ws, vs) : (int * comp list) list * int list) : state =
  match st with
  | Bot -> Bot
  | Env e ->
      let e = List.fold_left (fun e w -> kill_prefix e w) e ws in
      Env (List.fold_left kill_var e vs)

(* ---------- the run ---------- *)

type loop_ctx = { mutable breaks : state; mutable conts : state }

type run = {
  prog : tprog;
  mutable loops : loop_ctx list;
  mut_params : int list;                     (* what a caller may change while a yield waits *)
  mutable visits : int;
  mutable budget : int;
  warm : (string * int * int, (tstmt * env) list) Hashtbl.t;   (* the settled facts at the head of each loop, from its last run *)
  mutable ghosts : (tstmt * int) list;       (* symbols for the two ends of each range a loop runs over, as they were when the loop began *)
  mutable comp_nodes : (texpr * tstmt) list; (* a comprehension's loop is no statement: one stands for it, by its source *)
}

let ghost_counter = ref 0

let sym_of_place (r : run) ((root, path) : int * comp list) (k : int) (t : ty) : sym =
  ignore r;
  let s = (root, path, k) in
  if k = k_val && not (Hashtbl.mem sym_range s) then
    (match int_kind t with Some ik -> let rg = krange ik in if rg <> (ninf, pinf) then Hashtbl.replace sym_range s rg | None -> ());
  s

let av_of_sym (e : env) (s : sym) : aval =
  let lo = lower e s and hi = upper e s in
  { lo; hi; eq = Some (s, 0L); ub = []; lb = []; ubd = [] }

(* the symbol takes the value v, which was worked out before this *)
let assign_sym (e : env) (s : sym) (v : aval) : env =
  let self_ub = List.assoc_opt s (ubs v) and self_lb = List.assoc_opt s (lbs v) in
  let e =
    match self_ub, self_lb with
    | None, None -> kill_sym e s
    | _ -> shift e s (match self_lb with Some c -> c | None -> ninf) (match self_ub with Some c -> c | None -> pinf)
  in
  let e = meet_num e s (v.lo, v.hi) in
  (* what is known of a symbol it is equal to holds of it too *)
  let e = match v.eq with
    | Some (t, k) when t <> s ->
        let near = DM.fold (fun (a, b) c acc -> if (a = t && b <> s) || (b = t && a <> s) then (a, b, c) :: acc else acc) e.dif [] in
        if List.length near > 12 then e
        else List.fold_left (fun e (a, b, c) ->
            if a = t then (match add_ov c k with Ok c' -> add_dif e s b c' | _ -> e)
            else (match sub_ov c k with Ok c' -> add_dif e a s c' | _ -> e)) e near
    | _ -> e in
  let e = List.fold_left (fun e (t, k) -> if t = s then e else add_dif e s t k) e (ubs v) in
  List.fold_left (fun e (t, k) -> if t = s then e else match neg_const k with Some nk -> add_dif e t s nk | None -> e) e (lbs v)

(* v - w <= c is now known *)
let assume_le (st : state) (v : aval) (w : aval) (c : int64) : state =
  match st with
  | Bot -> Bot
  | Env e ->
      (* by the ranges alone it may be impossible *)
      if lt (add_s w.hi c) v.lo then Bot
      else begin
        let e = match v.eq with
          | Some (s, k) -> meet_num e s (ninf, sub_s (add_s w.hi c) k)
          | None -> e in
        let e = match w.eq with
          | Some (t, m) -> meet_num e t (sub_s (sub_s v.lo c) m, pinf)
          | None -> e in
        let e = match v.eq with
          | Some (s, k) ->
              List.fold_left (fun e (u, d) ->
                  match add_ov c d with Ok t -> (match sub_ov t k with Ok c' -> add_dif e s u c' | _ -> e) | _ -> e) e (ubs w)
          | None -> e in
        let e = match w.eq with
          | Some (t, m) ->
              List.fold_left (fun e (u, d) ->
                  if v.eq <> None && Some (u, d) = v.eq then e
                  else match add_ov m c with Ok x -> (match sub_ov x d with Ok c' -> add_dif e u t c' | _ -> e) | _ -> e) e (lbs v)
          | None -> e in
        Env e
      end

(* v and w differ: when one is a constant at an end of the other's range, that end moves in *)
let assume_ne (st : state) (v : aval) (w : aval) : state =
  let one st (v : aval) (w : aval) =
    match st, v.eq with
    | Env e, Some (s, k) when w.lo = w.hi ->
        let c = w.lo in
        let lo, hi = lower e s, upper e s in
        (match sub_ov c k with
         | Ok c' ->
             if lo = c' && hi = c' then Bot
             else if lo = c' then Env (meet_num e s (add_s c' 1L, pinf))
             else if hi = c' then Env (meet_num e s (ninf, sub_s c' 1L))
             else st
         | _ -> st)
    | _ -> st in
  one (one st v w) w v

let callee_name (r : run) (cl : callee) : string =
  match cl with
  | CBuiltin (n, _) -> n
  | CFn (u, _) -> (match Hashtbl.find_opt r.prog.fns u with Some tf when tf.fsig.smodule = "core" -> "core:" ^ tf.fsig.sdisplay | _ -> "")
  | _ -> ""

let show_range (v : aval) =
  let b x = if x = ninf then "any" else if x = pinf then "any" else Int64.to_string x in
  if v.lo = v.hi then Printf.sprintf "it is %s" (b v.lo)
  else if v.lo = ninf && v.hi = pinf then "nothing bounds it"
  else if v.lo = ninf then Printf.sprintf "it may be anything up to %s" (b v.hi)
  else if v.hi = pinf then Printf.sprintf "it is at least %s, with no bound above" (b v.lo)
  else Printf.sprintf "it is between %s and %s" (b v.lo) (b v.hi)

let rec expr (r : run) (st : state) (e : texpr) : state * aval =
  match st with
  | Bot -> (Bot, top)
  | Env env ->
  r.visits <- r.visits + 1;
  match e.e with
  | XLit (LInt s) -> (
      match int_kind e.ty with
      | Some _ -> (st, (try const (Values.parse_int_lit s) with _ -> top))
      | None -> (st, top))
  | XLit _ | XNone | XFnRef _ -> (st, top)
  | XVar _ | XField _ | XTupleGet _ -> read r st e
  | XFStr es | XTuple es | XStruct (_, _, es) | XVariant (_, _, _, es) -> (List.fold_left (fun st x -> fst (expr r st x)) st es, top)
  | XArray es ->
      let st = List.fold_left (fun st x -> fst (expr r st x)) st es in
      (st, const (Int64.of_int (List.length es)))
  | XIndex (a, i) -> read r st e
  | XSlice (a, lo, hi) ->
      let st, _ = expr r st a in
      let st, vl = expr r st lo in
      let st, vh = expr r st hi in
      (* a slice that did not trap has 0 <= lo <= hi <= the length *)
      (st, if is_array e.ty then (match st with Env en -> let d = av_sub en vh vl in { d with lo = imax d.lo 0L; hi = imin d.hi max_len } | Bot -> top) else top)
  | XIf (c, a, b) ->
      let t, f = cond r st c in
      let sa, va = expr r t a in
      let sb, vb = expr r f b in
      (join sa sb, (match sa, sb with Bot, _ -> vb | _, Bot -> va | _ -> av_join va vb))
  | XBlock (ss, v) ->
      let st = List.fold_left (stmt r) st ss in
      expr r st v
  | XMatch (s, arms) -> match_ r st e s arms
  | XLambda lam -> lambda r env lam; (st, top)
  | XBin ((And | Or), _, _) | XNot _ -> let t, f = cond r st e in (join t f, top)
  | XBin ((Eq | Ne | Lt | Le | Gt | Ge), _, _) -> let t, f = cond r st e in (join t f, top)
  | XBin (op, a, b) -> (
      let st, va = expr r st a in
      let st, vb = expr r st b in
      match st, repr e.ty with
      | Env en, TInt k when tracked_kind k -> (
          let st, v = arith r st en e op k va vb in
          (* the middle of two places, (p + q) / 2 with p below q and neither negative: p or more, and below q *)
          match op, a.e, st with
          | Div, XBin (Add, p, q), Env en when vb.lo = 2L && vb.hi = 2L -> (
              match place_of p, place_of q with
              | Some pp, Some pq when int_kind p.ty <> None && int_kind q.ty <> None ->
                  let sp = sym_of_place r pp k_val p.ty and sq = sym_of_place r pq k_val q.ty in
                  if le 0L (lower en sp) && le 0L (lower en sq) then begin
                    let mid lo_s hi_s v =
                      match dif_bound en lo_s hi_s with
                      | Some d when le d 0L -> { v with ub = keep4 ((hi_s, if le d (-1L) then -1L else 0L) :: v.ub); lb = keep4 ((lo_s, 0L) :: v.lb) }
                      | _ -> v in
                    (st, mid sq sp (mid sp sq v))
                  end
                  else (st, v)
              | _ -> (st, v))
          | _ -> (st, v))
      | _ -> (st, top))
  | XNeg a -> (
      let st, va = expr r st a in
      match int_kind e.ty with
      | Some k ->
          let kl, _ = krange k in
          (* only the least number of a signed type has no negative; nothing but 0 has one in an unsigned type *)
          let ok = if kl = 0L then va.lo = 0L && va.hi = 0L else lt kl va.lo in
          record Overflow e ok (fun () -> "the number negated may be the least of its type");
          (st, clamp k (range (sub_s 0L va.hi) (sub_s 0L va.lo)))
      | None -> (st, top))
  | XTry a ->
      let after, _ = expr r st a in
      (join after (havoc st (writes [ a ])), top)
  | XConv a -> (
      let st, va = expr r st a in
      match int_kind e.ty with
      | Some tk -> (
          let tl, th = krange tk in
          match repr a.ty with
          | TInt fk when tracked_kind fk ->
              let va = clamp fk va in
              let ok = le tl va.lo && le va.hi th in
              if fk <> tk then record Conversion e ok (fun () -> Printf.sprintf "the value may not fit %s: %s" (show_ty e.ty) (show_range va));
              (* a conversion that did not trap was given a value of the type *)
              let st = match st, va.eq with
                | Env en, Some (s, k) when not ok -> Env (meet_num en s (sub_s tl k, sub_s th k))
                | _ -> st in
              (st, clamp tk va)
          | TBool -> (st, range 0L 1L)
          | TChar -> (st, clamp tk (range 0L 0x10FFFFL))
          | _ -> (st, of_kind tk))
      | None -> (st, top))
  | XPack a | XFail a ->
      let st, _ = expr r st a in
      ((match e.e with XFail _ -> Bot | _ -> st), top)
  | XComp (body, comps) ->
      let st = comp r st body comps in
      (st, range 0L max_len)
  | XCall (cl, args, _) -> call r st e cl args

(* a variable, a field or an element read: the element's own check first *)
and read (r : run) (st : state) (e : texpr) : state * aval =
  let st =
    match e.e with
    | XField (b, _, _) | XTupleGet (b, _) -> fst (expr r st b)
    | XIndex (a, i) -> index r st e a i
    | _ -> st in
  match st with
  | Bot -> (Bot, top)
  | Env env -> (
      match place_of e with
      | Some p -> (
          match int_kind e.ty with
          | Some _ -> (st, av_of_sym env (sym_of_place r p k_val e.ty))
          | None ->
              if is_array e.ty then (st, av_of_sym env (sym_of_place r p k_len e.ty))
              else if is_fixed e.ty then (st, let l, h = fixed_len e.ty in range l h)
              else (st, top))
      | None -> (
          match int_kind e.ty with
          | Some k -> (st, of_kind k)
          | None -> (st, if is_array e.ty then range 0L max_len else if is_fixed e.ty then (let l, h = fixed_len e.ty in range l h) else top)))

(* a[i]: the array, then the index, then the check *)
and index (r : run) (st : state) (e : texpr) (a : texpr) (i : texpr) : state =
  let st, la = expr r st a in
  let st, vi = expr r st i in
  match st with
  | Bot -> Bot
  | Env env ->
      if is_pool a.ty then pool_check r env PoolRef e a i
      else if is_array a.ty then bounds r env Index e la vi
      else if is_fixed a.ty then bounds r env Index e (let l, h = fixed_len a.ty in range l h) vi
      else st

(* The bounds check of an index [vi] into an array whose length is [la]: recorded for [node], and
   what it shows true from here on. *)
and bounds (r : run) (env : env) (k : kind) (node : texpr) (la : aval) (vi : aval) : state =
  let low = le 0L vi.lo || List.exists (fun (s, c) -> le 0L (add_s (lower env s) c)) (lbs vi) in
  let len_lo = match la.eq with Some (l, d) -> add_s (lower env l) d | None -> la.lo in
  let high =
    lt vi.hi len_lo
    || (match la.eq with
        | Some (l, d) ->
            (* i <= s + c, and s - l <= b: i - len <= c + b - d *)
            List.exists (fun (s, c) ->
                match dif_bound env s l with
                | Some b -> (match add_ov c b with Ok t -> (match sub_ov t d with Ok x -> le x (-1L) | _ -> false) | _ -> false)
                | None -> false) (ubs vi)
        | None -> false) in
  record k node (low && high) (fun () ->
      if not low && not high then "the index is not known to be inside the array: " ^ show_range vi
      else if not low then "the index is not known to be 0 or more"
      else "the index is not known to be below the length");
  (* past the check, the index is inside *)
  let st = assume_le (Env env) (const 0L) vi 0L in
  let st = assume_le st vi la (-1L) in
  st

and pool_check (r : run) (env : env) (k : kind) (node : texpr) (a : texpr) (i : texpr) : state =
  match place_of a, place_of i with
  | Some p, Some rf ->
      let ok = List.mem (p, rf) env.valid in
      record k node ok (fun () -> "nothing shows that the pool still holds the element of this ref");
      Env (if ok then env else { env with valid = (p, rf) :: env.valid })
  | _ ->
      record k node false (fun () -> "the pool or the ref is not a variable or a field the compiler can follow");
      Env env

and arith (r : run) (st : state) (en : env) (e : texpr) op (k : ikind) (va : aval) (vb : aval) : state * aval =
  let va = clamp k va and vb = clamp k vb in
  let kl, kh = krange k in
  let fits v = le kl v && le v kh in
  let all_fit cs = List.for_all (function Ok v -> fits v | _ -> false) cs in
  match op with
  | Add ->
      record Overflow e (all_fit [ add_ov va.lo vb.lo; add_ov va.hi vb.hi ]) (fun () -> "the sum may not fit: the left side " ^ show_range va ^ ", the right side " ^ show_range vb);
      (st, clamp k (av_add va vb))
  | Sub ->
      let v = av_sub en va vb in
      (* the differences known between the two sides can show what their ranges do not *)
      let ok = all_fit [ sub_ov va.lo vb.hi; sub_ov va.hi vb.lo ]
               || (lt ninf v.lo && le kl v.lo && lt v.hi pinf && le v.hi kh) in
      record Overflow e ok (fun () -> "the difference may not fit: the left side " ^ show_range va ^ ", the right side " ^ show_range vb);
      (st, clamp k v)
  | Mul ->
      record Overflow e (all_fit [ mul_ov va.lo vb.lo; mul_ov va.lo vb.hi; mul_ov va.hi vb.lo; mul_ov va.hi vb.hi ])
        (fun () -> "the product may not fit: the left side " ^ show_range va ^ ", the right side " ^ show_range vb);
      (st, clamp k (av_mul va vb))
  | Div | Mod ->
      let nonzero = le 1L vb.lo || le vb.hi (-1L) in
      (* the least number of a signed type divided by -1 does not fit *)
      let no_wrap = kl = 0L || le 0L vb.lo || le vb.hi (-2L) || lt kl va.lo in
      record Division e (nonzero && no_wrap) (fun () ->
          if not nonzero then "the divisor may be zero: " ^ show_range vb else "the result may not fit: the least number divided by -1");
      (st, clamp k (if op = Div then av_div va vb else av_mod va vb))
  | AddW | SubW | MulW ->
      let v = match op with AddW -> av_add va vb | SubW -> av_sub en va vb | _ -> av_mul va vb in
      let exact = match op with
        | AddW -> all_fit [ add_ov va.lo vb.lo; add_ov va.hi vb.hi ]
        | SubW -> all_fit [ sub_ov va.lo vb.hi; sub_ov va.hi vb.lo ]
        | _ -> all_fit [ mul_ov va.lo vb.lo; mul_ov va.lo vb.hi; mul_ov va.hi vb.lo; mul_ov va.hi vb.hi ] in
      (st, if exact then clamp k v else of_kind k)
  | _ -> (st, of_kind k)

(* the states in which a condition is true and false *)
and cond (r : run) (st : state) (e : texpr) : state * state =
  match st with
  | Bot -> (Bot, Bot)
  | Env env ->
  match e.e with
  | XLit (LBool true) -> (st, Bot)
  | XLit (LBool false) -> (Bot, st)
  | XBin (And, a, b) ->
      let t1, f1 = cond r st a in
      let t2, f2 = cond r t1 b in
      (t2, join f1 f2)
  | XBin (Or, a, b) ->
      let t1, f1 = cond r st a in
      let t2, f2 = cond r f1 b in
      (join t1 t2, f2)
  | XNot a -> let t, f = cond r st a in (f, t)
  | XBin (((Eq | Ne | Lt | Le | Gt | Ge) as op), a, b) -> (
      r.visits <- r.visits + 1;
      let st, va = expr r st a in
      let st, vb = expr r st b in
      match int_kind a.ty, (if is_array a.ty then None else int_kind b.ty) with
      | Some _, Some _ ->
          let lt_ x y = assume_le st x y (-1L) and le_ x y = assume_le st x y 0L in
          (match op with
           | Lt -> (lt_ va vb, le_ vb va)
           | Le -> (le_ va vb, lt_ vb va)
           | Gt -> (lt_ vb va, le_ va vb)
           | Ge -> (le_ vb va, lt_ va vb)
           | Eq -> ((match le_ va vb with Bot -> Bot | s -> assume_le s vb va 0L), assume_ne st va vb)
           | _ -> (assume_ne st va vb, (match le_ va vb with Bot -> Bot | s -> assume_le s vb va 0L)))
      | _ -> (st, st))
  | XCall (CBuiltin ("contains@Pool", _), [ p; rf ], _) -> (
      let st, _ = expr r st e in
      match st, place_of p.a, place_of rf.a with
      | Env en, Some pp, Some rp -> (Env (if List.mem (pp, rp) en.valid then en else { en with valid = (pp, rp) :: en.valid }), st)
      | _ -> (st, st))
  | _ ->
      let st, _ = expr r st e in
      (st, st)

and bind_fresh (st : state) (vs : var list) : state =
  match st with
  | Bot -> Bot
  | Env e -> Env (List.fold_left (fun e (v : var) -> kill_var e v.vid) e vs)

(* a name is given the value of e, worked out as [v] in the state before *)
and bind_var (r : run) (st : state) (x : var) (e : texpr) (v : aval) : state =
  match bind_fresh st [ x ] with
  | Bot -> Bot
  | Env env when not (trackable x) -> Env env
  | Env env ->
      let self = (x.vid, []) in
      let not_self (s, _) = match s with (root, path, _) -> root <> x.vid && not (mentions x.vid path) in
      let v = { v with eq = (match v.eq with Some s when not_self s -> v.eq | _ -> None); ub = List.filter not_self v.ub; lb = List.filter not_self v.lb } in
      if int_kind x.vty <> None then Env (assign_sym env (sym_of_place r self k_val x.vty) v)
      else if is_array x.vty then Env (assign_sym env (sym_of_place r self k_len x.vty) { v with lo = imax v.lo 0L; hi = imin v.hi max_len })
      else if is_ref x.vty then begin
        (* a ref put into a pool is good for it; a copy of a ref is as good as the ref *)
        match e.e with
        | XCall (CBuiltin ("add@Pool", _), [ p; _ ], _) -> (
            match place_of p.a with Some pp -> Env { env with valid = (pp, self) :: env.valid } | None -> Env env)
        | _ -> (
            match place_of e with
            | Some src -> Env { env with valid = List.filter_map (fun (pp, rp) -> if rp = src then Some (pp, self) else None) env.valid @ env.valid }
            | None -> Env env)
      end
      else Env env

and bind_pat (r : run) (st : state) (p : tpat) (e : texpr) (v : aval) : state =
  match p with
  | TPVar x -> bind_var r st x e v
  | _ -> bind_fresh st (pat_vars p)

and match_ (r : run) (st : state) (e : texpr) (s : texpr) (arms : tarm list) : state * aval =
  let st, _ = expr r st s in
  (* in the arm that takes Some of pool.get(r), the pool holds the element of r *)
  let got = match s.e with
    | XCall (CBuiltin ("get@Pool", _), [ p; rf ], _) -> (match place_of p.a, place_of rf.a with Some pp, Some rp -> Some (pp, rp) | _ -> None)
    | _ -> None in
  let out = ref Bot and value = ref None in
  let cur = ref st in
  List.iter (fun (a : tarm) ->
      let st = bind_fresh !cur (pat_vars a.pat) in
      let st = match got, a.pat, st with
        | Some pair, TPVariant ("Option", _, 1, _), Env en -> Env (if List.mem pair en.valid then en else { en with valid = pair :: en.valid })
        | _ -> st in
      let st = match a.guard with
        | Some g -> let t, f = cond r st g in cur := join !cur f; t
        | None -> st in
      let sa, va = expr r st a.body in
      (match sa with Bot -> () | _ -> value := Some (match !value with Some v -> av_join v va | None -> va));
      out := join !out sa) arms;
  (!out, match !value with Some v -> v | None -> top)

and lambda (r : run) (env : env) (lam : lambda) =
  (* The body runs later, any number of times: it starts from what is known of the names it can
     see that never change. Nothing it learns comes back. *)
  let fixed = ref [] in
  let note (v : var) = if immutable v && not (List.mem v.vid !fixed) then fixed := v.vid :: !fixed in
  List.iter note lam.lcaps;
  let keep (root, path, _) = List.mem root !fixed && List.for_all (function I w -> List.mem w !fixed | _ -> true) path in
  let inner = { num = SM.filter (fun s _ -> keep s) env.num;
                dif = DM.filter (fun (a, b) _ -> keep a && keep b) env.dif;
                valid = List.filter (fun ((pr, pp), (rr, rp)) -> keep (pr, pp, 0) && keep (rr, rp, 0)) env.valid } in
  let saved = r.loops in
  r.loops <- [];
  ignore (expr r (Env inner) lam.lbody);
  r.loops <- saved

(* The elements of a comprehension are made by its loops, innermost last. *)
and comp (r : run) (st : state) (body : texpr) (comps : tcomp list) : state =
  match comps with
  | [] -> fst (expr r st body)
  | c :: rest ->
      let inner st =
        let st = match c.ccond with Some g -> fst (cond r st g) | None -> st in
        comp r st body rest in
      let src = match c.csrc with IRange (a, _) -> a | IArray (a, _) -> a in
      let node = match List.assq_opt src r.comp_nodes with
        | Some n -> n
        | None -> let n = { st = SBreak; sl = src.l } in r.comp_nodes <- (src, n) :: r.comp_nodes; n in
      for_loop r st node c.cvar c.csrc ~mut_alias:false (c.ccond :: List.map (fun (x : tcomp) -> x.ccond) rest |> List.filter_map Fun.id |> fun gs -> body :: gs) inner

and ghost (r : run) (node : tstmt) : int =
  match List.find_opt (fun (n, _) -> n == node) r.ghosts with
  | Some (_, g) -> g
  | None ->
      ghost_counter := !ghost_counter - 2;
      r.ghosts <- (node, !ghost_counter) :: r.ghosts;
      !ghost_counter

(* A loop: [step] takes the facts at its head to those a turn starts with and those it ends with
   when no turn follows; [body] runs a turn. The head starts as what is known on arrival, and is
   loosened until a turn started from it comes back to nothing it does not already say. Only the
   records of that last turn are kept. *)
and loop (r : run) (entry : state) (node : tstmt) (parts : texpr list) (step : state -> state * state) (body : state -> state) : state =
  match entry with
  | Bot -> Bot
  | Env entry_env ->
      let wkey = (node.sl.file, node.sl.line, node.sl.col) in
      let warm = match Hashtbl.find_opt r.warm wkey with Some l -> List.assq_opt node l | None -> None in
      let set_warm h =
        let l = try Hashtbl.find r.warm wkey with Not_found -> [] in
        Hashtbl.replace r.warm wkey ((node, h) :: List.filter (fun (n, _) -> n != node) l) in
      let turn (head : env) =
        let ctx = { breaks = Bot; conts = Bot } in
        r.loops <- ctx :: r.loops;
        buffers := ref [] :: !buffers;
        let enter, leave = step (Env head) in
        let out = body enter in
        let found = match !buffers with b :: rest -> buffers := rest; !b | [] -> [] in
        r.loops <- List.tl r.loops;
        (join out ctx.conts, join leave ctx.breaks, found) in
      let cheap () =
        (* nothing the loop writes is known at its head: one turn from there settles it *)
        match havoc entry (writes parts) with
        | Env head -> let _, exit, found = turn head in commit found; exit
        | Bot -> Bot in
      if r.visits > r.budget then cheap ()
      else begin
        let start = match warm with
          | Some w -> (match join (Env w) entry with Env h -> h | Bot -> entry_env)
          | None -> entry_env in
        let rec fix (head : env) (n : int) =
          let back, exit, found = turn head in
          let next = match join entry back with Env x -> x | Bot -> entry_env in
          let head' = weaken ~hard:(n >= 2) head next in
          if head' == head then (set_warm head; commit found; exit)
          else if n > 12 || r.visits > r.budget then cheap ()
          else fix head' (n + 1)
        in
        fix start 0
      end

and for_loop (r : run) (st : state) (node : tstmt) (p : tpat) (src : titer) ~mut_alias (parts : texpr list) (body : state -> state) : state =
  match src with
  | IRange (a, b) -> (
      let st, va = expr r st a in
      let st, vb = expr r st b in
      match st with
      | Bot -> Bot
      | Env env ->
          let k = match repr a.ty with TInt k -> k | _ -> IInt in
          (* the end of the range as it is now: the loop does not look at it again *)
          let g = (ghost r node, [], k_val) in
          let env = kill_sym env g in
          let env = if tracked_kind k then assign_sym env g vb else env in
          (* and its start *)
          let low = (ghost r node + 1, [], k_val) in
          let env = kill_sym env low in
          let env = if tracked_kind k then assign_sym env low va else env in
          let step head =
            match bind_fresh head (pat_vars p) with
            | Bot -> (Bot, Bot)
            | Env h ->
                let enter = match p with
                  | TPVar x when tracked_kind k && trackable x ->
                      let s = sym_of_place r (x.vid, []) k_val x.vty in
                      let kl, kh = krange k in
                      let h = set_num h s (imax va.lo kl, imin (sub_s vb.hi 1L) kh) in
                      let h = add_dif h s g (-1L) in
                      (* a turn is run: the end was above the start *)
                      let h = meet_num h g (add_s va.lo 1L, pinf) in
                      add_dif h low s 0L
                  | _ -> h in
                (Env enter, head) in
          let exit = loop r (Env env) node parts step body in
          (match exit with
           | Bot -> Bot
           | Env e -> Env (List.fold_left (fun e (v : var) -> kill_var e v.vid) (kill_sym (kill_sym e g) low) (pat_vars p))))
  | IArray (a, mode) -> (
      let st, _ = expr r st a in
      (* for (r, x) in pool: each ref is good for the pool, as long as the loop takes nothing out of it *)
      let pool_pair = match a.e, p with
        | XCall (CBuiltin ("entries@Pool", _), [ src ], _), TPTuple [ TPVar rv; _ ] -> (
            match place_of src.a with
            | Some pp when trackable rv ->
                let ws, _ = writes ~adds_ok:true parts in
                if List.exists (fun (root, path) -> root = fst pp && prefix path (snd pp)) ws then None else Some (pp, (rv.vid, []))
            | _ -> None)
        | _ -> None in
      (match mode, p, write_prefix a with
       | MMut, TPVar x, Some (root, path) when mut_alias -> Hashtbl.replace aliases x.vid (root, path @ [ W ])
       | _ -> ());
      let step head =
        match bind_fresh head (pat_vars p) with
        | Bot -> (Bot, Bot)
        | Env h -> (Env (match pool_pair with Some pair -> { h with valid = pair :: List.filter (fun x -> x <> pair) h.valid } | None -> h), head) in
      let exit = loop r st node parts step body in
      bind_fresh exit (pat_vars p))

and call (r : run) (st : state) (e : texpr) (cl : callee) (args : targ list) : state * aval =
  let st = match cl with CClosure f -> fst (expr r st f) | _ -> st in
  let name = callee_name r cl in
  (* the arguments in order; a mut argument is a place, whose indexes are read now and checked
     when its address is taken *)
  let avs = ref [] in
  let st = List.fold_left (fun st (a : targ) ->
      if a.amode = MMut then (avs := top :: !avs; mut_place r st a.a)
      else let st, v = expr r st a.a in (avs := v :: !avs; st)) st args in
  let avs = List.rev !avs in
  match st with
  | Bot -> (Bot, top)
  | Env env ->
      let arg i = List.nth args i and av i = List.nth avs i in
      let place i = place_of (arg i).a in
      (* what the call does to the places it is given as mut *)
      let grow_len env i dl dh ~deeper =
        match write_prefix (arg i).a with
        | None -> env
        | Some ((root, path) as wp) ->
            if List.mem W path || place i = None then kill_prefix env wp
            else begin
              let s = (root, path, k_len) in
              (* elements that moved or went are forgotten; the length itself is followed *)
              let env = if deeper then env else kill_prefix ~keep:s env wp in
              let e = shift env s dl dh in
              (* an alias of the array is an element of another: that one changed too *)
              match Hashtbl.find_opt aliases root with Some (r0, base) -> kill_prefix e (r0, base @ path) | None -> e
            end in
      let env, result =
        match name with
        | "len@Array" -> (env, (match place 0 with
            | Some p -> av_of_sym env (sym_of_place r p k_len (arg 0).a.ty)
            | None -> let v = av 0 in { v with lo = imax v.lo 0L; hi = imin v.hi max_len }))
        | "push@Array" -> (grow_len env 0 1L 1L ~deeper:true, top)
        | "insert@Array" -> (grow_len env 0 1L 1L ~deeper:false, top)
        | "extend@Array" -> (grow_len env 0 0L pinf ~deeper:true, top)
        | "pop@Array" -> (grow_len env 0 (-1L) 0L ~deeper:false, top)
        | "remove@Array" -> (grow_len env 0 (-1L) (-1L) ~deeper:false, top)
        | "filled@Int" -> (env, let v = av 0 in { v with lo = imax v.lo 0L; hi = imin v.hi max_len })
        | "repeat@Array" -> (env, let v = av 1 in { v with lo = imax v.lo 0L; hi = imin v.hi max_len })
        | "len@Str" | "len@Map" | "len@Set" -> (env, range 0L max_len)
        | "len@Pool" -> (env, range 0L max_slots)
        | "len@FixedArray" -> (env, let l, h = fixed_len (arg 0).a.ty in range l h)
        | "slots@Pool" -> (env, (match place 0 with
            | Some p -> av_of_sym env (sym_of_place r p k_slots (arg 0).a.ty)
            | None -> range 0L max_slots))
        | "slot@Ref" ->
            (* the slot of a ref a pool holds is one the pool gave out *)
            let ub = match place 0 with
              | Some rp -> List.filter_map (fun (pp, rp') -> if rp' = rp then Some ((fst pp, snd pp, k_slots), -1L) else None) env.valid
              | None -> [] in
            (env, { (range 0L (Int64.pred max_slots)) with ub = keep4 ub })
        | "generation@Ref" -> (env, range 1L 0xFFFFFFFFL)
        | "add@Pool" -> (
            (* a slot more at most, and nothing taken out: every ref stays good *)
            match write_prefix (arg 0).a, place 0 with
            | Some (root, path), Some _ when not (List.mem W path) -> (shift env (root, path, k_slots) 0L 1L, top)
            | Some wp, _ -> (kill_prefix env wp, top)
            | None, _ -> (env, top))
        | "abs@Int" ->
            let v = av 0 in
            if le 0L v.lo then (env, v)
            else begin
              let res = range 0L (imax (sub_s 0L v.lo) v.hi) in
              (* abs(x % n) with n above 0 is below n *)
              match (arg 0).a.e with
              | XBin (Mod, _, d) -> (
                  match place_of d, int_kind d.ty with
                  | Some pd, Some _ ->
                      let sd = sym_of_place r pd k_val d.ty in
                      if le 1L (lower env sd) then (env, { res with ub = [ (sd, -1L) ] }) else (env, res)
                  | _ -> (env, res))
              | _ -> (env, res)
            end
        | "core:min" when int_kind e.ty <> None ->
            let a = av 0 and b = av 1 in
            (env, { lo = imin a.lo b.lo; hi = imin a.hi b.hi; eq = None; ub = keep4 (ubs a @ ubs b); lb = []; ubd = [] })
        | "core:max" when int_kind e.ty <> None ->
            let a = av 0 and b = av 1 in
            (env, { lo = imax a.lo b.lo; hi = imax a.hi b.hi; eq = None; ub = []; lb = keep4 (lbs a @ lbs b); ubd = [] })
        | _ ->
            (* any other call: what it was given as mut may be anything now *)
            let env = List.fold_left (fun env (a : targ) ->
                if a.amode = MMut then (match write_prefix a.a with Some wp -> kill_prefix env wp | None -> env) else env) env args in
            (env, match int_kind e.ty with Some k -> of_kind k | None -> if is_array e.ty then range 0L max_len else top)
      in
      let result = match int_kind e.ty with Some k -> clamp k result | None -> result in
      (Env env, result)

(* a place given as mut: its indexes are read; each element's check is the one its address needs *)
and mut_place (r : run) (st : state) (e : texpr) : state =
  match e.e with
  | XVar _ -> st
  | XField (b, _, _) | XTupleGet (b, _) -> mut_place r st b
  | XIndex (a, i) -> (
      let st = mut_place r st a in
      let st, vi = expr r st i in
      match st with
      | Bot -> Bot
      | Env env ->
          if is_pool a.ty then pool_check r env PoolPlace i a i
          else if is_array a.ty then begin
            let la = match place_of a with
              | Some p -> av_of_sym env (sym_of_place r p k_len a.ty)
              | None -> range 0L max_len in
            bounds r env Place i la vi
          end
          else if is_fixed a.ty then bounds r env Place i (let l, h = fixed_len a.ty in range l h) vi
          else st)
  | _ -> fst (expr r st e)

and stmt (r : run) (st : state) (s : tstmt) : state =
  match st with
  | Bot -> Bot
  | Env env ->
  r.visits <- r.visits + 1;
  match s.st with
  | SLet (p, e) ->
      let st, v = expr r st e in
      bind_pat r st p e v
  | SVar (x, e) ->
      let st, v = expr r st e in
      bind_var r st x e v
  | SAssign (p, e) -> assign r st p e
  | SExpr e -> fst (expr r st e)
  | SReturn e -> ignore (expr r st e); Bot
  | SBreak -> (match r.loops with c :: _ -> c.breaks <- join c.breaks st | [] -> ()); Bot
  | SContinue -> (match r.loops with c :: _ -> c.conts <- join c.conts st | [] -> ()); Bot
  | SWhile (c, body) ->
      loop r st s [ c; body ] (fun head -> cond r head c) (fun enter -> fst (expr r enter body))
  | SFor (p, src, body) ->
      for_loop r st s p src ~mut_alias:true [ body ] (fun enter -> fst (expr r enter body))
  | SAssert (e, _) -> let t, f = cond r st e in join t f
  | SAssertFails (_, e) ->
      let after, _ = expr r st e in
      join after (havoc st (writes [ e ]))
  | SCheck e -> fst (cond r st e)
  | SLocalFn (v, lam) -> lambda r env lam; bind_fresh st [ v ]
  | SYield e -> (
      (* while the function waits, its caller may do anything to what it was lent as mut *)
      match fst (expr r st e) with
      | Bot -> Bot
      | Env en -> Env (List.fold_left (fun en v -> kill_prefix en (v, [])) en r.mut_params))
  | SLend e -> ignore (mut_place r st e); Bot

and assign (r : run) (st : state) (p : place) (e : texpr) : state =
  (* the value first, then the place: its lend call, its indexes *)
  let st, v = expr r st e in
  let st = match p.via with Some call -> fst (expr r st call) | None -> st in
  (* each index on the way, checked against the array it goes into *)
  let st, _ = List.fold_left (fun (st, (cur : (int * comp list) option * ty)) pr ->
      let here, t = cur in
      match pr with
      | PField (_, f) ->
          let ft = match repr t with
            | TNamed (n, args) -> (
                match Hashtbl.find_opt r.prog.decls n with
                | Some { dbody = DStruct fs; dparams; _ } -> (
                    match List.find_opt (fun (fi : field_info) -> fi.fname_ = f) fs with
                    | Some fi -> (try subst (List.combine dparams args) fi.fty with _ -> TUnit)
                    | None -> TUnit)
                | _ -> TUnit)
            | _ -> TUnit in
          (st, (Option.map (fun (root, path) -> (root, path @ [ F f ])) here, ft))
      | PTupleIx i ->
          let ft = match repr t with TTuple ts when i < List.length ts -> List.nth ts i | _ -> TUnit in
          (st, (Option.map (fun (root, path) -> (root, path @ [ F (string_of_int i) ])) here, ft))
      | PIndex ix -> (
          let st, vi = expr r st ix in
          let et = match repr t with TArray et -> et | TNamed ("Pool", [ et ]) -> et | TNamed ("FixedArray", et :: _) -> et | _ -> TUnit in
          let next = match here, ix.e with
            | Some (root, path), XVar i when immutable i -> Some (root, path @ [ I i.vid ])
            | _ -> None in
          match st with
          | Bot -> (Bot, (next, et))
          | Env env ->
              if is_pool t then begin
                let st = match here, place_of ix with
                  | Some pp, Some rp ->
                      let ok = List.mem (pp, rp) env.valid in
                      record PoolPlace ix ok (fun () -> "nothing shows that the pool still holds the element of this ref");
                      Env (if ok then env else { env with valid = (pp, rp) :: env.valid })
                  | _ -> record PoolPlace ix false (fun () -> "the pool or the ref is not a variable or a field the compiler can follow"); st in
                (st, (next, et))
              end
              else if is_array t then begin
                let la = match here with
                  | Some pl -> av_of_sym env (sym_of_place r pl k_len t)
                  | None -> range 0L max_len in
                (bounds r env Place ix la vi, (next, et))
              end
              else if is_fixed t then (bounds r env Place ix (let l, h = fixed_len t in range l h) vi, (next, et))
              else (st, (next, et))))
      (st, ((match p.via with Some _ -> None | None -> if trackable p.root then Some (p.root.vid, []) else None),
            (match p.via with Some call -> call.ty | None -> p.root.vty))) p.path in
  match st with
  | Bot -> Bot
  | Env env -> (
      match place_prefix p with
      | None -> Env env
      | Some ((root, path) as wp) ->
          let simple = p.via = None && not (List.mem W path) && trackable p.root in
          let target = (root, path, k_val) in
          if simple && int_kind p.pty <> None then begin
            ignore (sym_of_place r (root, path) k_val p.pty);
            (* its own value may be in what it is given: x = x + 1 moves x *)
            let env' = assign_sym env target v in
            Env (match Hashtbl.find_opt aliases root with Some (r0, base) -> kill_prefix env' (r0, base @ path) | None -> env')
          end
          else if simple && is_array p.pty then begin
            let len = (root, path, k_len) in
            let own (s, _) = (match s with (rt, q, _) -> rt = root && prefix path q) in
            let v = { v with eq = (match v.eq with Some s when not (own s) -> v.eq | _ -> None);
                             ub = List.filter (fun s -> not (own s)) v.ub; lb = List.filter (fun s -> not (own s)) v.lb } in
            let env = kill_prefix env wp in
            Env (assign_sym env len { v with lo = imax v.lo 0L; hi = imin v.hi max_len })
          end
          else begin
            let env' = kill_prefix env wp in
            (* a ref variable given a ref: as good as what it was given *)
            if simple && is_ref p.pty then
              (match e.e, place_of e with
               | XCall (CBuiltin ("add@Pool", _), [ pl; _ ], _), _ -> (
                   match place_of pl.a with Some pp -> Env { env' with valid = (pp, (root, path)) :: env'.valid } | None -> Env env')
               | _, Some src when src <> (root, path) ->
                   Env { env' with valid = List.filter_map (fun (pp, rp) -> if rp = src then Some (pp, (root, path)) else None) env'.valid @ env'.valid }
               | _ -> Env env')
            else Env env'
          end)

(* ---------- one function ---------- *)

let done_fns : (string, unit) Hashtbl.t = Hashtbl.create 64

let rec size (e : texpr) : int =
  let n = ref 0 in
  let rec ex (e : texpr) =
    incr n;
    match e.e with
    | XLit _ | XVar _ | XFnRef _ | XNone -> ()
    | XLambda lam -> ex lam.lbody
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter ex es
    | XCall (cl, args, _) -> (match cl with CClosure f -> ex f | _ -> ()); List.iter (fun (a : targ) -> ex a.a) args
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> ex b
    | XIndex (a, b) | XBin (_, a, b) -> ex a; ex b
    | XSlice (a, b, c) | XIf (a, b, c) -> ex a; ex b; ex c
    | XBlock (ss, v) -> List.iter st ss; ex v
    | XMatch (s, arms) -> ex s; List.iter (fun (a : tarm) -> Option.iter ex a.guard; ex a.body) arms
    | XComp (b, comps) -> List.iter (fun (c : tcomp) -> (match c.csrc with IRange (a, b) -> ex a; ex b | IArray (a, _) -> ex a); Option.iter ex c.ccond) comps; ex b
  and st (s : tstmt) =
    incr n;
    match s.st with
    | SLet (_, e) | SVar (_, e) | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> ex e
    | SAssign (p, e) -> ex e; Option.iter ex p.via; List.iter (function PIndex i -> ex i | _ -> ()) p.path
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> ex c; ex b
    | SFor (_, src, b) -> (match src with IRange (a, b) -> ex a; ex b | IArray (a, _) -> ex a); ex b
    | SLocalFn (_, lam) -> ex lam.lbody
  in
  ex e; !n

(* the work spent on the functions analysed so far, for --explain-checks and the tests *)
let total_visits = ref 0

let analyze_body (prog : tprog) (params : var list) (body : texpr) =
  let n = size body in
  let r = { prog; loops = []; mut_params = List.filter_map (fun (v : var) -> if v.vkind = VParam MMut then Some v.vid else None) params;
            visits = 0; budget = 64 * n + 4096; warm = Hashtbl.create 8; ghosts = []; comp_nodes = [] } in
  let saved = !buffers in
  cur_mut_params := r.mut_params;
  let top_buf = ref [] in
  buffers := [ top_buf ];
  (try ignore (expr r (Env empty) body)
   with Stack_overflow | Not_found | Failure _ | Invalid_argument _ ->
     (* a fault of the pass itself proves nothing: what it had found for this function is dropped *)
     top_buf := []);
  buffers := saved;
  commit !top_buf;
  total_visits := !total_visits + r.visits

(* Analyse a function the first time its code is about to be written. *)
let ensure (prog : tprog) (tf : tfn) =
  if !enabled && not (Hashtbl.mem done_fns tf.fsig.sname) then begin
    Hashtbl.replace done_fns tf.fsig.sname ();
    analyze_body prog tf.fparams tf.fbody
  end

let ensure_test (prog : tprog) (name : string) (params : var list) (body : texpr) =
  if !enabled && not (Hashtbl.mem done_fns ("test:" ^ name)) then begin
    Hashtbl.replace done_fns ("test:" ^ name) ();
    analyze_body prog params body
  end

let reset () =
  Hashtbl.reset table; Hashtbl.reset done_fns; Hashtbl.reset sym_range; Hashtbl.reset aliases;
  total_visits := 0; buffers := []; kept := []
