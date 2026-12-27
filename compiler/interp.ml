(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The reference interpreter (section 21.1): a direct implementation of section 4.
   Values are immutable trees, so every assignment and argument is a deep copy;
   nothing is shared, reused or freed. It defines what a program means. *)

open Types
open Values

type value =
  | VInt of int64
  | VFloat of float
  | VBool of bool
  | VChar of int
  | VUnit
  | VStr of string
  | VArr of value array          (* never mutated in place *)
  | VTuple of value array
  | VStruct of value array
  | VVariant of int * value array
  | VClosure of lambda * (int * value ref) list * (string * ty) list
  | VFn of string * ty list
  | VErr of ty * value           (* a member of an error union *)
  | VAny of ty * value           (* a trait value: the hidden type and the value (section 3.4) *)
  | VMap of (value * value) array   (* entries in insertion order; never mutated in place (section 3.6) *)
  | VSet of value array
  | VIter of gen_handle          (* what a `-> yield T` function gives (section 10.6) *)

(* A function that yields runs in a thread of its own, which is let run only while a value is
   being asked of it: asking hands the turn over and waits for it to come back, with the value
   or with word that the function has ended. So exactly one of the two runs at any time, and the
   function's locals are simply where its thread left them. *)
(* What a program holds of an iterator. The thread of the function holds the [gen] and not this,
   so when the program has let the iterator go this is collected, and its finaliser tells the
   thread to end: a function that stopped at a yield and will never be asked again does not wait
   for ever. *)
and gen_handle = { hg : gen }

and gen = {
  gm : Mutex.t;
  gc : Condition.t;
  mutable gturn : bool;          (* the function's turn to run *)
  mutable gitem : value option;  (* what it yielded last *)
  mutable gdone : bool;
  mutable gfail : exn option;    (* what ended it, to be raised where the value was asked for *)
  mutable gstarted : bool;
  mutable gbusy : value ref list; (* the cells its own statements have lent out, kept while it waits *)
  mutable gcancel : bool;        (* nothing holds the iterator any more: the function is to end where it waits *)
  gbody : unit -> unit;
}

exception Gen_cancelled

exception Failed of ty * value

(* the memory that the stand-ins for C functions work on: what was written at each address, the
   blocks malloc gave and their sizes, and the next address it gives *)
let c_mem : (int64, value) Hashtbl.t = Hashtbl.create 64
let c_blocks : (int64, int) Hashtbl.t = Hashtbl.create 16
let c_next = ref 0x10000L
let c_files : (int64, [ `In of in_channel | `Out of out_channel ]) Hashtbl.t = Hashtbl.create 8
exception Partial of value list * exn
(* raised by a lend statement: the lent place, as get and set functions (section 4.6) *)
exception Lent of ((unit -> value) * (value -> unit))
exception Assert_failed of string * Syntax.loc
exception Return of value
exception Break
exception Continue

type env = {
  prog : tprog;
  vars : (int, value ref) Hashtbl.t;
  sub : (string * ty) list;      (* type arguments of the current generic instance *)
}

let out = Buffer.create 65536

let bench_turn = ref false

(* what `assert_snapshot` does with the text of its value: the test runner puts in a comparison
   with the stored copy (section 20.2) *)
let snapshot : (string -> Syntax.loc -> unit) ref =
  ref (fun _ l -> raise (Assert_failed ("assert_snapshot is for test blocks", l)))

(* Shared cells currently lent out by a long access (section 13.3), by identity. Each
   statement restores the list when it ends, as the C backend clears busy flags when
   the statement's frame ends. *)
let busy : value ref list ref = ref []
(* A function that yields stops under one caller and resumes under another. [busy] holds what
   the running function's own statements have lent; [busy_from] holds what its callers have
   lent, as they stand at this resume. A statement saves and restores only the first, so
   nothing a stopped function saved speaks for a caller that has moved on. *)
let busy_from : value ref list ref = ref []
let is_busy r = List.memq r !busy || List.memq r !busy_from

(* The lend mut call a place starts at, in the assignment being run: x op= e reads the place and
   then writes it, and the call is made once, for both, the first time it is reached *)
let lent_once : (Syntax.loc * ((unit -> value) * (value -> unit)) option ref) list ref = ref []
let lend_once l (f : unit -> (unit -> value) * (value -> unit)) =
  match List.assoc_opt l !lent_once with
  | Some { contents = Some p } -> p
  | Some m -> let p = f () in m := Some p; p
  | None -> f ()

let cell_busy_trap l what = trap "shared cell busy" l ("a shared cell was " ^ what ^ " while it was lent out")

(* The C backend gives a condition, an operand of and/or, the value of a branch, an arm or a
   block, the body of a comprehension, a try and a function body each a frame of its own, and
   releases the cells a long access holds when that frame ends. So does the interpreter. *)
(* the yielding function now running, if any *)
let cur_gen : gen option ref = ref None

(* Iterators that were let go, found by the collector. A finaliser runs wherever the collector
   happens to, so it only notes the iterator here. Its thread is unwound by [reap], which the
   evaluator calls at points of its own choosing and which waits for the thread to end: one
   evaluator runs at a time, and what an unwinding frame restores (the busy list among it) is
   put back as the evaluator had it. *)
let let_go : gen list Atomic.t = Atomic.make []

let rec note_let_go g =
  let l = Atomic.get let_go in
  if not (Atomic.compare_and_set let_go l (g :: l)) then note_let_go g

let reap () =
  match Atomic.exchange let_go [] with
  | [] -> ()
  | gs ->
      let saved_busy = !busy and saved_from = !busy_from and saved_gen = !cur_gen in
      List.iter (fun g ->
          Mutex.lock g.gm;
          if g.gstarted && not g.gdone then begin
            g.gcancel <- true;
            Condition.broadcast g.gc;
            while not g.gdone do Condition.wait g.gc g.gm done
          end;
          Mutex.unlock g.gm;
          g.gfail <- None;
          busy := saved_busy;
          busy_from := saved_from;
          cur_gen := saved_gen) gs

let gen_next (g : gen) : value option =
  if g.gdone then None
  else begin
    reap ();
    let saved = !cur_gen and b = !busy and bf = !busy_from in
    busy_from := b @ bf;
    busy := g.gbusy;
    Mutex.lock g.gm;
    g.gturn <- true;
    g.gitem <- None;
    if not g.gstarted then begin
      g.gstarted <- true;
      ignore (Thread.create (fun () ->
          Mutex.lock g.gm;
          while not g.gturn do Condition.wait g.gc g.gm done;
          cur_gen := Some g;
          (try g.gbody () with e -> g.gfail <- Some e);
          g.gdone <- true;
          g.gturn <- false;
          Condition.broadcast g.gc;
          Mutex.unlock g.gm) ())
    end
    else Condition.broadcast g.gc;
    while g.gturn do Condition.wait g.gc g.gm done;
    Mutex.unlock g.gm;
    g.gbusy <- (if g.gdone then [] else !busy);
    busy := b;
    busy_from := bf;
    cur_gen := saved;
    (match g.gfail with Some e -> g.gfail <- None; raise e | None -> ());
    g.gitem
  end

let gen_yield (v : value) =
  match !cur_gen with
  | None -> failwith "interp: yield outside a yielding function"
  | Some g ->
      g.gitem <- Some v;
      g.gturn <- false;
      Condition.broadcast g.gc;
      while not (g.gturn || g.gcancel) do Condition.wait g.gc g.gm done;
      (* let go while it waited: it unwinds, releasing the iterators it holds in turn *)
      if g.gcancel then raise Gen_cancelled;
      cur_gen := Some g

let gens_made = ref 0

let new_gen body : gen_handle =
  let g = { gm = Mutex.create (); gc = Condition.create (); gturn = false; gitem = None; gdone = false; gfail = None; gstarted = false;
            gbusy = []; gcancel = false; gbody = body } in
  let h = { hg = g } in
  Gc.finalise (fun (h : gen_handle) -> note_let_go h.hg) h;
  (* the collector is run often enough that the threads of a program that makes many
     short-lived iterators do not pile up *)
  incr gens_made;
  if !gens_made land 255 = 0 then Gc.full_major ();
  reap ();
  h

let scoped f =
  let saved = !busy in
  Fun.protect ~finally:(fun () -> busy := saved) f
let flush_out () = print_string (Buffer.contents out); Buffer.clear out; flush stdout

let tsub env t = subst env.sub t

let get_var env (v : var) =
  match Hashtbl.find_opt env.vars v.vid with
  | Some r -> r
  | None -> failwith ("interp: unbound " ^ v.vname)

let bind env (v : var) x = Hashtbl.replace env.vars v.vid (ref x)

let as_int = function VInt i -> i | VChar c -> Int64.of_int c | VBool b -> if b then 1L else 0L | _ -> failwith "int"
let as_float = function VFloat f -> f | _ -> failwith "float"
let as_bool = function VBool b -> b | _ -> failwith "bool"
let as_str = function VStr s -> s | _ -> failwith "str"
let as_arr = function VArr a -> a | _ -> failwith "array"

let find_index (f : 'a -> bool) (xs : 'a array) : int option =
  let n = Array.length xs in
  let rec go i = if i >= n then None else if f xs.(i) then Some i else go (i + 1) in
  go 0

let without (xs : 'a array) (i : int) : 'a array =
  Array.append (Array.sub xs 0 i) (Array.sub xs (i + 1) (Array.length xs - i - 1))

let rec values_equal a b =
  match (a, b) with
  | VFloat x, VFloat y -> x = y
  | VArr xs, VArr ys | VTuple xs, VTuple ys | VStruct xs, VStruct ys ->
      Array.length xs = Array.length ys && Array.for_all2 values_equal xs ys
  | VVariant (i, xs), VVariant (j, ys) -> i = j && Array.for_all2 values_equal xs ys
  | VErr (t, x), VErr (u, y) -> ty_equal t u && values_equal x y
  (* a Map or a Set equals another with the same entries, in whatever order each was built *)
  | VMap xs, VMap ys ->
      Array.length xs = Array.length ys
      && Array.for_all (fun (k, v) -> Array.exists (fun (k', v') -> values_equal k k' && values_equal v v') ys) xs
  | VSet xs, VSet ys -> Array.length xs = Array.length ys && Array.for_all (fun k -> Array.exists (values_equal k) ys) xs
  | _ -> a = b

let compare_values (t : ty) a b =
  match (repr t, a, b) with
  | TInt k, VInt x, VInt y -> compare_int k x y
  | (TFloat | TF32), VFloat x, VFloat y ->
      (* as the C backend: (x > y) - (x < y), so NaN compares equal to everything *)
      (if x > y then 1 else 0) - (if x < y then 1 else 0)
  | TStr, VStr x, VStr y -> compare x y
  | _, VChar x, VChar y -> compare x y
  | _, VBool x, VBool y -> compare x y
  | _, VInt x, VInt y -> Int64.compare x y
  | _ -> failwith "compare"

let utf8_chars s =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else let c, len = Lexer.utf8_decode s i in go (i + len) (c :: acc)
  in
  go 0 []

let char_str c = let b = Buffer.create 4 in Lexer.utf8_encode b c; Buffer.contents b

(* the same limit as STN_MAX_ALLOC in the runtime *)
let max_alloc = Int64.shift_left 1L 40
let too_large loc = trap "allocation too large" loc "the requested size is too large"

(* The same rule as stn_str_from_bytes in the runtime: bytes that do not start a
   well-formed UTF-8 sequence become U+FFFD. *)
(* ---------- the system (module io, section 20.1) ---------- *)

(* the program's arguments, after its own name *)
let program_args : string list ref = ref []

(* An error of the system as the runtime gives it: the kind of the failure (1 not found, 2 already
   exists, 3 not a directory, 4 a directory, 5 permission denied, 6 invalid data, 7 storage full,
   8 another), the system's code for it and its message. OCaml names the errors and not their
   numbers, so the numbers are Linux's, which is where the C runtime's come from too. *)
let sys_error (e : Unix.error) : int * int * string =
  let open Unix in
  let code = match e with
    | EPERM -> 1 | ENOENT -> 2 | ESRCH -> 3 | EINTR -> 4 | EIO -> 5 | ENXIO -> 6 | E2BIG -> 7 | ENOEXEC -> 8
    | EBADF -> 9 | ECHILD -> 10 | EAGAIN -> 11 | ENOMEM -> 12 | EACCES -> 13 | EFAULT -> 14 | EBUSY -> 16
    | EEXIST -> 17 | EXDEV -> 18 | ENODEV -> 19 | ENOTDIR -> 20 | EISDIR -> 21 | EINVAL -> 22 | ENFILE -> 23
    | EMFILE -> 24 | ENOTTY -> 25 | EFBIG -> 27 | ENOSPC -> 28 | ESPIPE -> 29 | EROFS -> 30 | EMLINK -> 31
    | EPIPE -> 32 | EDOM -> 33 | ERANGE -> 34 | EDEADLK -> 35 | ENAMETOOLONG -> 36 | ENOLCK -> 37 | ENOSYS -> 38
    | ENOTEMPTY -> 39 | ELOOP -> 40 | EUNKNOWNERR n -> n | _ -> 0 in
  let kind = match e with
    | ENOENT -> 1 | EEXIST -> 2 | ENOTDIR -> 3 | EISDIR -> 4 | EACCES | EPERM -> 5 | ENOSPC -> 7
    | EUNKNOWNERR 122 -> 7 | _ -> 8 in
  (kind, code, Unix.error_message e)

let path_ok (p : string) = not (String.contains p '\000')

let sanitize_utf8 (s : string) : string =
  let n = String.length s in
  let b = Buffer.create n in
  let i = ref 0 in
  while !i < n do
    let c = Char.code s.[!i] in
    if c < 0x80 then (Buffer.add_char b s.[!i]; incr i)
    else begin
      let len, min, cp0 =
        if c >= 0xC2 && c <= 0xDF then (2, 0x80, c land 0x1F)
        else if c >= 0xE0 && c <= 0xEF then (3, 0x800, c land 0x0F)
        else if c >= 0xF0 && c <= 0xF4 then (4, 0x10000, c land 0x07)
        else (0, 0, 0)
      in
      let ok = ref (len > 0 && !i + len <= n) and cp = ref cp0 in
      for k = 1 to len - 1 do
        if !ok then begin
          let d = Char.code s.[!i + k] in
          if d land 0xC0 <> 0x80 then ok := false else cp := (!cp lsl 6) lor (d land 0x3F)
        end
      done;
      if !ok && (!cp < min || !cp > 0x10FFFF || (!cp >= 0xD800 && !cp <= 0xDFFF)) then ok := false;
      if !ok then (Buffer.add_string b (String.sub s !i len); i := !i + len)
      else (Buffer.add_string b "\xEF\xBF\xBD"; incr i)
    end
  done;
  Buffer.contents b

let is_boundary s i = i = String.length s || i = 0 || (Char.code s.[i] land 0xC0 <> 0x80)

(* ---------- traits ---------- *)

let resolve env trait targs meth self = Typecheck.impl_method_in (Typecheck.rtab_of_prog env.prog) trait targs meth self

let rec show_value env (t : ty) (v : value) : string =
  let t = tsub env t in
  match (repr t, v) with
  | TInt k, VInt i -> int_to_string k i
  | TFloat, VFloat f -> float_to_string f
  | TF32, VFloat f -> f32_to_string f
  | TBool, VBool b -> if b then "true" else "false"
  | TChar, VChar c -> char_str c
  | TUnit, _ -> "()"
  | TStr, VStr s -> s
  | TDur, VInt n -> Int64.to_string n ^ "ns"
  | TBytes, VInt n -> Int64.to_string n ^ "b"
  | TTuple ts, VTuple vs -> "(" ^ String.concat ", " (List.mapi (fun i t -> show_value env t vs.(i)) ts) ^ ")"
  | TErr _, VErr (et, x) -> show_value env et x
  | TAny _, VAny (hidden, inner) -> show_value env hidden inner
  | _ -> (
      match resolve env "Show" [] "show" t with
      | Some (f, targs) -> as_str (call_fn env f targs [ v ] Syntax.noloc)
      | None -> "<" ^ show_ty t ^ ">")

(* ---------- calls ---------- *)

and call_fn env (name : string) (targs : ty list) (args : value list) loc : value =
  let tf = match Hashtbl.find_opt env.prog.fns name with Some f -> f | None -> failwith ("interp: no function " ^ name) in
  let sub = List.combine (List.map fst tf.fsig.stparams) targs in
  let env' = { env with vars = Hashtbl.create 16; sub } in
  List.iter2 (fun v a -> bind env' v a) tf.fparams args;
  if List.mem "yield" tf.fsig.smods then VIter (new_gen (fun () -> try ignore (eval env' tf.fbody) with Return _ -> ()))
  else
  try eval env' tf.fbody with Return v -> v

(* A call of a user function with mut parameters: run it, then read back the
   final values of the mut parameters. *)
and invoke env (tf : tfn) sub (vals : value list) : value * value list =
  match tf.fsig.smodule, tf.fsig.sdisplay, vals with
  | "core", "sort_by", [ VArr a; f ] -> sort_by_as_built env a f
  | _ ->
  let env' = { env with vars = Hashtbl.create 16; sub } in
  List.iter2 (fun v a -> bind env' v a) tf.fparams vals;
  let outs () = List.map (fun (v : var) -> !(get_var env' v)) tf.fparams in
  if List.mem "yield" tf.fsig.smods then (VIter (new_gen (fun () -> try ignore (eval env' tf.fbody) with Return _ -> ())), outs ())
  else
  match scoped (fun () -> eval env' tf.fbody) with
  | r -> (r, outs ())
  | exception Return r -> (r, outs ())
  | exception (Failed _ as e) -> raise (Partial (outs (), e))

(* The prelude's sort_by as the C backend builds it (cgen's sortby_helper), step for step, so that a
   function `before` that prints, counts or fails sees the same calls in the same order: a stable
   quicksort around the median of three, partitioning out of place; the elements equal to a pivot
   not after its ancestor's put aside at once; insertion for sixteen or fewer; and a merge sort,
   with half the length put aside, past a depth of twice the bits of the length. When `before`
   fails, the array holds each of its elements once. *)
and sort_by_as_built env (a : value array) (f : value) : value * value list =
  let a = Array.copy a in
  let n = Array.length a in
  let sc = Array.make (max 1 n) VUnit in
  let before x y =
    let r = match f with
      | VClosure (lam, caps, sub) -> fst (invoke_closure env lam caps sub [ x; y ])
      | VFn (name, tys) ->
          let tf = Hashtbl.find env.prog.fns name in
          fst (invoke env tf (List.combine (List.map fst tf.fsig.stparams) tys) [ x; y ])
      | _ -> failwith "interp: sort_by of a non-function" in
    match r with VBool b -> b | _ -> failwith "interp: sort_by: before gave no Bool" in
  let failed e = raise (Partial ([ VArr a; f ], (match e with Partial (_, inner) -> inner | e -> e))) in
  let cmp ?(undo = fun () -> ()) x y = try before x y with e -> undo (); failed e in
  let ins lo n =
    for i = 1 to n - 1 do
      let x = a.(lo + i) in
      let j = ref i in
      (try
         while !j > 0 do
           if not (cmp ~undo:(fun () -> a.(lo + !j) <- x) x a.(lo + !j - 1)) then raise Exit;
           a.(lo + !j) <- a.(lo + !j - 1);
           decr j
         done
       with Exit -> ());
      a.(lo + !j) <- x
    done in
  let rec merge lo n =
    if n <= 16 then ins lo n
    else begin
      let mid = n / 2 in
      merge lo mid;
      merge (lo + mid) (n - mid);
      if cmp a.(lo + mid) a.(lo + mid - 1) then begin
        Array.blit a lo sc 0 mid;
        let i = ref 0 and j = ref mid and k = ref 0 in
        while !i < mid && !j < n do
          let r = cmp ~undo:(fun () -> Array.blit sc !i a (lo + !k) (mid - !i)) a.(lo + !j) sc.(!i) in
          if r then (a.(lo + !k) <- a.(lo + !j); incr j) else (a.(lo + !k) <- sc.(!i); incr i);
          incr k
        done;
        Array.blit sc !i a (lo + !k) (mid - !i)
      end
    end in
  (* the elements of [lo, lo + n) that go left (x not after pv when le, else x before pv) first, in
     order, then the others, in order; how many went left *)
  let part lo n pv le =
    let left = ref [] and right = ref [] in
    for i = 0 to n - 1 do
      let x = a.(lo + i) in
      let b = if le then not (cmp pv x) else cmp x pv in
      if b then left := x :: !left else right := x :: !right
    done;
    let l = List.length !left in
    List.iteri (fun i x -> a.(lo + i) <- x) (List.rev !left);
    List.iteri (fun i x -> a.(lo + l + i) <- x) (List.rev !right);
    l in
  let rec qs lo n anc depth =
    if n <= 16 then ins lo n
    else if depth = 0 then merge lo n
    else begin
      let depth = depth - 1 in
      let x = a.(lo + n / 4) and y = a.(lo + n / 2) and z = a.(lo + 3 * n / 4) in
      let pv =
        if cmp y x then (if cmp z y then y else if cmp z x then z else x)
        else (if cmp z x then x else if cmp z y then z else y) in
      let equal = match anc with Some an -> not (cmp an pv) | None -> false in
      if equal then begin
        let l = part lo n pv true in
        qs (lo + l) (n - l) None depth
      end else begin
        let l = part lo n pv false in
        qs lo l anc depth;
        qs (lo + l) (n - l) (Some pv) depth
      end
    end in
  let bits n = let rec go k v = if v = 0 then k else go (k + 1) (v lsr 1) in go 0 (n lor 1) in
  if n > 1 then qs 0 n None (2 * bits n);
  (VUnit, [ VArr a; f ])

and invoke_closure env (lam : lambda) caps sub (vals : value list) : value * value list =
  let env' = { env with vars = Hashtbl.create 16; sub } in
  List.iter (fun (id, r) -> Hashtbl.replace env'.vars id r) caps;
  List.iter2 (fun v a -> bind env' v a) lam.lparams vals;
  let outs () = List.map (fun (v : var) -> !(get_var env' v)) lam.lparams in
  match scoped (fun () -> eval env' lam.lbody) with
  | r -> (r, outs ())
  | exception Return r -> (r, outs ())
  | exception (Failed _ as e) -> raise (Partial (outs (), e))

and apply_convs env (convs : conv list) f =
  try f ()
  with Failed (t, v) -> (
    match List.find_opt (fun cv -> ty_equal (tsub env cv.cfrom) t) convs with
    | Some cv ->
        (* found again for the types as they are here, with a generic impl's type arguments *)
        let target = tsub env cv.cto in
        let f, tys = match resolve env "From" [ t ] "from" target with Some r -> r | None -> (cv.cfn, []) in
        let v' = call_fn env f tys [ v ] Syntax.noloc in
        raise (Failed (target, v'))
    | None -> raise (Failed (t, v)))

(* the function a lend callee runs, if it is a lend function *)
and lend_target env (cl : callee) : (tfn * (string * ty) list) option =
  let found =
    match cl with
    | CFn (name, tys) ->
        let tf = Hashtbl.find env.prog.fns name in
        Some (tf, List.combine (List.map fst tf.fsig.stparams) (List.map (tsub env) tys))
    | CTrait (tr, ta, m, self, own) -> (
        match resolve env tr (List.map (tsub env) ta) m (tsub env self) with
        | Some (f, ftys) ->
            let tf = Hashtbl.find env.prog.fns f in
            Some (tf, List.combine (List.map fst tf.fsig.stparams) (ftys @ List.map (tsub env) own))
        | None -> None)
    | _ -> None
  in
  match found with Some (tf, _) when tf.fsig.slend <> None -> found | _ -> None

(* Run a lend function up to its lend statement and return the lent place. What the function
   did to its mut parameters on the way there is copied back to the caller's places as soon as
   it lends, as for any mut argument (section 4.2), whether or not the lent place is then
   written. Writing to the place writes into the callee's copy, which is copied back again. *)
and lend_place env (tf, sub) (targs : targ list) : (unit -> value) * (value -> unit) =
  let places, vals = eval_args env ~hold:true targs in
  let env' = { env with vars = Hashtbl.create 16; sub } in
  List.iter2 (fun v a -> bind env' v a) tf.fparams vals;
  let get, set =
    match eval env' tf.fbody with
    | _ -> failwith "interp: a lend function ended without lend"
    | exception Lent p -> p
  in
  let write_back () =
    List.iter2 (fun p (v : var) -> match p with Some (_, put) -> put !(get_var env' v) | None -> ()) places tf.fparams
  in
  write_back ();
  (get, fun x -> set x; write_back ())

(* Arguments are evaluated left to right. A mut argument is resolved to its place where it
   is written, and when the callee is a function the shared cell it lives in is busy from
   there to the end of the frame (section 13.3), as in the C backend: a later argument that
   reaches the cell traps, an earlier one does not. A built-in cannot reach a closure, so
   nothing is lent for it. The callee works on a mut place as it is when the call starts, so
   the places are read after the other arguments, in order, as C reads them at the call. *)
and eval_args env ~hold (targs : targ list) : ((unit -> value) * (value -> unit)) option list * value list =
  let rec go acc = function
    | [] -> List.rev acc
    | ta :: rest ->
        let slot =
          if ta.amode = MMut then begin
            let p = place_of_expr env ta.a in
            if hold then hold_busy env ta.a;
            `Place p
          end else `Val (eval env ta.a)
        in
        go (slot :: acc) rest
  in
  let slots = go [] targs in
  let rec read = function
    | [] -> []
    | `Place (get, _) :: rest -> let v = get () in v :: read rest
    | `Val v :: rest -> v :: read rest
  in
  (List.map (function `Place p -> Some p | `Val _ -> None) slots, read slots)

and eval_call env (cl : callee) (targs : targ list) convs loc : value =
  match lend_target env cl with
  | Some target -> fst (lend_once loc (fun () -> lend_place env target targs)) ()
  | None ->
  apply_convs env convs (fun () ->
      let fval = match cl with CClosure f -> Some (eval env f) | _ -> None in
      let places, vals = eval_args env ~hold:(match cl with CBuiltin _ -> false | _ -> true) targs in
      let write_back outs =
        let rec go ps os =
          match (ps, os) with
          | Some (_, set) :: ps, o :: os -> set o; go ps os
          | None :: ps, _ :: os -> go ps os
          | _ -> ()
        in
        go places outs
      in
      let run f = match f () with
        | (r, outs) -> write_back outs; r
        | exception Partial (outs, e) -> write_back outs; raise e
      in
      match cl with
      | CFn (name, tys) ->
          let tf = Hashtbl.find env.prog.fns name in
          let sub = List.combine (List.map fst tf.fsig.stparams) (List.map (tsub env) tys) in
          run (fun () -> invoke env tf sub vals)
      | CBuiltin (name, tys) -> run (fun () -> builtin env name (List.map (tsub env) tys) vals loc)
      | CTrait (tr, ta, m, self, own) ->
          let self = tsub env self in
          let ta = List.map (tsub env) ta in
          (* a call through a trait value runs the method of the hidden type *)
          let self, vals =
            match (repr self, vals) with
            | TAny _, VAny (hidden, inner) :: rest -> (hidden, inner :: rest)
            | _ -> (self, vals)
          in
          (match resolve env tr ta m self with
           | Some (f, ftys) ->
               let tf = Hashtbl.find env.prog.fns f in
               (* the type parameters of the impl, then those of the method *)
               let sub = List.combine (List.map fst tf.fsig.stparams) (ftys @ List.map (tsub env) own) in
               run (fun () -> invoke env tf sub vals)
           | None -> run (fun () -> (prim_trait env tr m self vals loc, vals)))
      | CClosure _ -> (
          match fval with
          | Some (VClosure (lam, caps, sub)) -> run (fun () -> invoke_closure env lam caps sub vals)
          | Some (VFn (name, tys)) ->
              let tf = Hashtbl.find env.prog.fns name in
              let sub = List.combine (List.map fst tf.fsig.stparams) tys in
              run (fun () -> invoke env tf sub vals)
          | _ -> failwith "interp: call of a non-function"))

(* Built-in trait methods on primitive, tuple and derived types. *)
and prim_trait env tr m self vals loc : value =
  match (tr, vals) with
  | "Show", [ v ] -> VStr (show_value env self v)
  | "Eq", [ a; b ] -> VBool (typed_equal env self a b)
  | "Ord", [ a; b ] -> VInt (Int64.of_int (compare_values self a b))
  | "Hash", [ v ] -> VInt (Int64.of_int (Hashtbl.hash v))
  | "Default", [] -> (
      match repr self with
      | TInt _ -> VInt 0L | TFloat | TF32 -> VFloat 0.0 | TStr -> VStr "" | TBool -> VBool false | TChar -> VChar 0
      | _ -> VUnit)
  | ("Add" | "Sub" | "Mul" | "Div"), [ a; b ] ->
      let op = match tr with "Add" -> Add | "Sub" -> Sub | "Mul" -> Mul | _ -> Div in
      binop env op self a b loc
  | _ -> failwith ("interp: no implementation of " ^ tr ^ "." ^ m ^ " for " ^ show_ty self)

and binop env op (t : ty) a b loc : value =
  match (repr t, a, b) with
  | (TInt k), VInt x, VInt y -> (
      match op with
      | Add -> VInt (add k loc x y) | Sub -> VInt (sub k loc x y) | Mul -> VInt (mul k loc x y)
      | Div -> VInt (div k loc x y) | Mod -> VInt (rem k loc x y)
      | AddW -> VInt (wrap k (Int64.add x y)) | SubW -> VInt (wrap k (Int64.sub x y)) | MulW -> VInt (wrap k (Int64.mul x y))
      | _ -> failwith "binop")
  | (TDur | TBytes), VInt x, VInt y -> (
      match op with
      | Add -> VInt (add IInt loc x y) | Sub -> VInt (sub IInt loc x y)
      | _ -> failwith "binop dur")
  | TFloat, VFloat x, VFloat y -> (
      match op with
      | Add -> VFloat (x +. y) | Sub -> VFloat (x -. y) | Mul -> VFloat (x *. y) | Div -> VFloat (x /. y)
      | Mod -> VFloat (Float.rem x y)
      | _ -> failwith "binop")
  | TF32, VFloat x, VFloat y -> (
      let r = match op with
        | Add -> x +. y | Sub -> x -. y | Mul -> x *. y | Div -> x /. y | Mod -> Float.rem x y
        | _ -> failwith "binop" in
      VFloat (f32_round r))
  | TStr, VStr x, VStr y when op = Add -> VStr (x ^ y)
  | _ -> failwith ("interp: binop on " ^ show_ty t)

(* ---------- places ---------- *)

(* get and set functions for a place expression *)
and cell_root env (e : texpr) : (value ref * Syntax.loc) option =
  match e.e with
  | XVar v when v.vcell -> Some (get_var env v, e.l)
  | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) -> cell_root env b
  | _ -> None

and hold_busy env (e : texpr) =
  match cell_root env e with Some (r, _) -> busy := r :: !busy | None -> ()

and place_of_expr env (e : texpr) : (unit -> value) * (value -> unit) =
  match e.e with
  | XCall (CBuiltin ("entry@Map", tys), [ m; key ], _) ->
      (* the entry of a key that must be there, in a Map that is a place *)
      let get, set = place_of_expr env m.a in
      let k = eval env key.a in
      let kt = List.hd tys in
      let find () =
        match get () with
        | VMap es -> (match map_find env kt es k with Some i -> (es, i) | None -> trap "missing key" e.l "the Map has no entry for this key")
        | _ -> failwith "entry of a non-map"
      in
      ( (fun () -> let es, i = find () in snd es.(i)),
        fun x -> let es, i = find () in let es = Array.copy es in es.(i) <- (fst es.(i), x); set (VMap es) )
  | XCall (cl, targs, _) when lend_target env cl <> None -> lend_once e.l (fun () -> lend_place env (Option.get (lend_target env cl)) targs)
  | _ ->
  (match cell_root env e with
   | Some (r, l) when is_busy r -> cell_busy_trap l "accessed"
   | _ -> ());
  match e.e with
  | XVar v ->
      let r = get_var env v in
      ((fun () -> !r), fun x -> r := x)
  | XField (b, i, _) ->
      let get, set = place_of_expr env b in
      ( (fun () -> match get () with VStruct fs -> fs.(i) | _ -> failwith "field"),
        fun x -> match get () with VStruct fs -> let fs = Array.copy fs in fs.(i) <- x; set (VStruct fs) | _ -> failwith "field" )
  | XTupleGet (b, i) ->
      let get, set = place_of_expr env b in
      ( (fun () -> match get () with VTuple fs -> fs.(i) | _ -> failwith "tuple"),
        fun x -> match get () with VTuple fs -> let fs = Array.copy fs in fs.(i) <- x; set (VTuple fs) | _ -> failwith "tuple" )
  | XIndex (b, ix) ->
      let get, set = place_of_expr env b in
      let i = as_int (eval env ix) in
      let check a = if Int64.compare i 0L < 0 || Int64.compare i (Int64.of_int (Array.length a)) >= 0 then
          trap "index out of range" ix.l (Printf.sprintf "index %Ld, length %d" i (Array.length a)) in
      ( (fun () -> let a = as_arr (get ()) in check a; a.(Int64.to_int i)),
        fun x -> let a = Array.copy (as_arr (get ())) in check a; a.(Int64.to_int i) <- x; set (VArr a) )
  | _ ->
      let v = eval env e in
      ((fun () -> v), fun _ -> ())

and assign env (p : place) (x : value) =
  (* a place starts at a variable or at the place a lend mut call lends *)
  let get, set =
    match p.via with
    | Some call -> place_of_expr env call
    | None -> let r = get_var env p.root in ((fun () -> !r), fun v -> r := v)
  in
  let rec upd (cur : value) path =
    match path with
    | [] -> x
    | PField (i, _) :: rest -> (
        match cur with VStruct fs -> let fs = Array.copy fs in fs.(i) <- upd fs.(i) rest; VStruct fs | _ -> failwith "assign field")
    | PTupleIx i :: rest -> (
        match cur with VTuple fs -> let fs = Array.copy fs in fs.(i) <- upd fs.(i) rest; VTuple fs | _ -> failwith "assign tuple")
    | PIndex ix :: rest ->
        let a = Array.copy (as_arr cur) in
        let i = as_int (eval env ix) in
        if Int64.compare i 0L < 0 || Int64.compare i (Int64.of_int (Array.length a)) >= 0 then
          trap "index out of range" ix.l (Printf.sprintf "index %Ld, length %d" i (Array.length a));
        a.(Int64.to_int i) <- upd a.(Int64.to_int i) rest;
        VArr a
  in
  (* indices are evaluated before the old value is read *)
  set (upd (get ()) p.path)

(* ---------- expressions ---------- *)

and eval env (te : texpr) : value =
  match te.e with
  | XLit l -> (
      match l with
      | LInt s -> (
          match repr (tsub env te.ty) with
          | TFloat | TF32 -> VFloat (float_of_string s)
          | _ -> VInt (parse_int_lit s))
      | LFloat f -> VFloat (if repr te.ty = TF32 then f32_round f else f)
      | LStr s -> VStr s
      | LChar c -> VChar c
      | LBool b -> VBool b
      | LUnit -> VUnit
      | LDur (n, u) -> VInt (dur_value n u))
  | XFStr ps -> VStr (String.concat "" (List.map (fun p -> as_str (eval env p)) ps))
  | XVar v ->
      let r = get_var env v in
      if v.vcell && is_busy r then cell_busy_trap te.l "accessed";
      !r
  | XFnRef (n, ts) -> VFn (n, List.map (tsub env) ts)
  | XCall (cl, args, convs) -> eval_call env cl args convs te.l
  | XField (b, i, _) -> (match eval env b with VStruct fs -> fs.(i) | _ -> failwith "field")
  | XTupleGet (b, i) -> (match eval env b with VTuple fs -> fs.(i) | _ -> failwith "tuple")
  | XIndex (b, ix) ->
      let a = as_arr (eval env b) in
      let i = as_int (eval env ix) in
      if Int64.compare i 0L < 0 || Int64.compare i (Int64.of_int (Array.length a)) >= 0 then
        trap "index out of range" te.l (Printf.sprintf "index %Ld, length %d" i (Array.length a));
      a.(Int64.to_int i)
  | XSlice (b, lo, hi) -> (
      let v = eval env b in
      let lo = as_int (eval env lo) and hi = as_int (eval env hi) in
      match v with
      | VArr a ->
          let n = Int64.of_int (Array.length a) in
          if Int64.compare lo 0L < 0 || Int64.compare hi n > 0 || Int64.compare lo hi > 0 then
            trap "index out of range" te.l (Printf.sprintf "slice %Ld..%Ld, length %Ld" lo hi n);
          VArr (Array.sub a (Int64.to_int lo) (Int64.to_int (Int64.sub hi lo)))
      | VStr s ->
          let n = Int64.of_int (String.length s) in
          if Int64.compare lo 0L < 0 || Int64.compare hi n > 0 || Int64.compare lo hi > 0 then
            trap "index out of range" te.l (Printf.sprintf "slice %Ld..%Ld, length %Ld" lo hi n);
          let lo = Int64.to_int lo and hi = Int64.to_int hi in
          if not (is_boundary s lo && is_boundary s hi) then trap "index out of range" te.l "slice does not fall on character boundaries";
          VStr (String.sub s lo (hi - lo))
      | _ -> failwith "slice")
  | XTuple es -> VTuple (Array.of_list (List.map (eval env) es))
  | XArray es -> VArr (Array.of_list (List.map (eval env) es))
  | XStruct (_, _, es) -> VStruct (Array.of_list (List.map (eval env) es))
  | XVariant (_, _, i, es) -> VVariant (i, Array.of_list (List.map (eval env) es))
  | XIf (c, a, b) ->
      if scoped (fun () -> as_bool (eval env c)) then scoped (fun () -> eval env a) else scoped (fun () -> eval env b)
  | XBlock (ss, v) -> List.iter (exec env) ss; scoped (fun () -> eval env v)
  | XMatch (s, arms) ->
      let v = eval env s in
      let rec go = function
        | [] -> failwith "interp: no arm matched"
        | a :: rest ->
            if match_pat env a.pat v && (match a.guard with Some g -> scoped (fun () -> as_bool (eval env g)) | None -> true)
            then scoped (fun () -> eval env a.body)
            else go rest
      in
      go arms
  | XLambda lam ->
      let caps = List.map (fun (v : var) -> (v.vid, get_var env v)) lam.lcaps in
      VClosure (lam, caps, env.sub)
  | XBin (And, a, b) -> VBool (scoped (fun () -> as_bool (eval env a)) && scoped (fun () -> as_bool (eval env b)))
  | XBin (Or, a, b) -> VBool (scoped (fun () -> as_bool (eval env a)) || scoped (fun () -> as_bool (eval env b)))
  | XBin (((Eq | Ne | Lt | Le | Gt | Ge) as op), a, b) ->
      let x = eval env a and y = eval env b in
      let t = tsub env a.ty in
      let r =
        match op with
        | Eq -> values_equal x y
        | Ne -> not (values_equal x y)
        | _ -> (
            (* NaN compares false *)
            match (x, y) with
            | VFloat fx, VFloat fy -> (match op with Lt -> fx < fy | Le -> fx <= fy | Gt -> fx > fy | _ -> fx >= fy)
            | _ ->
                let c = compare_values t x y in
                match op with Lt -> c < 0 | Le -> c <= 0 | Gt -> c > 0 | _ -> c >= 0)
      in
      VBool r
  | XBin (op, a, b) ->
      let x = eval env a in
      let y = eval env b in
      binop env op (tsub env te.ty) x y te.l
  | XNeg a -> (
      match (repr (tsub env te.ty), eval env a) with
      | TInt k, VInt x -> VInt (sub k te.l 0L x)
      | _, VFloat f -> VFloat (-.f)
      | _ -> failwith "neg")
  | XNot a -> VBool (not (as_bool (eval env a)))
  | XTry a -> (
      match scoped (fun () -> eval env a) with
      | v -> VVariant (0, [| v |])
      | exception Failed (t, v) ->
          let ety = match repr (tsub env te.ty) with TNamed ("Result", [ _; e ]) -> e | _ -> t in
          (* what an arm hands its handle goes by a try that was written (section 7.4) *)
          if is_abort t && not (match repr ety with TErr es -> List.exists is_abort es | e -> is_abort e) then raise (Failed (t, v));
          let v = match repr ety with TErr _ -> VErr (t, v) | _ -> v in
          VVariant (1, [| v |]))
  | XConv a -> convert env (tsub env a.ty) (tsub env te.ty) (eval env a) te.l
  | XPack a -> (
      (* a generic function instantiated with a trait value gets one already *)
      match repr (tsub env a.ty) with
      | TAny _ -> eval env a
      | at ->
          (* as in C, only Show has a built-in method table *)
          (match repr (tsub env te.ty) with
           | TAny (tr, ta) when tr <> "Show" ->
               let info = Hashtbl.find env.prog.traits tr in
               List.iter
                 (fun (m, _) ->
                   if resolve env tr (List.map (tsub env) ta) m at = None then
                     raise (Syntax.Unsupported (Printf.sprintf "%s cannot be used as %s: its implementation of %s is built in and has no method table" (show_ty at) (show_ty (tsub env te.ty)) tr, te.l)))
                 info.trmethods_
           | _ -> ());
          VAny (at, eval env a))
  | XFail a -> (
      let v = eval env a in
      match v with
      | VErr (t, x) -> raise (Failed (t, x))
      | _ -> raise (Failed (tsub env a.ty, v)))
  | XComp (body, comps) ->
      let acc = ref [] in
      let rec go = function
        | [] -> acc := scoped (fun () -> eval env body) :: !acc
        | cp :: rest ->
            iterate env cp.csrc (fun x ->
                if match_pat env cp.cvar x then
                  match cp.ccond with Some c when not (scoped (fun () -> as_bool (eval env c))) -> () | _ -> go rest)
      in
      go comps;
      VArr (Array.of_list (List.rev !acc))
  | XNone -> VUnit

and iterate env (src : titer) (f : value -> unit) =
  match src with
  | IRange (a, b) ->
      let lo = as_int (eval env a) and hi = as_int (eval env b) in
      let k = match repr (tsub env a.ty) with TInt k -> k | _ -> IInt in
      let i = ref lo in
      while compare_int k !i hi < 0 do
        f (VInt !i);
        i := Int64.add !i 1L
      done
  | IArray (a, _) ->
      let arr = as_arr (eval env a) in
      Array.iter f arr

and convert env (from : ty) (target : ty) (v : value) loc : value =
  let range_trap () = trap "integer overflow" loc (Printf.sprintf "the value does not fit in %s" (show_ty target)) in
  match (repr from, repr target, v) with
  | TInt fk, TInt tk, VInt x ->
      (* compare as mathematical integers *)
      let neg = ikind_signed fk && Int64.compare x 0L < 0 in
      let big_unsigned = fk = U64 && Int64.compare x 0L < 0 in
      (match tk with
       | U64 -> if neg then range_trap ()
       | IInt | I64 -> if big_unsigned then range_trap ()
       | _ -> if big_unsigned || not (fits tk x) then range_trap ());
      VInt x
  | (TBool | TChar), TInt tk, _ ->
      let x = as_int v in
      if not (fits tk x) then range_trap ();
      VInt x
  | TInt fk, (TFloat | TF32), VInt x ->
      let f = if fk = U64 && Int64.compare x 0L < 0 then Int64.to_float (Int64.shift_right_logical x 1) *. 2.0 +. Int64.to_float (Int64.logand x 1L) else Int64.to_float x in
      VFloat (if repr target = TF32 then f32_round f else f)
  | (TFloat | TF32), TInt tk, VFloat f ->
      if Float.is_nan f then range_trap ();
      let t = Float.trunc f in
      let lo = Int64.to_float (min_of tk) in
      let hi = if tk = U64 then 18446744073709551616.0 else Int64.to_float (max_of tk) +. 1.0 in
      if t < lo || t >= hi then range_trap ();
      if tk = U64 && t >= 9223372036854775808.0 then VInt (Int64.add (Int64.of_float (t -. 9223372036854775808.0)) Int64.min_int)
      else VInt (Int64.of_float t)
  | (TFloat | TF32), TFloat, VFloat f -> VFloat f
  | (TFloat | TF32), TF32, VFloat f -> VFloat (f32_round f)
  | TBool, (TFloat | TF32), VBool b -> VFloat (if b then 1.0 else 0.0)
  | TChar, (TFloat | TF32), VChar c -> VFloat (float_of_int c)
  | TInt _, TChar, VInt x ->
      if Int64.compare x 0L < 0 || Int64.compare x 0x10FFFFL > 0 || (Int64.compare x 0xD800L >= 0 && Int64.compare x 0xDFFFL <= 0) then
        trap "invalid character" loc (Printf.sprintf "%Ld is not a Unicode scalar value" x);
      VChar (Int64.to_int x)
  | (TDur | TBytes), TInt _, VInt x -> VInt x
  | TInt _, (TDur | TBytes), VInt x -> VInt x
  | _ -> failwith ("convert " ^ show_ty from ^ " to " ^ show_ty target)

(* ---------- patterns ---------- *)

and match_pat env (p : tpat) (v : value) : bool =
  match (p, v) with
  | TPWild, _ -> true
  | TPVar var, _ -> bind env var v; true
  | TPLit (l, t), _ -> values_equal (eval env { e = XLit l; ty = t; l = Syntax.noloc }) v
  | TPVariant (_, _, i, ps), VVariant (j, vs) -> i = j && List.for_all2 (fun p v -> match_pat env p v) ps (Array.to_list vs)
  | TPVariant (_, _, i, ps), _ -> false
  | TPStruct (_, _, ps), VStruct vs | TPTuple ps, VTuple vs -> List.for_all2 (fun p v -> match_pat env p v) ps (Array.to_list vs)
  | TPTuple [], VUnit -> true
  | TPArray (ps, rest), VArr a ->
      let n = List.length ps in
      (if rest then Array.length a >= n else Array.length a = n)
      && List.for_all2 (fun p v -> match_pat env p v) ps (Array.to_list (Array.sub a 0 n))
  | TPErrType (t, p), VErr (t', x) -> ty_equal (tsub env t) t' && match_pat env p x
  | TPErrType (_, p), _ -> match_pat env p v
  | _ -> false

(* ---------- statements ---------- *)

and exec env (s : tstmt) : unit =
  let saved = !busy in
  Fun.protect ~finally:(fun () -> busy := saved) (fun () -> exec_ env s)

and exec_ env (s : tstmt) : unit =
  match s.st with
  | SLet (p, e) ->
      let v = eval env e in
      if not (match_pat env p v) then trap "pattern mismatch" s.sl "the value does not match the let pattern"
  | SVar (v, e) -> bind env v (eval env e)
  | SAssign (p, e) ->
      let run () =
        let x = eval env e in
        if p.root.vcell && is_busy (get_var env p.root) then cell_busy_trap s.sl "assigned";
        assign env p x in
      (match p.via with
       | None -> run ()
       | Some call ->
           let saved = !lent_once in
           lent_once := (call.l, ref None) :: saved;
           Fun.protect ~finally:(fun () -> lent_once := saved) run)
  | SExpr e -> ignore (eval env e)
  | SReturn e -> raise (Return (eval env e))
  | SBreak -> raise Break
  | SContinue -> raise Continue
  | SWhile (c, body) -> (
      try
        while scoped (fun () -> as_bool (eval env c)) do
          try ignore (eval env body) with Continue -> ()
        done
      with Break -> ())
  | SFor (p, src, body) -> (
      try
        match (src, p) with
        | IArray (arr, MMut), TPVar var ->
            (* for x in mut xs: each element is a mutable place *)
            let get, set = place_of_expr env arr in
            hold_busy env arr;
            let n = Array.length (as_arr (get ())) in
            for i = 0 to n - 1 do
              let a = as_arr (get ()) in
              if i < Array.length a then begin
                bind env var a.(i);
                (try ignore (eval env body) with Continue -> ());
                let a = Array.copy (as_arr (get ())) in
                if i < Array.length a then (a.(i) <- !(get_var env var); set (VArr a))
              end
            done
        | _ ->
            iterate env src (fun x ->
                ignore (match_pat env p x);
                try ignore (eval env body) with Continue -> ())
      with Break -> ())
  | SAssert (e, _) ->
      if not (as_bool (eval env e)) then raise (Assert_failed (describe_assert env e, s.sl))
  | SAssertFails (t, e) -> (
      match eval env e with
      | _ -> raise (Assert_failed ("expected a failure with " ^ show_ty t ^ ", but the expression succeeded", s.sl))
      | exception (Failed (t', _) as e) when is_abort t' -> raise e
      | exception Failed (t', _) when ty_equal (tsub env t) t' -> ()
      | exception Failed (t', v) ->
          raise (Assert_failed (Printf.sprintf "expected a failure with %s, got %s: %s" (show_ty t) (show_ty t') (show_value env t' v), s.sl)))
  | SCheck e -> if not (as_bool (eval env e)) then trap "check failed" s.sl "the checked condition is false"
  | SLocalFn (v, lam) ->
      let caps = List.map (fun (cv : var) -> (cv.vid, get_var env cv)) lam.lcaps in
      bind env v (VClosure (lam, caps, env.sub))
  | SLend e -> raise (Lent (place_of_expr env e))
  | SYield e -> gen_yield (eval env e)

(* When assert e fails, show the value of each side of a comparison (section 20.2). *)
and describe_assert env (e : texpr) : string =
  match e.e with
  | XBin ((Eq | Ne | Lt | Le | Gt | Ge), a, b) ->
      Printf.sprintf "assertion failed: left = %s, right = %s" (show_value env a.ty (eval env a)) (show_value env b.ty (eval env b))
  | XNot { e = XCall (CTrait ("Eq", _, _, t, _), [ a; b ], _); _ } | XCall (CTrait ("Eq", _, _, t, _), [ a; b ], _) ->
      Printf.sprintf "assertion failed: left = %s, right = %s" (show_value env t (eval env a.a)) (show_value env t (eval env b.a))
  | _ -> "assertion failed"

(* ---------- maps and sets ---------- *)

(* Keys are compared as == compares them: by the Eq of their type, an impl of the program included. *)
and key_equal env (k : ty) a b : bool = typed_equal env k a b

(* a == b at the type t, as the C backend compares: by the Eq of the program where a type has one,
   and otherwise part by part at the types of the parts, so that an Eq of the program on a key,
   a field or an element is honored wherever it sits. Maps and Sets are equal when each entry of
   one has an equal key in the other with an equal value, in whatever order each was built. *)
and typed_equal env (t : ty) a b : bool =
  let t = tsub env t in
  match resolve env "Eq" [] "eq" t with
  | Some (f, ftys) ->
      let tf = Hashtbl.find env.prog.fns f in
      let sub = List.combine (List.map fst tf.fsig.stparams) ftys in
      as_bool (fst (invoke env tf sub [ a; b ]))
  | None -> (
      match (repr t, a, b) with
      | TNamed ("Map", [ kt; vt ]), VMap xs, VMap ys ->
          Array.length xs = Array.length ys
          && Array.for_all
               (fun (k, v) -> match map_find env kt ys k with Some i -> typed_equal env vt v (snd ys.(i)) | None -> false)
               xs
      | TNamed ("Set", [ kt ]), VSet xs, VSet ys ->
          Array.length xs = Array.length ys && Array.for_all (fun k -> set_find env kt ys k <> None) xs
      | TArray et, VArr xs, VArr ys -> Array.length xs = Array.length ys && Array.for_all2 (typed_equal env et) xs ys
      | TTuple ts, VTuple xs, VTuple ys -> List.for_all2 (fun t (x, y) -> typed_equal env t x y) ts (List.combine (Array.to_list xs) (Array.to_list ys))
      | TNamed (n, args), VStruct xs, VStruct ys -> (
          match Hashtbl.find_opt env.prog.decls n with
          | Some { dbody = DStruct fs; dparams; _ } ->
              let s = List.combine dparams args in
              List.for_all2 (fun (f : field_info) (x, y) -> typed_equal env (subst s f.fty) x y) fs (List.combine (Array.to_list xs) (Array.to_list ys))
          | _ -> values_equal a b)
      | TNamed (n, args), VVariant (i, xs), VVariant (j, ys) -> (
          i = j
          &&
          match Hashtbl.find_opt env.prog.decls n with
          | Some { dbody = DData vs; dparams; _ } ->
              let s = List.combine dparams args in
              let v = List.nth vs i in
              List.for_all2 (fun (f : field_info) (x, y) -> typed_equal env (subst s f.fty) x y) v.vfields (List.combine (Array.to_list xs) (Array.to_list ys))
          | _ -> values_equal a b)
      | _ -> values_equal a b)

and map_find env k (es : (value * value) array) key = find_index (fun (k', _) -> key_equal env k k' key) es
and set_find env k (ks : value array) key = find_index (fun k' -> key_equal env k k' key) ks

and map_put env k es key v =
  match map_find env k es key with
  | Some i -> let es = Array.copy es in es.(i) <- (fst es.(i), v); es
  | None -> Array.append es [| (key, v) |]

and set_add env k ks key = match set_find env k ks key with Some _ -> ks | None -> Array.append ks [| key |]

(* ---------- built-in functions ---------- *)

(* The C functions the interpreter stands in for (section 18.1). It cannot call C, so a foreign
   declaration runs here only when it names one of these functions of the C library, which act
   on values of the interpreter and on a memory of its own: an address is a number that malloc
   gave, and what is written at an address is read back from that address. A program that calls
   any other C function runs as a C build. *)
and c_text = function
  | VStruct [| VStr s |] -> (match String.index_opt s '\000' with Some i -> String.sub s 0 i | None -> s)
  | _ -> failwith "interp: a C string"

and c_ptr (a : int64) = VStruct [| VInt a |]

and c_put_text (s : string) : int64 =
  let a = !c_next in
  c_next := Int64.add a (Int64.of_int ((String.length s + 16) land lnot 15));
  Hashtbl.replace c_blocks a (String.length s + 1);
  String.iteri (fun i ch -> Hashtbl.replace c_mem (Int64.add a (Int64.of_int i)) (VInt (Int64.of_int (Char.code ch)))) s;
  Hashtbl.replace c_mem (Int64.add a (Int64.of_int (String.length s))) (VInt 0L);
  a

and extern_emul _env (sym : string) (vals : value list) loc : value * value list =
  let pure v = (v, vals) in
  let i32 x = VInt (Int64.of_int32 (Int64.to_int32 x)) in
  let ch f = function VInt c -> i32 (if c >= 0L && c < 256L then Int64.of_int (f (Char.chr (Int64.to_int c))) else c) | _ -> failwith "interp: a character" in
  let flag f = ch (fun c -> if f c then 1 else 0) in
  match sym, vals with
  | ("abs" | "labs" | "llabs"), [ VInt x ] -> pure (VInt (Int64.abs x))
  | "strlen", [ s ] -> pure (VInt (Int64.of_int (String.length (c_text s))))
  | "strcmp", [ a; b ] -> pure (i32 (Int64.of_int (compare (c_text a) (c_text b))))
  | ("atoi" | "atol" | "atoll"), [ s ] ->
      let t = String.trim (c_text s) in
      let n = String.length t in
      let neg = n > 0 && t.[0] = '-' in
      let i = ref (if n > 0 && (t.[0] = '-' || t.[0] = '+') then 1 else 0) in
      let v = ref 0L in
      while !i < n && t.[!i] >= '0' && t.[!i] <= '9' do v := Int64.add (Int64.mul !v 10L) (Int64.of_int (Char.code t.[!i] - 48)); incr i done;
      let v = if neg then Int64.neg !v else !v in
      pure (if sym = "atoi" then i32 v else VInt v)
  | "toupper", [ c ] -> pure (ch (fun c -> Char.code (Char.uppercase_ascii c)) c)
  | "tolower", [ c ] -> pure (ch (fun c -> Char.code (Char.lowercase_ascii c)) c)
  | "isdigit", [ c ] -> pure (flag (fun c -> c >= '0' && c <= '9') c)
  | "isalpha", [ c ] -> pure (flag (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) c)
  | "isupper", [ c ] -> pure (flag (fun c -> c >= 'A' && c <= 'Z') c)
  | "islower", [ c ] -> pure (flag (fun c -> c >= 'a' && c <= 'z') c)
  | "isspace", [ c ] -> pure (flag (fun c -> c = ' ' || (c >= '\t' && c <= '\r')) c)
  | "sqrt", [ VFloat x ] -> pure (VFloat (sqrt x))
  | "fabs", [ VFloat x ] -> pure (VFloat (Float.abs x))
  | "floor", [ VFloat x ] -> pure (VFloat (floor x))
  | "ceil", [ VFloat x ] -> pure (VFloat (ceil x))
  | "pow", [ VFloat x; VFloat y ] -> pure (VFloat (x ** y))
  | "fmod", [ VFloat x; VFloat y ] -> pure (VFloat (Float.rem x y))
  | "putchar", [ VInt c ] -> Buffer.add_char out (Char.chr (Int64.to_int c land 255)); pure (i32 c)
  | "puts", [ s ] -> Buffer.add_string out (c_text s); Buffer.add_char out '\n'; pure (VInt 0L)
  | "write", [ VInt fd; VArr bytes; VInt n ] ->
      let n = min (Int64.to_int n) (Array.length bytes) in
      let b = Buffer.create n in
      for i = 0 to n - 1 do (match bytes.(i) with VInt c -> Buffer.add_char b (Char.chr (Int64.to_int c land 255)) | _ -> ()) done;
      if fd = 2L then begin flush_out (); prerr_string (Buffer.contents b); flush stderr end
      else if fd = 1L then Buffer.add_buffer out b
      else trap "foreign call" loc "the interpreter's write reaches only standard output and standard error";
      pure (VInt (Int64.of_int n))
  | ("malloc" | "calloc"), _ ->
      let n = match vals with [ VInt n ] -> n | [ VInt a; VInt b ] -> Int64.mul a b | _ -> failwith "interp: malloc" in
      if n < 0L || n > 0x40000000L then pure (c_ptr 0L)
      else begin
        let a = !c_next in
        c_next := Int64.add a (Int64.logand (Int64.add (max n 1L) 15L) (Int64.lognot 15L));
        Hashtbl.replace c_blocks a (Int64.to_int n);
        pure (c_ptr a)
      end
  | "free", [ VStruct [| VInt a |] ] ->
      if a <> 0L then begin
        match Hashtbl.find_opt c_blocks a with
        | Some n ->
            Hashtbl.remove c_blocks a;
            (* small blocks forget what was written in them; a large one is left, which no test reads *)
            if n <= 65536 then for i = 0 to n - 1 do Hashtbl.remove c_mem (Int64.add a (Int64.of_int i)) done
        | None -> trap "foreign call" loc "free of an address that malloc did not give, or that was freed already"
      end;
      pure VUnit
  (* files, as stdio has them: a FILE* is an address that stands for a channel *)
  | "fopen", [ path; mode ] ->
      let path = c_text path and mode = c_text mode in
      let opened =
        try
          if mode <> "" && mode.[0] = 'r' then Some (`In (open_in_bin path))
          else if mode <> "" && mode.[0] = 'w' then Some (`Out (open_out_bin path))
          else if mode <> "" && mode.[0] = 'a' then Some (`Out (open_out_gen [ Open_append; Open_creat; Open_binary ] 0o644 path))
          else None
        with Sys_error _ -> None in
      (match opened with
       | Some ch ->
           let a = !c_next in
           c_next := Int64.add a 16L;
           Hashtbl.replace c_files a ch;
           pure (c_ptr a)
       | None -> pure (c_ptr 0L))
  | "fclose", [ VStruct [| VInt a |] ] ->
      (match Hashtbl.find_opt c_files a with
       | Some (`In ch) -> close_in ch; Hashtbl.remove c_files a; pure (VInt 0L)
       | Some (`Out ch) -> close_out ch; Hashtbl.remove c_files a; pure (VInt 0L)
       | None -> trap "foreign call" loc "fclose of an address that fopen did not give, or that was closed already")
  | "fwrite", [ VStr text; VInt count; VStruct [| VInt a |] ] ->
      (match Hashtbl.find_opt c_files a with
       | Some (`Out ch) -> for _ = 1 to Int64.to_int count do output_string ch text done; pure (VInt count)
       | _ -> trap "foreign call" loc "fwrite to an address that is not a file open for writing")
  | "fputs", [ text; VStruct [| VInt a |] ] ->
      (match Hashtbl.find_opt c_files a with
       | Some (`Out ch) -> output_string ch (c_text text); pure (VInt 0L)
       | _ -> trap "foreign call" loc "fputs to an address that is not a file open for writing")
  | "getline", [ VStruct [| VInt line |]; VInt _; VStruct [| VInt a |] ] ->
      (match Hashtbl.find_opt c_files a with
       | Some (`In ch) ->
           (match (try Some (input_line ch) with End_of_file -> None) with
            | Some text ->
                (* input_line took the newline off: it is there unless the file ended first *)
                let text = if pos_in ch > 0 && (seek_in ch (pos_in ch - 1); input_char ch = '\n') then text ^ "\n" else text in
                if line <> 0L then Hashtbl.remove c_blocks line;
                let at = c_put_text text in
                (VInt (Int64.of_int (String.length text)), [ c_ptr at; VInt (Int64.of_int (String.length text + 1)); VStruct [| VInt a |] ])
            | None -> pure (VInt (-1L)))
       | _ -> trap "foreign call" loc "getline from an address that is not a file open for reading")
  | "getenv", [ name ] ->
      pure (c_ptr (match Sys.getenv_opt (c_text name) with Some v -> c_put_text v | None -> 0L))
  | _ ->
      raise (Syntax.Unsupported (Printf.sprintf "the interpreter cannot call the C function '%s': it stands in for a few functions of the C library only. Build the program, with 'starnite build' or 'starnite run', to call it" sym, loc))

and builtin env name (tys : ty list) (vals : value list) loc : value * value list =
  let pure v = (v, vals) in
  let c_size t = match repr (tsub env t) with
    | TInt k -> Int64.of_int (ikind_bits k / 8)
    | TFloat -> 8L | TF32 -> 4L | TBool -> 1L
    | TNamed ("Ptr", _) -> 8L
    | t -> raise (Syntax.Unsupported (Printf.sprintf "a Ptr is read, written and moved by a number or a Ptr at a time, and this one points at %s" (show_ty t), loc)) in
  match (name, vals) with
  | _ when String.length name > 7 && String.sub name 0 7 = "extern@" ->
      let rest = String.sub name 7 (String.length name - 7) in
      let i = String.index rest '@' in
      let v, vals' = extern_emul env (String.sub rest (i + 1) (String.length rest - i - 1)) vals loc in
      (* as the declaration has what C returned *)
      ((match tys, v with
        | [ t ], VInt n when repr (tsub env t) = TBool -> VBool (n <> 0L)
        | _ -> v), vals')
  | "to_cstr@Str", [ VStr s ] ->
      if String.contains s '\000' then trap "C string" loc "text with a NUL character in it cannot be passed to C as a string";
      pure (VStruct [| VStr (s ^ "\000") |])
  | "to_str@Ptr", [ VStruct [| VInt a |] ] ->
      if a = 0L then trap "null pointer" loc "to_str of a null pointer";
      let b = Buffer.create 16 in
      let rec go a = match Hashtbl.find_opt c_mem a with
        | Some (VInt 0L) | None -> ()
        | Some (VInt c) -> Buffer.add_char b (Char.chr (Int64.to_int c land 255)); go (Int64.add a 1L)
        | Some _ -> () in
      go a;
      pure (VStr (Buffer.contents b))
  | "read@Ptr", [ VStruct [| VInt a |] ] ->
      if a = 0L then trap "null pointer" loc "read of a null pointer";
      ignore (c_size (List.hd tys));
      pure (match Hashtbl.find_opt c_mem a with
          | Some v -> v
          | None -> (match repr (tsub env (List.hd tys)) with TFloat | TF32 -> VFloat 0.0 | TBool -> VBool false | TNamed ("Ptr", _) -> c_ptr 0L | _ -> VInt 0L))
  | "write@Ptr", [ VStruct [| VInt a |]; v ] ->
      if a = 0L then trap "null pointer" loc "write to a null pointer";
      ignore (c_size (List.hd tys));
      Hashtbl.replace c_mem a v;
      pure VUnit
  | "offset@Ptr", [ VStruct [| VInt a |]; VInt n ] -> pure (c_ptr (Int64.add a (Int64.mul n (c_size (List.hd tys)))))
  | "assert_snapshot_text@Str", [ VStr s ] -> !snapshot s loc; pure VUnit
  | "print@Str", [ VStr s ] -> Buffer.add_string out s; Buffer.add_char out '\n';
      if Buffer.length out > 60000 then flush_out ();
      pure VUnit
  | "write@Str", [ VStr s ] -> Buffer.add_string out s;
      if Buffer.length out > 60000 then flush_out ();
      pure VUnit
  | "read_line@", [] -> (
      flush_out ();
      match In_channel.input_line stdin with
      | Some l -> pure (VVariant (1, [| VStr (sanitize_utf8 l) |]))
      | None -> pure (VVariant (0, [||])))
  | "read_all@", [] ->
      flush_out ();
      (match In_channel.input_all stdin with
       | input -> pure (VStr (sanitize_utf8 input))
       | exception Sys_error _ -> trap "input error" loc "could not read stdin")
  (* the reference interpreter has no counters: a measure block runs once *)
  | "bench_end@Str", _ -> pure VUnit
  | "bench_begin@Str", _ -> bench_turn := false; pure VUnit
  | "bench_running@", [] -> bench_turn := not !bench_turn; pure (VBool !bench_turn)
  | "clock_ns@", [] -> pure (VInt (Int64.of_float (Unix.gettimeofday () *. 1e9)))
  | ("sys_read_file@Str" | "sys_write_file@Str" | "sys_remove@Str" | "sys_make_dir@Str" | "sys_rename@Str" | "sys_list_dir@Str"), _ ->
      let fail_sys (kind, code, msg) =
        raise (Failed (TNamed ("SysError", []), VVariant (0, [| VInt (Int64.of_int kind); VInt (Int64.of_int code); VStr msg |]))) in
      let invalid r = fail_sys (6, 0, r) in
      let paths = List.filter_map (function VStr p -> Some p | _ -> None) (match name, vals with "sys_rename@Str", _ -> vals | _, v :: _ -> [ v ] | _ -> []) in
      if List.exists (fun p -> not (path_ok p)) paths then invalid "a path with a zero byte";
      flush_out ();
      (try
         match name, vals with
         | "sys_read_file@Str", [ VStr p ] ->
             if (Unix.stat p).Unix.st_kind = Unix.S_DIR then raise (Unix.Unix_error (Unix.EISDIR, "read", p));
             let text = In_channel.with_open_bin p In_channel.input_all in
             if Lexer.first_invalid_utf8 text <> None then invalid "the file is not UTF-8 text";
             pure (VStr text)
         | "sys_write_file@Str", [ VStr p; VStr text; VBool append ] ->
             let flags = Unix.[ O_WRONLY; O_CREAT; O_CLOEXEC; (if append then O_APPEND else O_TRUNC) ] in
             let fd = Unix.openfile p flags 0o666 in
             Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                 let b = Bytes.unsafe_of_string text in
                 let n = Bytes.length b in
                 let rec go o = if o < n then go (o + Unix.write fd b o (n - o)) in
                 go 0);
             pure VUnit
         | "sys_remove@Str", [ VStr p; VBool dir ] -> (if dir then Unix.rmdir p else Unix.unlink p); pure VUnit
         | "sys_make_dir@Str", [ VStr p ] -> Unix.mkdir p 0o777; pure VUnit
         | "sys_rename@Str", [ VStr a; VStr b ] -> Unix.rename a b; pure VUnit
         | "sys_list_dir@Str", [ VStr p ] ->
             let d = Unix.opendir p in
             let names = ref [] in
             Fun.protect ~finally:(fun () -> Unix.closedir d) (fun () ->
                 try
                   while true do
                     let n = Unix.readdir d in
                     if n <> "." && n <> ".." then names := sanitize_utf8 n :: !names
                   done
                 with End_of_file -> ());
             pure (VArr (Array.of_list (List.map (fun n -> VStr n) (List.sort compare !names))))
         | _ -> failwith ("bad call of " ^ name)
       with
       | Unix.Unix_error (e, _, _) -> fail_sys (sys_error e)
       | Sys_error _ -> (
           (* In_channel reports the error as text: the stat or open again, for its kind *)
           match vals with
           | VStr p :: _ -> (try Unix.close (Unix.openfile p [ Unix.O_RDONLY ] 0); fail_sys (8, 5, "Input/output error") with Unix.Unix_error (e, _, _) -> fail_sys (sys_error e))
           | _ -> fail_sys (8, 5, "Input/output error")))
  | "sys_kind_of@Str", [ VStr p ] ->
      pure (VInt (if not (path_ok p) then 0L
                  else match (Unix.stat p).Unix.st_kind with
                    | Unix.S_REG -> 1L | Unix.S_DIR -> 2L | _ -> 3L
                    | exception Unix.Unix_error _ -> 0L))
  | "args@", [] -> pure (VArr (Array.of_list (List.map (fun a -> VStr (sanitize_utf8 a)) !program_args)))
  | "env_var@Str", [ VStr n ] ->
      pure (if n = "" || not (path_ok n) || String.contains n '=' then VVariant (0, [||])
            else match Sys.getenv_opt n with Some v -> VVariant (1, [| VStr (sanitize_utf8 v) |]) | None -> VVariant (0, [||]))
  | "wall_ns@", [] -> pure (VInt (Int64.of_float (Unix.gettimeofday () *. 1e9)))
  | "sleep_ns@Int", [ VInt n ] -> flush_out (); if n > 0L then Unix.sleepf (Int64.to_float n /. 1e9); pure VUnit
  | "eprint@Str", [ VStr s ] -> flush_out (); prerr_string s; prerr_char '\n'; flush stderr; pure VUnit
  | "exit@Int", [ VInt n ] -> flush_out (); exit (Int64.to_int (Int64.logand n 255L))
  | "random_seed@", [] ->
      let ic = open_in_bin "/dev/urandom" in
      let b = Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic 8) in
      pure (VInt (String.get_int64_le b 0))
  | "rng_advance@Int", [ VInt s ] -> pure (VInt (Int64.add s 0x9E3779B97F4A7C15L))
  | "rng_output@Int", [ VInt s ] ->
      let z = Int64.mul (Int64.logxor s (Int64.shift_right_logical s 30)) 0xBF58476D1CE4E5B9L in
      let z = Int64.mul (Int64.logxor z (Int64.shift_right_logical z 27)) 0x94D049BB133111EBL in
      pure (VInt (Int64.shift_right_logical (Int64.logxor z (Int64.shift_right_logical z 31)) 1))
  | "next@Iter", [ VIter { hg = g } ] ->
      ((match gen_next g with Some v -> VVariant (1, [| v |]) | None -> VVariant (0, [||])), vals)
  | "len@Array", [ VArr a ] -> pure (VInt (Int64.of_int (Array.length a)))
  | "push@Array", [ VArr a; x ] -> (VUnit, [ VArr (Array.append a [| x |]); x ])
  | "pop@Array", [ VArr a ] ->
      let n = Array.length a in
      if n = 0 then (VVariant (0, [||]), vals) else (VVariant (1, [| a.(n - 1) |]), [ VArr (Array.sub a 0 (n - 1)) ])
  | "insert@Array", [ VArr a; VInt i; x ] ->
      let n = Array.length a in
      if Int64.compare i 0L < 0 || Int64.compare i (Int64.of_int n) > 0 then trap "index out of range" loc (Printf.sprintf "index %Ld, length %d" i n);
      let i = Int64.to_int i in
      (VUnit, [ VArr (Array.concat [ Array.sub a 0 i; [| x |]; Array.sub a i (n - i) ]); VInt (Int64.of_int i); x ])
  | "remove@Array", [ VArr a; VInt i ] ->
      let n = Array.length a in
      if Int64.compare i 0L < 0 || Int64.compare i (Int64.of_int n) >= 0 then trap "index out of range" loc (Printf.sprintf "index %Ld, length %d" i n);
      let i = Int64.to_int i in
      (a.(i), [ VArr (Array.append (Array.sub a 0 i) (Array.sub a (i + 1) (n - i - 1))); VInt (Int64.of_int i) ])
  | "clear@Array", [ VArr _ ] -> (VUnit, [ VArr [||] ])
  | "hand_over@Array", [ VArr from; VArr into; VInt cut ] ->
      let n = Array.length from and cut = Int64.to_int cut in
      if cut <= 0 || cut > n then trap "invalid argument" loc "a hand-over of more than there is";
      let moved = Array.init cut (fun i -> from.(cut - 1 - i)) in
      (VUnit, [ VArr (Array.sub from cut (n - cut)); VArr (Array.append into moved); VInt (Int64.of_int cut) ])
  | "apply_order@Array", [ VArr a; VArr order ] ->
      let n = Array.length a in
      if Array.length order <> n then trap "invalid argument" loc "an order of another length";
      let seen = Array.make n false in
      let out = Array.map (fun v -> match v with
          | VInt i when Int64.compare i 0L >= 0 && Int64.compare i (Int64.of_int n) < 0 && not seen.(Int64.to_int i) ->
              seen.(Int64.to_int i) <- true; a.(Int64.to_int i)
          | _ -> trap "invalid argument" loc "an order that is not one of the positions") order in
      (VUnit, [ VArr out; VArr order ])
  | "extend@Array", [ VArr a; VArr b ] -> (VUnit, [ VArr (Array.append a b); VArr b ])
  | "filled@Int", [ VInt n; x ] ->
      if Int64.compare n 0L < 0 then trap "index out of range" loc "negative length";
      if Int64.compare n max_alloc > 0 then too_large loc;
      pure (VArr (Array.make (Int64.to_int n) x))
  | "repeat@Array", [ x; VInt n ] ->
      if Int64.compare n 0L < 0 then trap "index out of range" loc "negative length";
      if Int64.compare n max_alloc > 0 then too_large loc;
      pure (VArr (Array.make (Int64.to_int n) x))
  (* ---- maps and sets (section 3.6): entries stay in insertion order; an entry that is put again
     keeps its place, and one that is removed and put again goes to the end ---- *)
  | "lit@Map", kvs ->
      let k = List.hd tys in
      let rec go acc = function
        | key :: v :: rest -> go (map_put env k acc key v) rest
        | _ -> acc
      in
      pure (VMap (go [||] kvs))
  | "lit@Set", ks -> let k = List.hd tys in pure (VSet (List.fold_left (fun acc x -> set_add env k acc x) [||] ks))
  | "from_pairs@Map", [ VArr ps ] ->
      let k = List.hd tys in
      pure (VMap (Array.fold_left (fun acc p -> match p with VTuple [| key; v |] -> map_put env k acc key v | _ -> acc) [||] ps))
  | "from_items@Set", [ VArr xs ] -> let k = List.hd tys in pure (VSet (Array.fold_left (fun acc x -> set_add env k acc x) [||] xs))
  | "entries@Map", [ VMap es ] -> pure (VArr (Array.map (fun (k, v) -> VTuple [| k; v |]) es))
  | "items@Set", [ VSet ks ] -> pure (VArr ks)
  | "len@Map", [ VMap es ] -> pure (VInt (Int64.of_int (Array.length es)))
  | "len@Set", [ VSet ks ] -> pure (VInt (Int64.of_int (Array.length ks)))
  | "index@Map", [ VMap es; key ] -> (
      match map_find env (List.hd tys) es key with
      | Some i -> pure (snd es.(i))
      | None -> trap "missing key" loc "the Map has no entry for this key")
  | "entry@Map", [ VMap es; key ] -> (
      match map_find env (List.hd tys) es key with
      | Some i -> pure (snd es.(i))
      | None -> trap "missing key" loc "the Map has no entry for this key")
  | "index_or@Map", [ VMap es; key; start ] -> (
      match map_find env (List.hd tys) es key with Some i -> pure (snd es.(i)) | None -> pure start)
  | "get@Map", [ VMap es; key ] -> (
      match map_find env (List.hd tys) es key with
      | Some i -> pure (VVariant (1, [| snd es.(i) |]))
      | None -> pure (VVariant (0, [||])))
  | "contains@Map", [ VMap es; key ] -> pure (VBool (map_find env (List.hd tys) es key <> None))
  | "contains@Set", [ VSet ks; key ] -> pure (VBool (set_find env (List.hd tys) ks key <> None))
  | "put@Map", [ VMap es; key; v ] -> (VUnit, [ VMap (map_put env (List.hd tys) es key v); key; v ])
  | "remove@Map", [ VMap es; key ] -> (
      match map_find env (List.hd tys) es key with
      | Some i -> (VVariant (1, [| snd es.(i) |]), [ VMap (without es i); key ])
      | None -> (VVariant (0, [||]), vals))
  | "clear@Map", [ VMap _ ] -> (VUnit, [ VMap [||] ])
  | "add@Set", [ VSet ks; key ] -> (VUnit, [ VSet (set_add env (List.hd tys) ks key); key ])
  | "remove@Set", [ VSet ks; key ] -> (
      match set_find env (List.hd tys) ks key with
      | Some i -> (VBool true, [ VSet (without ks i); key ])
      | None -> (VBool false, vals))
  | "clear@Set", [ VSet _ ] -> (VUnit, [ VSet [||] ])
  | "union@Set", [ VSet a; VSet b ] -> let k = List.hd tys in pure (VSet (Array.fold_left (fun acc x -> set_add env k acc x) a b))
  | "intersection@Set", [ VSet a; VSet b ] ->
      let k = List.hd tys in
      pure (VSet (Array.of_list (List.filter (fun x -> set_find env k b x <> None) (Array.to_list a))))
  | "difference@Set", [ VSet a; VSet b ] ->
      let k = List.hd tys in
      pure (VSet (Array.of_list (List.filter (fun x -> set_find env k b x = None) (Array.to_list a))))
  | "copy@T", [ x ] -> pure x
  | "unreachable@Str", [ VStr m ] -> trap "unreachable" loc m
  | "byte_at_or_end@Str", [ VStr s; VInt i ] ->
      if i < 0L || i >= Int64.of_int (String.length s) then pure (VInt (-1L))
      else pure (VInt (Int64.of_int (Char.code s.[Int64.to_int i])))
  | "len@Str", [ VStr s ] -> pure (VInt (Int64.of_int (String.length s)))
  | "chars@Str", [ VStr s ] -> pure (VArr (Array.of_list (List.map (fun c -> VChar c) (utf8_chars s))))
  | "split@Str", [ VStr s; VStr sep ] ->
      if sep = "" then trap "invalid argument" loc "split with an empty separator";
      let parts = ref [] and st = ref 0 and i = ref 0 in
      let n = String.length s and m = String.length sep in
      while !i <= n - m do
        if String.sub s !i m = sep then (parts := String.sub s !st (!i - !st) :: !parts; i := !i + m; st := !i)
        else incr i
      done;
      parts := String.sub s !st (n - !st) :: !parts;
      pure (VArr (Array.of_list (List.rev_map (fun p -> VStr p) !parts)))
  | "join@Array", [ VArr xs; VStr sep ] -> pure (VStr (String.concat sep (List.map as_str (Array.to_list xs))))
  | "trim@Str", [ VStr s ] -> pure (VStr (String.trim s))
  | "count_in@Str", [ VStr s; VStr sub ] ->
      let n = String.length s and m = String.length sub in
      let rec go i c = if m = 0 || i + m > n then c else if String.sub s i m = sub then go (i + m) (c + 1) else go (i + 1) c in
      pure (VInt (Int64.of_int (go 0 0)))
  | "replace_in@Str", [ VStr s; VStr from; VStr to_ ] ->
      let n = String.length s and m = String.length from in
      let b = Buffer.create n in
      let rec go i = if i >= n then () else if m > 0 && i + m <= n && String.sub s i m = from then (Buffer.add_string b to_; go (i + m)) else (Buffer.add_char b s.[i]; go (i + 1)) in
      go 0;
      pure (VStr (Buffer.contents b))
  | "to_upper@Str", [ VStr s ] -> pure (VStr (String.uppercase_ascii s))
  | "to_lower@Str", [ VStr s ] -> pure (VStr (String.lowercase_ascii s))
  | "find_or_end@Str", [ VStr s; VStr sub; VInt from ] ->
      let n = String.length s and m = String.length sub in
      if from < 0L || from > Int64.of_int n then pure (VInt (-1L))
      else begin
        let rec go i = if i > n - m then -1 else if String.sub s i m = sub then i else go (i + 1) in
        pure (VInt (Int64.of_int (go (Int64.to_int from))))
      end
  | "contains@Str", [ VStr s; VStr sub ] ->
      let n = String.length s and m = String.length sub in
      let rec go i = i <= n - m && (String.sub s i m = sub || go (i + 1)) in
      pure (VBool (go 0))
  | "starts_with@Str", [ VStr s; VStr p ] -> pure (VBool (String.starts_with ~prefix:p s))
  | "ends_with@Str", [ VStr s; VStr p ] -> pure (VBool (String.ends_with ~suffix:p s))
  | "repeat@Str", [ VStr s; VInt n ] ->
      if Int64.compare n 0L < 0 then trap "invalid argument" loc "negative repeat count";
      if n > 0L && Int64.compare (Int64.of_int (String.length s)) (Int64.div max_alloc n) > 0 then too_large loc;
      let b = Buffer.create (String.length s * Int64.to_int n) in
      for _ = 1 to Int64.to_int n do Buffer.add_string b s done;
      pure (VStr (Buffer.contents b))
  | "to_radix_in@Int", [ VInt n; VInt r ] ->
      let digits = "0123456789abcdefghijklmnopqrstuvwxyz" in
      let b = Buffer.create 24 in
      let m = ref (if n < 0L then n else Int64.neg n) in
      let ds = ref [] in
      (match () with
       | () ->
           let continue = ref true in
           while !continue do
             ds := digits.[Int64.to_int (Int64.neg (Int64.rem !m r))] :: !ds;
             m := Int64.div !m r;
             if !m = 0L then continue := false
           done);
      if n < 0L then Buffer.add_char b '-';
      List.iter (Buffer.add_char b) !ds;
      pure (VStr (Buffer.contents b))
  | "fixed_text@Int", [ VInt r; VInt d; VBool neg ] ->
      let s = Printf.sprintf "%Lu" r in
      let d = Int64.to_int d in
      let s = if String.length s <= d then String.make (d + 1 - String.length s) '0' ^ s else s in
      let k = String.length s in
      let body = if d = 0 then s else String.sub s 0 (k - d) ^ "." ^ String.sub s (k - d) d in
      pure (VStr ((if neg then "-" else "") ^ body))
  | "parse_radix_in@Str", [ VStr s; VInt radix ] -> (
      let n = String.length s in
      let neg = n > 0 && s.[0] = '-' in
      let i0 = if n > 0 && (s.[0] = '-' || s.[0] = '+') then 1 else 0 in
      let fail k = raise (Failed (TNamed ("ParseError", []), VVariant (k, [| VStr s |]))) in
      if i0 = n then fail 0;
      let m = ref 0L in
      for i = i0 to n - 1 do
        let c = s.[i] in
        let d = if c >= '0' && c <= '9' then Char.code c - 48 else if c >= 'a' && c <= 'z' then Char.code c - 87 else if c >= 'A' && c <= 'Z' then Char.code c - 55 else 99 in
        let d = Int64.of_int d in
        if d >= radix then fail 0;
        if !m < Int64.div (Int64.add Int64.min_int d) radix then fail 1;
        m := Int64.sub (Int64.mul !m radix) d
      done;
      if (not neg) && !m = Int64.min_int then fail 1;
      pure (VInt (if neg then !m else Int64.neg !m)))
  | "parse_int@Str", [ VStr s ] -> (
      match (try Values.parse_int_text s with Exit -> raise (Failed (TNamed ("ParseError", []), VVariant (1, [| VStr s |])))) with
      | Some v -> pure (VInt v)
      | None -> raise (Failed (TNamed ("ParseError", []), VVariant (0, [| VStr s |]))))
  | "parse_float@Str", [ VStr s ] -> (
      let ok = s <> "" && String.for_all (fun ch -> (ch >= '0' && ch <= '9') || ch = '.' || ch = '-' || ch = '+' || ch = 'e' || ch = 'E') s in
      match (if ok then float_of_string_opt s else None) with
      | Some f -> pure (VFloat f)
      | None -> raise (Failed (TNamed ("ParseError", []), VVariant (0, [| VStr s |]))))
  | "sqrt@Float", [ VFloat x ] -> pure (VFloat (Float.sqrt x))
  | "sin@Float", [ VFloat x ] -> pure (VFloat (Float.sin x))
  | "cos@Float", [ VFloat x ] -> pure (VFloat (Float.cos x))
  | "tan@Float", [ VFloat x ] -> pure (VFloat (Float.tan x))
  | "exp@Float", [ VFloat x ] -> pure (VFloat (Float.exp x))
  | "log@Float", [ VFloat x ] -> pure (VFloat (Float.log x))
  | "pow@Float", [ VFloat x; VFloat y ] -> pure (VFloat (Float.pow x y))
  | "floor@Float", [ VFloat x ] -> pure (VFloat (Float.floor x))
  | "ceil@Float", [ VFloat x ] -> pure (VFloat (Float.ceil x))
  | "abs@Float", [ VFloat x ] -> pure (VFloat (Float.abs x))
  | "abs@Int", [ VInt x ] -> if x = Int64.min_int then overflow loc; pure (VInt (Int64.abs x))
  | _ -> failwith ("interp: built-in " ^ name ^ " is not implemented")
