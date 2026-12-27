(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Escape analysis (section 10.1), the part of it that closures need.

   For each function, which of its parameters stay: a parameter stays when nothing the function
   does with it can make it outlive the call. A caller that passes a closure literal to such a
   parameter builds the closure in its own stack frame (section 10.2), with no allocation.

   The summary is conservative. A parameter of function type, passed read-only, stays when
   every use of it in the body is one of
     - calling it;
     - passing it, read-only, to a parameter of a named function that itself stays.
   A parameter that is a trait value (`any Trait`) stays on the same terms, where calling it is
   calling one of its methods with it as the receiver, read-only: the method is handed what is in
   the box, never the box.
   Anything else makes it escape: returning it, storing it, binding it to another name,
   capturing it in a closure, passing it to a function value, a trait method or a built-in, or
   handing it over with take. The parameters of a function that yields all escape: they live in
   its frame, which outlives the call that made it.

   Summaries depend on each other through calls, recursive ones among them, so they start out as
   "stays" and are taken down until nothing changes. *)

open Syntax
open Types

let summaries : (string, bool array) Hashtbl.t = Hashtbl.create 64

(* does parameter [i] of the function named [f] stay? *)
let stays (f : string) (i : int) : bool =
  match Hashtbl.find_opt summaries f with
  | Some a -> i < Array.length a && a.(i)
  | None -> false

(* the impls of each trait of the program, as the functions that are its methods *)
let impls_of : (string, (string * string) list list) Hashtbl.t = Hashtbl.create 16

exception Escapes of int * loc   (* the vid of a tracked parameter that was seen to escape, and where *)

(* The traits of the program being compiled, for the parameters their methods declare local
   (section 10.5): a promise in a signature, which a caller relies on without the body. *)
let traits : (string, trait_info) Hashtbl.t ref = ref (Hashtbl.create 1)

let declared_local (sg : fsig) (i : int) : bool = match List.nth_opt sg.slocal i with Some b -> b | None -> false

(* does the trait's method declare its parameter [i] local? *)
let trait_local (tr : string) (m : string) (i : int) : bool =
  match Hashtbl.find_opt !traits tr with
  | Some info -> (match List.assoc_opt m info.trmethods_ with Some sg -> declared_local sg i | None -> false)
  | None -> false

(* Does parameter [i] of the trait's method stay, whichever impl runs? It does when the method
   declares it local, and also when the parameter stays in every impl there is: the compiler sees
   the whole program, so it can look at each of them. The traits of the prelude are left to what
   they declare, since the backends implement them for the built-in types with no function to
   look at. *)
let trait_stays (tr : string) (m : string) (i : int) : bool =
  trait_local tr m i
  || (match Hashtbl.find_opt !traits tr, Hashtbl.find_opt impls_of tr with
      | Some info, Some (_ :: _ as impls) when info.trmodule <> "core" ->
          List.for_all (fun methods -> match List.assoc_opt m methods with Some g -> stays g i | None -> false) impls
      | _ -> false)

(* A value of this type holds nothing that is counted: dropping it releases nothing but itself.
   An array of such elements can be placed in a frame (section 10.2) with nothing to release
   inside it, and what is read out of it is a plain value, which cannot keep the array. *)
let decls : (string, tdecl) Hashtbl.t ref = ref (Hashtbl.create 1)

let count_free (t : ty) : bool =
  (* a struct is held by value, so one whose fields hold nothing counted holds nothing counted
     (a struct cannot hold itself by value, section 3.3; the depth only bounds a generic one) *)
  let rec go depth t =
    match repr t with
    | TInt _ | TFloat | TF32 | TBool | TChar | TUnit | TNever | TDur | TBytes -> true
    | TTuple ts -> List.for_all (go depth) ts
    | TNamed (n, args) when depth < 64 -> (
        match Hashtbl.find_opt !decls n with
        | Some ({ dbody = DStruct fs; _ } as d) when List.length d.dparams = List.length args ->
            let s = List.combine d.dparams args in
            List.for_all (fun (f : field_info) -> go (depth + 1) (if s = [] then f.fty else subst s f.fty)) fs
        | Some ({ dbody = DAlias a; _ } as d) when List.length d.dparams = List.length args ->
            go (depth + 1) (subst (List.combine d.dparams args) a)
        | _ -> false)
    | _ -> false in
  go 0 t

let is_array (t : ty) = match repr t with TArray _ -> true | _ -> false

(* A value that holds no function and no trait value, so nothing that could write a variable of
   the caller: numbers, strings, and arrays of them. A call that is lent only such values, and
   whose function has no other way out, can keep an array it is lent only through its result, and
   a result that holds no array cannot hold that one. There is no other place a call can leave a
   value in: what a function writes is its mut parameters', and a value sent elsewhere goes
   through a channel (milestone 6). *)
let rec inert (t : ty) : bool =
  match repr t with
  | TStr -> true
  | TArray et -> inert et
  | t -> count_free t

let cannot_hold_array (t : ty) = count_free t || repr t = TStr

(* a named function, a built-in, or a trait's method: not a closure, which may write what it captured *)
let callee_inert = function CFn _ | CBuiltin _ | CTrait _ -> true | CClosure _ -> false

(* the program's functions and type declarations, for what a callee can fail with *)
let fns : (string, tfn) Hashtbl.t ref = ref (Hashtbl.create 1)

(* Can a value of the type hold an array? A type parameter, a function and a trait value can,
   and so can a type that is not known here. Each instance of a generic type is looked at on its
   own (Box[Int] holds none, Box[Array[Int]] does); one reached again inside itself adds nothing
   to what its first visit finds, and one nested past any depth a program writes counts as
   holding one, so that a type that grows its arguments as it recurses is not followed forever. *)
let may_hold_array (t : ty) : bool =
  let seen = Hashtbl.create 8 in
  let rec go depth t =
    let go = go (depth + 1) in
    match repr t with
    | TArray _ | TParam _ | TVar _ | TFn _ | TAny _ -> true
    | TTuple ts | TErr ts -> List.exists go ts
    | TNamed (n, args) as t ->
        let key = show_ty t in
        if depth > 64 then true
        else if Hashtbl.mem seen key then false
        else begin
          Hashtbl.replace seen key ();
          match Hashtbl.find_opt !decls n with
          | None -> true
          | Some d ->
              let s = if List.length d.dparams = List.length args then List.combine d.dparams args else [] in
              let go_f (f : field_info) = go (if s = [] then f.fty else subst s f.fty) in
              (match d.dbody with
               | DStruct fs -> List.exists go_f fs
               | DData vs -> List.exists (fun (v : variant_info) -> List.exists go_f v.vfields) vs
               | DAlias t -> go (subst s t)
               | DBuiltin -> List.exists go args)
        end
    | _ -> false in
  go 0 t

(* Can the error a call fails with hold an array? A value lent to the callee can leave in it,
   past the call (an error is a second way out besides the result). *)
let errs_may_hold (e : eff) = e.poly || List.exists may_hold_array e.errs

let callee_errs_inert = function
  | CFn (g, _) -> (match Hashtbl.find_opt !fns g with Some f -> not (errs_may_hold f.fsig.seff) | None -> false)
  | CBuiltin _ -> true
  | CTrait (tr, _, m, _, _) ->
      (match Hashtbl.find_opt !traits tr with
       | Some info -> (match List.assoc_opt m info.trmethods_ with Some sg -> not (errs_may_hold sg.seff) | None -> false)
       | None -> false)
      && List.for_all
           (fun methods -> match List.assoc_opt m methods with
              | Some g -> (match Hashtbl.find_opt !fns g with Some f -> not (errs_may_hold f.fsig.seff) | None -> false)
              | None -> true)
           (match Hashtbl.find_opt impls_of tr with Some l -> l | None -> [])
  | CClosure _ -> false

(* Walks [e]. [tracked v] says whether v is a value whose uses are being judged; a use that
   is not one of those allowed raises. Besides the uses of a function or a trait value above,
   an array may have an element read, be looped over, be sliced (a slice is a copy), be compared,
   and be lent to a built-in that is lent everything it is given and gives back a value that
   holds nothing counted, such as its length: none of these can keep it. *)
(* A name bound by a pattern of a match on a variable is a part of that variable's value: it is
   tracked when the variable is, and its escape is the variable's. By the vid of the part. *)
let parts_of : (int, var) Hashtbl.t = Hashtbl.create 64
let rec root (v : var) = match Hashtbl.find_opt parts_of v.vid with Some p -> root p | None -> v

let is_data (t : ty) = match repr t with TNamed _ -> true | _ -> false

let rec pat_vars (p : tpat) : var list =
  match p with
  | TPVar v -> [ v ]
  | TPWild | TPLit _ -> []
  | TPVariant (_, _, _, ps) | TPStruct (_, _, ps) | TPTuple ps | TPArray (ps, _) -> List.concat_map pat_vars ps
  | TPErrType (_, p) -> pat_vars p

(* the variables that may be arrays that grow on the value stack (below), whose pushes [walk] allows *)
let growing : (int, unit) Hashtbl.t = Hashtbl.create 16

(* the variables that may hold data built in the function's own body on the value stack (below),
   whose assignments [walk] allows: by the vid *)
let rebuilding : (int, unit) Hashtbl.t = Hashtbl.create 16

(* the variable a place is in: an element, a field or a part of a tuple of it, at any depth *)
let rec place_root (e : texpr) : var option =
  match e.e with
  | XVar v -> Some v
  | XIndex (a, _) | XField (a, _, _) | XTupleGet (a, _) -> place_root a
  | _ -> None

let rec walk tracked (e : texpr) : unit =
  let tracked v = tracked (root v) in
  let w = walk tracked in
  let lent (x : texpr) = match x.e with XVar v when tracked v && (is_array v.vty || repr v.vty = TStr) -> () | _ -> w x in
  match e.e with
  | XVar v -> if tracked v then raise (Escapes ((root v).vid, e.l))
  (* taking a value apart keeps nothing of it: what the arms bind is part of it, and judged so *)
  | XMatch ({ e = XVar s; _ }, arms) when is_data s.vty ->
      List.iter (fun (a : tarm) ->
          List.iter (fun (p : var) -> if not (count_free p.vty) && not p.vmut && not p.vcell then Hashtbl.replace parts_of p.vid s) (pat_vars a.pat);
          Option.iter w a.guard; w a.body) arms
  | XIndex (a, i) when is_array a.ty -> lent a; w i
  (* a push onto an array that grows on the value stack, of an element that holds nothing counted *)
  | XCall (CBuiltin ("push@Array", _), [ { a = { e = XVar v; _ }; amode = MMut; _ }; x ], _)
    when tracked v && Hashtbl.mem growing (root v).vid -> w x.a
  | XSlice (a, lo, hi) when is_array a.ty -> lent a; w lo; w hi
  | XBin (_, a, b) when count_free e.ty -> lent a; lent b
  | XCall (callee, targs, _) when callee_inert callee && cannot_hold_array e.ty && callee_errs_inert callee && List.for_all (fun (ta : targ) -> ta.amode = MBorrow && inert ta.a.ty) targs ->
      List.iter (fun (ta : targ) -> lent ta.a) targs
  | XLit _ | XFnRef _ | XNone -> ()
  | XFStr es -> List.iter lent es      (* the parts are copied into the new string *)
  | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
  | XCall (callee, targs, _) ->
      (match callee with
       | CClosure { e = XVar _; _ } -> ()             (* calling it *)
       | CClosure c -> w c
       | CFn _ | CBuiltin _ | CTrait _ -> ());
      List.iteri
        (fun i (ta : targ) ->
          match callee, ta.amode, ta.a.e with
          | CFn (g, _), MBorrow, XVar v when tracked v && stays g i -> ()
          (* the receiver of a method of a trait value *)
          | CTrait (_, _, _, self, _), MBorrow, XVar v
            when i = 0 && tracked v && (match repr self, repr v.vty with TAny _, TAny _ -> true | _ -> false) -> ()
          (* a parameter that the trait's method declares local, or that stays in every impl *)
          | CTrait (tr, _, m, _, _), MBorrow, XVar v when tracked v && trait_stays tr m i -> ()
          (* a place inside it handed over to be written (`f(mut xs[i])`, `xs[i].bump()`) writes
             it, as an assignment to the place does: the write first makes the array its own,
             which an array that is not counted cannot be *)
          | _, (MMut | MTake), _ when (match place_root ta.a with Some v -> tracked v | None -> false) ->
              let v = Option.get (place_root ta.a) in
              raise (Escapes ((root v).vid, ta.a.l))
          | _ -> w ta.a)
        targs
  | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
  | XIndex (a, b) | XBin (_, a, b) -> w a; w b
  | XSlice (a, b, c) | XIf (a, b, c) -> w a; w b; w c
  | XBlock (ss, r) -> List.iter (stmt tracked) ss; w r
  | XMatch (s, arms) -> w s; List.iter (fun (a : tarm) -> Option.iter w a.guard; w a.body) arms
  | XLambda lam -> lambda tracked e.l lam
  | XComp (body, comps) ->
      w body;
      List.iter (fun (c : tcomp) -> iter tracked c.csrc; Option.iter w c.ccond) comps

and lambda tracked l (lam : lambda) =
  (* a closure that captures it may itself outlive the call *)
  List.iter (fun (v : var) -> if tracked (root v) then raise (Escapes ((root v).vid, l))) lam.lcaps;
  walk tracked lam.lbody

and iter tracked = function
  | IRange (a, b) -> walk tracked a; walk tracked b
  | IArray ({ e = XVar v; _ }, m) when m <> MMut && tracked (root v) && is_array v.vty -> ()
  | IArray (a, _) -> walk tracked a

and stmt tracked (s : tstmt) : unit =
  let w = walk tracked in
  match s.st with
  | SLet (_, e) | SVar (_, e) | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> w e
  (* a new value for data built on the value stack, which may hold the old one *)
  | SAssign (p, e) when p.path = [] && p.via = None && Hashtbl.mem rebuilding p.root.vid && tracked p.root ->
      rebuilt tracked p.root e
  | SAssign (p, e) ->
      if tracked (root p.root) then raise (Escapes ((root p.root).vid, s.sl));
      Option.iter w p.via;
      List.iter (function PIndex i -> w i | PField _ | PTupleIx _ -> ()) p.path;
      w e
  | SBreak | SContinue -> ()
  | SWhile (c, b) -> w c; w b
  | SFor (_, it, b) -> iter tracked it; w b
  | SLocalFn (_, lam) -> lambda tracked s.sl lam

(* [e], given to [v] when [v] holds data built on the value stack: what it builds goes there too,
   so the old value of [v] may be a field of it, at any depth of what it builds; every other use
   of [v] in it is judged as usual *)
and rebuilt tracked (v : var) (e : texpr) : unit =
  let w = walk tracked in
  let mine (x : texpr) = match x.e with XVar u -> u.vid = v.vid | _ -> false in
  match e.e with
  | XVariant (_, _, _, es) -> List.iter (fun (x : texpr) -> if not (mine x) then rebuilt tracked v x) es
  | XIf (c, a, b) -> w c; rebuilt tracked v a; rebuilt tracked v b
  | XMatch (sc, arms) ->
      (* the scrutinee and the guards as a match is judged, the arms' results as built here *)
      w { e with e = XMatch (sc, List.map (fun (a : tarm) -> { a with body = { a.body with e = XNone } }) arms) };
      List.iter (fun (a : tarm) -> rebuilt tracked v a.body) arms
  | XBlock (ss, r) -> List.iter (stmt tracked) ss; rebuilt tracked v r
  | _ -> w e

let eligible (f : tfn) : bool array =
  let yields = List.mem "yield" f.fsig.smods in
  Array.of_list
    (List.map2
       (fun (m, _, _, _) (v : var) -> (not yields) && m = MBorrow && (match repr v.vty with TFn _ | TAny _ | TArray _ | TStr | TNamed _ -> true | _ -> false))
       f.fsig.sparams f.fparams)

let compute (prog : tprog) : unit =
  Hashtbl.reset summaries;
  traits := prog.traits;
  fns := prog.fns;
  decls := prog.decls;
  Hashtbl.reset impls_of;
  List.iter
    (fun (im : impl_info) ->
      Hashtbl.replace impls_of im.itrait_ (im.imethods_ :: (match Hashtbl.find_opt impls_of im.itrait_ with Some l -> l | None -> [])))
    prog.impls;
  Hashtbl.iter
    (fun name (f : tfn) ->
      if List.length f.fsig.sparams = List.length f.fparams then Hashtbl.replace summaries name (eligible f))
    prog.fns;
  (* A parameter declared local is a promise: callers rely on it whatever the body does, so it is
     never taken down, and a body that breaks it is an error (E0332). The first break found in each
     function is kept; it is a real one, since the summaries it was found under only ever say
     "stays" where the final ones may not. *)
  let broken : (int, string * string * loc) Hashtbl.t = Hashtbl.create 8 in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun name (f : tfn) ->
        match Hashtbl.find_opt summaries name with
        | None -> ()
        | Some a ->
            (* one parameter is taken down at a time: the walk stops at the first it finds *)
            let again = ref true in
            while !again do
              again := false;
              let tracked (v : var) =
                let rec at i = function
                  | [] -> false
                  | (p : var) :: rest -> if p.vid = v.vid then a.(i) && not (Hashtbl.mem broken v.vid) else at (i + 1) rest in
                at 0 f.fparams in
              (try walk tracked f.fbody
               with Escapes (vid, l) ->
                 List.iteri
                   (fun i (p : var) ->
                     if p.vid = vid then begin
                       if declared_local f.fsig i then
                         Hashtbl.replace broken vid ((if f.fsig.sdisplay = "" then f.fsig.sname else f.fsig.sdisplay), p.vname, l)
                       else begin a.(i) <- false; changed := true end
                     end)
                   f.fparams;
                 again := true)
            done)
      prog.fns
  done;
  (* the first of them in the order of the source, so that the report does not depend on a table's *)
  let first = Hashtbl.fold (fun _ (fn, pn, l) acc ->
      match acc with
      | Some (_, _, (l0 : loc)) when (l0.file, l0.line, l0.col) <= (l.file, l.line, l.col) -> acc
      | _ -> Some (fn, pn, l)) broken None in
  (match first with
   | Some (fn, pn, l) ->
       raise (Syntax.Error ("E0332", l, Printf.sprintf
         "'%s' is declared local in '%s', and this may keep it past the call: a local parameter can be called, have its methods called, be read from (an element, a slice, a loop, a comparison, a match that takes it apart), or be passed to a parameter that is local or that the compiler can see stays; it cannot be returned, stored, bound to another name, captured, or handed over, and neither can a part of it" pn fn))
   | None -> ());
  (* what a trait's method promises, each impl of it must promise too: a call through the trait
     relies on it without knowing which impl runs *)
  List.iter
    (fun (im : impl_info) ->
      match Hashtbl.find_opt prog.traits im.itrait_ with
      | None -> ()
      | Some info ->
          List.iter
            (fun (m, g) ->
              match List.assoc_opt m info.trmethods_, Hashtbl.find_opt prog.fns g with
              | Some tsg, Some (f : tfn) ->
                  List.iteri
                    (fun i is_local ->
                      if is_local && not (declared_local f.fsig i) then
                        raise (Syntax.Error ("E0332", f.fsig.sloc, Printf.sprintf
                          "the trait '%s' declares parameter %d of '%s' local, and this impl does not: write 'local' before its type here too" im.itrait_ (i + 1) m)))
                    tsg.slocal
              | _ -> ())
            im.imethods_)
    prog.impls

(* ---------- closures with a name, and the cells they share ---------- *)

(* A closure bound by let, or a local function, stays when every use of its name is one of the
   two above. It is then built in the frame of the block that declares it. *)
let named : (int, unit) Hashtbl.t = Hashtbl.create 64

(* the closures that cannot outlive the statement or the block they are written in, by name *)
let short_lived : (string, unit) Hashtbl.t = Hashtbl.create 64

(* A variable shared with closures through a cell (section 13.3) keeps its cell in the frame when
   none of the closures that capture it can outlive the block. *)
let captured : (int, bool) Hashtbl.t = Hashtbl.create 64   (* true while every capture seen stays *)

let named_stays (v : var) = Hashtbl.mem named v.vid
let cell_stays (v : var) = match Hashtbl.find_opt captured v.vid with Some b -> b | None -> false

(* every statement and expression under [e], lambdas' bodies among them *)
let rec each_expr (fs : tstmt -> unit) (fe : texpr -> unit) (e : texpr) : unit =
  let w = each_expr fs fe in
  fe e;
  match e.e with
  | XVar _ | XLit _ | XFnRef _ | XNone -> ()
  | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
  | XCall (callee, targs, _) ->
      (match callee with CClosure c -> w c | CFn _ | CBuiltin _ | CTrait _ -> ());
      List.iter (fun (ta : targ) -> w ta.a) targs
  | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
  | XIndex (a, b) | XBin (_, a, b) -> w a; w b
  | XSlice (a, b, c) | XIf (a, b, c) -> w a; w b; w c
  | XBlock (ss, r) -> List.iter (each_stmt fs fe) ss; w r
  | XMatch (s, arms) -> w s; List.iter (fun (a : tarm) -> Option.iter w a.guard; w a.body) arms
  | XLambda lam -> w lam.lbody
  | XComp (body, comps) ->
      w body;
      List.iter (fun (c : tcomp) -> each_iter fs fe c.csrc; Option.iter w c.ccond) comps

and each_iter fs fe = function
  | IRange (a, b) -> each_expr fs fe a; each_expr fs fe b
  | IArray (a, _) -> each_expr fs fe a

and each_stmt fs fe (s : tstmt) : unit =
  let w = each_expr fs fe in
  fs s;
  match s.st with
  | SLet (_, e) | SVar (_, e) | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> w e
  | SAssign (p, e) ->
      Option.iter w p.via;
      List.iter (function PIndex i -> w i | PField _ | PTupleIx _ -> ()) p.path;
      w e
  | SBreak | SContinue -> ()
  | SWhile (c, b) -> w c; w b
  | SFor (_, it, b) -> each_iter fs fe it; w b
  | SLocalFn (_, lam) -> w lam.lbody

let compute_named (body : texpr) : unit =
  (* the candidates *)
  let found = ref [] in
  each_expr
    (fun s ->
      match s.st with
      | SLet (TPVar v, { e = XLambda lam; _ }) when not v.vmut && not v.vcell -> found := (v, lam) :: !found
      | SLocalFn (v, lam) when not v.vcell -> found := (v, lam) :: !found
      | _ -> ())
    (fun _ -> ()) body;
  let live = Hashtbl.create 8 in
  List.iter (fun ((v : var), _) -> Hashtbl.replace live v.vid ()) !found;
  let again = ref true in
  while !again do
    again := false;
    (try walk (fun v -> Hashtbl.mem live v.vid) body
     with Escapes (vid, _) -> Hashtbl.remove live vid; again := true)
  done;
  List.iter
    (fun ((v : var), (lam : lambda)) ->
      if Hashtbl.mem live v.vid then begin
        Hashtbl.replace named v.vid ();
        Hashtbl.replace short_lived lam.lname ()
      end)
    !found

let compute_cells (body : texpr) : unit =
  (* closures written as an argument for a parameter that stays *)
  each_expr (fun _ -> ())
    (fun e ->
      match e.e with
      | XCall (CFn (g, _), targs, _) ->
          List.iteri
            (fun i (ta : targ) ->
              match ta.amode, ta.a.e with
              | MBorrow, XLambda lam when stays g i -> Hashtbl.replace short_lived lam.lname ()
              | _ -> ())
            targs
      | XCall (CTrait (tr, _, m, _, _), targs, _) ->
          List.iteri
            (fun i (ta : targ) ->
              match ta.amode, ta.a.e with
              | MBorrow, XLambda lam when trait_stays tr m i -> Hashtbl.replace short_lived lam.lname ()
              | _ -> ())
            targs
      | _ -> ())
    body;
  let capture (lam : lambda) =
    let short = Hashtbl.mem short_lived lam.lname in
    List.iter
      (fun (v : var) ->
        let so_far = match Hashtbl.find_opt captured v.vid with Some b -> b | None -> true in
        Hashtbl.replace captured v.vid (so_far && short))
      lam.lcaps in
  each_expr
    (fun s -> match s.st with SLocalFn (_, lam) -> capture lam | _ -> ())
    (fun e -> match e.e with XLambda lam -> capture lam | _ -> ())
    body

let compute_locals (prog : tprog) : unit =
  Hashtbl.reset named;
  Hashtbl.reset short_lived;
  Hashtbl.reset captured;
  let bodies =
    Hashtbl.fold (fun _ (f : tfn) acc -> f.fbody :: acc) prog.fns []
    @ List.concat_map (fun (_, body, _, _, where) -> body :: Option.to_list where) prog.tests in
  List.iter compute_named bodies;
  List.iter compute_cells bodies

(* ---------- small functions that are handed a closure ---------- *)

(* A small function with a function parameter that stays is written into its callers: the C
   compiler then sees which closure it is calling, where the caller wrote one, and calls it
   directly. Only a function that cannot reach itself by calls is marked. *)
let inlined : (string, unit) Hashtbl.t = Hashtbl.create 64

let small_enough = 48   (* nodes of the typed tree *)
let tiny_enough = 12

let inline_hint (f : string) = Hashtbl.mem inlined f

let compute_inlined (prog : tprog) : unit =
  Hashtbl.reset inlined;
  (* for each function: the functions it calls by name, and whether it calls a trait method *)
  let calls = Hashtbl.create 64 in
  Hashtbl.iter
    (fun name (f : tfn) ->
      let out = ref [] and unknown = ref false and size = ref 0 in
      each_expr (fun _ -> incr size)
        (fun e ->
          incr size;
          match e.e with
          | XCall (CFn (g, _), _, _) -> out := g :: !out
          | XCall (CTrait _, _, _) -> unknown := true
          | XFnRef (g, _) -> out := g :: !out
          | _ -> ())
        f.fbody;
      Hashtbl.replace calls name (!out, !unknown, !size))
    prog.fns;
  Hashtbl.iter
    (fun name (f : tfn) ->
      match Hashtbl.find_opt summaries name, Hashtbl.find_opt calls name with
      | Some a, Some (_, _, size)
        when List.exists2 (fun b (v : var) -> b && (match repr v.vty with TFn _ | TAny _ -> true | _ -> false)) (Array.to_list a) f.fparams
             && size <= small_enough && f.fsig.smods = [] ->
          let seen = Hashtbl.create 16 in
          let ok = ref true in
          let rec go g =
            if !ok && not (Hashtbl.mem seen g) then begin
              Hashtbl.replace seen g ();
              match Hashtbl.find_opt calls g with
              | Some (out, unknown, _) ->
                  if unknown then ok := false
                  else List.iter (fun h -> if h = name then ok := false else go h) out
              | None -> ok := false
            end in
          (match Hashtbl.find_opt calls name with
           | Some (out, unknown, _) -> if unknown then ok := false else List.iter (fun h -> if h = name then ok := false else go h) out
           | None -> ok := false);
          if !ok then Hashtbl.replace inlined name ()
      | _ -> (
          (* A one-line wrapper of the prelude, which calls no function of the program, only what
             is built in: always cheaper written in than called, and a C compiler that sees it
             called from main, which runs once, would leave it a call. *)
          match Hashtbl.find_opt calls name with
          | Some ([], false, size) when f.fsig.smodule = "core" && size <= tiny_enough && f.fsig.smods = [] ->
              Hashtbl.replace inlined name ()
          | _ -> ()))
    prog.fns

(* ---------- arrays that stay ---------- *)

(* An array literal of elements that hold nothing counted, bound by let to a name whose every use
   is one of those [walk] allows, is built in the frame of its block (section 10.2): it is not
   allocated, not counted and not released. So is one written as an argument for a parameter that
   stays. Only literals small enough for a frame are taken. A comprehension bound the same way,
   whose size is known only as it runs, is built on the value stack of the runtime instead, and
   the end of its scope takes the space back. Neither is done in a function that yields, whose
   locals may live in a frame on the heap and outlive a scope that is left at a yield. *)
let stack_arrays : (int, unit) Hashtbl.t = Hashtbl.create 64      (* by the vid of the name *)
let stack_literals : (string * int * int, unit) Hashtbl.t = Hashtbl.create 64   (* by where the literal starts *)

let max_frame_bytes = 4096

(* an upper bound on the bytes a count-free value takes in C (a field or a part takes at least 8,
   at most 16 with its padding), so that a literal of large structs is not taken for a small one *)
let rec bytes_of (t : ty) : int =
  match repr t with
  | TTuple ts -> List.fold_left (fun a t -> a + max 16 (bytes_of t)) 0 ts
  | TNamed (n, args) -> (
      match Hashtbl.find_opt !decls n with
      | Some ({ dbody = DStruct fs; _ } as d) when List.length d.dparams = List.length args ->
          let s = List.combine d.dparams args in
          List.fold_left (fun a (f : field_info) -> a + max 16 (bytes_of (if s = [] then f.fty else subst s f.fty))) 16 fs
      | Some ({ dbody = DAlias a; _ } as d) when List.length d.dparams = List.length args ->
          bytes_of (subst (List.combine d.dparams args) a)
      | _ -> max_frame_bytes)
  | _ -> 16

let small_literal (e : texpr) =
  match e.e, repr e.ty with
  | XArray es, TArray et ->
      count_free et && es <> [] && (let n = List.length es in n <= max_frame_bytes / 16 && 32 + n * bytes_of et <= max_frame_bytes)
  | _ -> false

let array_stays (v : var) = Hashtbl.mem stack_arrays v.vid

(* A string joined from parts (an f-string, or `a + b`), bound by let to a name whose every use is
   one of those [walk] allows, is joined on the value stack and is a view: the end of the scope
   takes the space back. A view that is kept after all is copied where it is kept, so this is only
   ever a question of speed. *)
let stack_strings : (int, unit) Hashtbl.t = Hashtbl.create 64
let string_stays (v : var) = Hashtbl.mem stack_strings v.vid

let joined_string (e : texpr) =
  match e.e, repr e.ty with
  | XFStr (_ :: _ :: _), TStr -> true
  | XBin (Add, _, _), TStr -> true
  | _ -> false
let literal_stays (e : texpr) = Hashtbl.mem stack_literals (e.l.file, e.l.line, e.l.col)

(* ---------- allocator passing (section 10.4) ---------- *)

(* A builder is a function whose every result is made fresh: a constructor whose fields hold
   nothing counted or are made fresh too, or a call of a builder. Nothing the builder was given,
   and nothing that lives on after it, can be inside such a result. A caller whose binding of a
   builder's result stays calls a second copy of it, `name__in`, which makes the result in a region
   of the value stack (section 10.3) that the caller's scope takes back whole: no count, no free,
   one bump of a pointer for each cell. By the name of the function. *)
let builders : (string, unit) Hashtbl.t = Hashtbl.create 16

(* where, inside a builder, a cell of the result is made or a builder is called for a part of it;
   by where it starts, and whether it is a call *)
let region_sites : (string * int * int * bool, unit) Hashtbl.t = Hashtbl.create 64

(* a let whose name is given a builder's result and stays: by the vid of the name *)
let region_lets : (int, unit) Hashtbl.t = Hashtbl.create 16

let is_builder (g : string) = Hashtbl.mem builders g
let region_site (e : texpr) = Hashtbl.mem region_sites (e.l.file, e.l.line, e.l.col, (match e.e with XCall _ -> true | _ -> false))
let region_let (v : var) = Hashtbl.mem region_lets v.vid

let builder_call (e : texpr) =
  match e.e with XCall (CFn (g, []), _, []) -> is_builder g | _ -> false

let rec fresh (e : texpr) : bool =
  match e.e with
  | _ when repr e.ty = TNever -> true
  | XVariant (_, _, _, es) -> List.for_all (fun (x : texpr) -> count_free x.ty || fresh x) es
  | XCall _ -> builder_call e
  | XIf (_, a, b) -> fresh a && fresh b
  | XMatch (_, arms) -> List.for_all (fun (a : tarm) -> fresh a.body) arms
  | XBlock (_, r) -> fresh r
  | _ -> false

(* the results a function gives back from a return statement *)
let returned (body : texpr) : texpr list =
  (* a return in a closure or a local function is that closure's result, not the function's: a
     closure can be called where it was passed, under a mark of the value stack taken there *)
  let inner = ref [] in
  let of_closure b = each_expr (fun s -> match s.st with SReturn e -> inner := e :: !inner | _ -> ()) (fun _ -> ()) b in
  each_expr (fun s -> match s.st with SLocalFn (_, lam) -> of_closure lam.lbody | _ -> ())
    (fun e -> match e.e with XLambda lam -> of_closure lam.lbody | _ -> ()) body;
  let found = ref [] in
  each_expr (fun s -> match s.st with SReturn e when not (List.memq e !inner) -> found := e :: !found | _ -> ()) (fun _ -> ()) body;
  !found

let rec mark_in tbl (e : texpr) : unit =
  let key c = (e.l.file, e.l.line, e.l.col, c) in
  let mark = mark_in tbl in
  match e.e with
  | _ when repr e.ty = TNever -> ()
  | XVariant (_, _, _, es) -> Hashtbl.replace tbl (key false) (); List.iter (fun (x : texpr) -> if not (count_free x.ty) then mark x) es
  | XCall _ -> Hashtbl.replace tbl (key true) ()
  | XIf (_, a, b) -> mark a; mark b
  | XMatch (_, arms) -> List.iter (fun (a : tarm) -> mark a.body) arms
  | XBlock (_, r) -> mark r
  | _ -> ()
let mark = mark_in region_sites

let compute_builders (prog : tprog) : unit =
  Hashtbl.reset builders;
  Hashtbl.reset region_sites;
  let candidate name (f : tfn) =
    let sg = f.fsig in
    sg.stparams = [] && sg.smods = [] && sg.slend = None && sg.seff.errs = [] && is_data sg.sret
    && prog.main <> Some name
    && List.for_all (fun (m, _, t, _) -> m <> MMut && (match repr t with TFn _ -> false | _ -> true)) sg.sparams in
  Hashtbl.iter (fun name f -> if candidate name f then Hashtbl.replace builders name ()) prog.fns;
  (* a function is taken down when one of its results is not fresh, until none is *)
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun name () ->
        let f = Hashtbl.find prog.fns name in
        if not (List.for_all fresh (f.fbody :: returned f.fbody)) then begin Hashtbl.remove builders name; changed := true end)
      (Hashtbl.copy builders)
  done;
  Hashtbl.iter (fun name () -> let f = Hashtbl.find prog.fns name in List.iter mark (f.fbody :: returned f.fbody)) builders

(* A comprehension of count-free elements: what it makes is built on the value stack of the
   runtime when it stays, and the space is taken back at the end of the binding's scope. *)
let region_comp (e : texpr) =
  match e.e, repr e.ty with XComp _, TArray et -> count_free et | _ -> false

(* a var that starts as an empty array of elements that hold nothing counted (arrays that grow, below) *)
let empty_array (e : texpr) =
  match e.e, repr e.ty with XArray [], TArray et -> count_free et | _ -> false

(* ---------- data built in a function's own body (section 10.4) ---------- *)

(* What a function builds itself, with its constructors, goes on the value stack too, when the
   name it is bound to stays: a `let` of a value made fresh as a builder's result is (`fresh`
   above), and a `var` that starts as one and is only ever given others, each of which may hold
   the value the `var` had before (a tree or a list built in a loop). The scope of the name takes
   a mark before the first cell is made, and the end of the scope takes every cell back at once:
   no count, no free. A cell is never taken back while the name is in scope, so a new value that
   leaves the old one behind leaves it on the value stack until then; inside a loop, where that
   would pile up a cell or more on every turn, each new value must hold the old one (`keeps`),
   so that what the stack holds is what the heap would have held.

   Every new value is made at the top of the value stack, so the mark of the name must be the
   innermost one open where it is made, as for an array that grows (below): no assignment may
   come after a statement of a nested block that puts something on the value stack, nor be inside
   a comprehension. By the vid of the name. *)
let built_here_vars : (int, unit) Hashtbl.t = Hashtbl.create 16
let built_here (v : var) = Hashtbl.mem built_here_vars v.vid

(* The parts of [e], a value given to a name of [built_here_vars], that are built where the name's
   mark is: [e] itself and, down the way [spine] goes, what it is made of, as the very expressions
   (by physical identity, not by where they start: a constant of the module, or the default of a
   variant's field, is one expression, or many with one place, used wherever it is named, and
   only this use of it is the name's). Code generation places a cell or calls a builder's `__in`
   copy only for an expression of this list reached from the value through others of it. *)
let rec spine_nodes (e : texpr) : texpr list =
  match e.e with
  | _ when repr e.ty = TNever -> []
  | XVariant (_, _, _, es) -> e :: List.concat_map (fun (x : texpr) -> if count_free x.ty then [] else spine_nodes x) es
  | XCall _ -> [ e ]
  | XIf (_, a, b) -> e :: (spine_nodes a @ spine_nodes b)
  | XMatch (_, arms) -> e :: List.concat_map (fun (a : tarm) -> spine_nodes a.body) arms
  | XBlock (_, r) -> e :: spine_nodes r
  | _ -> []

(* whether [e] is made fresh, as [fresh] says, where [v], when given, may also be a field: its old
   value, given a new one. A block on the way must put nothing on the value stack, since its
   mark would be taken back, with what is built above it, before the value is used. *)
let rec spine (v : var option) (e : texpr) : bool =
  let mine (x : texpr) = match x.e, v with XVar u, Some v -> u.vid = v.vid | _ -> false in
  match e.e with
  | _ when repr e.ty = TNever -> true
  | XVariant (_, _, _, es) -> List.for_all (fun (x : texpr) -> count_free x.ty || mine x || spine v x) es
  | XCall _ -> builder_call e
  | XIf (_, a, b) -> spine v a && spine v b
  | XMatch (_, arms) -> List.for_all (fun (a : tarm) -> spine v a.body) arms
  | XBlock (ss, r) -> List.for_all (fun (s : tstmt) -> not (opens_vs s)) ss && spine v r
  | _ -> false

(* a statement that may put data built here on the value stack, and keep it to the end of its
   block: judged by its form alone, before the analysis says which names stay. A var given a
   builder's result is one: it is placed as data built here, not as a builder's let. *)
and opens_data (s : tstmt) =
  match s.st with
  | SLet (TPVar _, x) -> is_data x.ty && builds x && spine None x
  | SVar (_, x) -> is_data x.ty && spine None x
  | _ -> false

(* a statement that may put something on the value stack and keep it to the end of its block,
   whatever it puts there: an array or a string that stays, a builder's result, data built here.
   A block that holds one takes it back at its end, so nothing made inside the block may be kept
   past it on the value stack. *)
and opens_vs (s : tstmt) =
  match s.st with
  | SLet (TPVar _, x) -> region_comp x || joined_string x || builder_call x || opens_data s
  | SVar (_, x) -> empty_array x || opens_data s
  | _ -> false

(* whether [e] makes a cell, or calls a builder *)
and builds (e : texpr) : bool =
  match e.e with
  | XVariant (_, _, _, _ :: _) | XCall _ -> true
  | XVariant _ -> false
  | XIf (_, a, b) -> builds a || builds b
  | XMatch (_, arms) -> List.exists (fun (a : tarm) -> builds a.body) arms
  | XBlock (_, r) -> builds r
  | _ -> false

(* whether every value [e] can give holds the old value of [v] *)
let rec keeps (v : var) (e : texpr) : bool =
  match e.e with
  | _ when repr e.ty = TNever -> true
  | XVariant (_, _, _, es) ->
      List.exists (fun (x : texpr) -> (match x.e with XVar u -> u.vid = v.vid | _ -> false) || ((not (count_free x.ty)) && keeps v x)) es
  | XIf (_, a, b) -> keeps v a && keeps v b
  | XMatch (_, arms) -> List.for_all (fun (a : tarm) -> keeps v a.body) arms
  | XBlock (_, r) -> keeps v r
  | _ -> false

(* ---------- arrays that grow on the value stack ---------- *)

(* A `var` that starts as the empty array, of elements that hold nothing counted, and is then only
   pushed onto and read in the ways [walk] allows, grows on the value stack (section 10.2): its
   scope takes a mark before it is made, a push past its room moves it to twice the room at the
   top of the value stack (in place when it is already there), and the end of the scope takes all
   of it back. No allocation is freed one by one, and nothing is counted.

   A push must find the array's own mark the innermost one still open below it, or the room it
   takes at the top could be given back by another scope's mark while the array still uses it.
   So no push may be inside a block nested in the array's scope after a statement there that puts
   something on the value stack, nor inside a comprehension. What the array's own block puts on
   the value stack after it is given back when the array is, so that is no matter. A function that
   yields puts nothing on the value stack (its locals are not placed there), so a loop over one,
   whether its body is written into the function, run by a walk of it, or handed values by `next`,
   sees the mark it started with at every push; every other call takes back what it puts there
   before it returns. By the vid. *)
let grow_arrays : (int, unit) Hashtbl.t = Hashtbl.create 16
let array_grows (v : var) = Hashtbl.mem grow_arrays v.vid

(* whether every push onto [v] in [body] finds the mark of [v] the innermost one open *)
let pushes_safe ?(marks = true) (v : var) (body : texpr) : bool =
  (* [held] is true inside an expression whose other parts may already hold the array: a push
     there would change, in place, a value that an argument or an operand read before it, which
     a copy on the heap would not (section 4.4). A push must stand as a statement of its own, or
     as a branch of one, for the array to grow on the value stack. *)
  let ok = ref true in
  let rec ex opened held (e : texpr) =
    let w = ex opened true in
    match e.e with
    | XCall (CBuiltin ("push@Array", _), ({ a = { e = XVar x; _ }; _ } :: _ as targs), _) when x.vid = v.vid ->
        if (marks && opened) || held then ok := false;
        List.iter (fun (ta : targ) -> w ta.a) targs
    | XVar _ | XLit _ | XFnRef _ | XNone -> ()
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
    | XCall (callee, targs, _) ->
        (match callee with CClosure c -> w c | CFn _ | CBuiltin _ | CTrait _ -> ());
        List.iter (fun (ta : targ) -> w ta.a) targs
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
    | XIndex (a, b) | XBin (_, a, b) -> w a; w b
    | XSlice (a, b, c) -> w a; w b; w c
    | XIf (a, b, c) -> w a; ex opened held b; ex opened held c
    | XBlock (ss, r) ->
        let own = ref false and local = ref opened in
        List.iter (fun (s : tstmt) ->
            (match s.st with SVar (x, _) when x.vid = v.vid -> own := true; local := false | _ -> ());
            if opens_vs s && not !own then local := true;
            stmt !local held s) ss;
        ex !local held r
    | XMatch (s, arms) -> w s; List.iter (fun (a : tarm) -> Option.iter w a.guard; ex opened held a.body) arms
    | XLambda lam -> w lam.lbody
    | XComp (body, comps) ->
        ex true true body;
        List.iter (fun (c : tcomp) -> iter true c.csrc; Option.iter (ex true true) c.ccond) comps
  and iter opened = function
    | IRange (a, b) -> ex opened true a; ex opened true b
    | IArray (a, _) -> ex opened true a
  and stmt opened held (s : tstmt) =
    let w = ex opened true in
    match s.st with
    | SExpr e -> ex opened held e
    | SLet (_, e) | SVar (_, e) | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> w e
    | SAssign (p, e) ->
        Option.iter w p.via;
        List.iter (function PIndex i -> w i | PField _ | PTupleIx _ -> ()) p.path;
        w e
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> w c; ex opened held b
    | SFor (_, it, b) -> iter opened it; ex opened held b
    | SLocalFn (_, lam) -> w lam.lbody
  in
  ex false false body;
  !ok

(* whether every new value given to [v], data built on the value stack, is made where the mark of
   [v] is the innermost one open, and, inside a loop that [v] was declared outside of, holds the
   old value; the same walk as [pushes_safe]'s, with [looped] for the second *)
let assigns_safe ?(marks = true) (v : var) (body : texpr) : bool =
  let ok = ref true in
  let rec ex opened looped (e : texpr) =
    let w = ex opened looped in
    match e.e with
    | XVar _ | XLit _ | XFnRef _ | XNone -> ()
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
    | XCall (callee, targs, _) ->
        (match callee with CClosure c -> w c | CFn _ | CBuiltin _ | CTrait _ -> ());
        List.iter (fun (ta : targ) -> w ta.a) targs
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
    | XIndex (a, b) | XBin (_, a, b) -> w a; w b
    | XSlice (a, b, c) | XIf (a, b, c) -> w a; w b; w c
    | XBlock (ss, r) ->
        let own = ref false and local = ref opened and lp = ref looped in
        List.iter (fun (s : tstmt) ->
            (match s.st with SVar (x, _) when x.vid = v.vid -> own := true; local := false; lp := false | _ -> ());
            if opens_vs s && not !own then local := true;
            stmt !local !lp s) ss;
        ex !local !lp r
    | XMatch (sc, arms) -> w sc; List.iter (fun (a : tarm) -> Option.iter w a.guard; w a.body) arms
    | XLambda lam -> w lam.lbody
    | XComp (b, comps) ->
        ex true true b;
        List.iter (fun (c : tcomp) -> iter true true c.csrc; Option.iter (ex true true) c.ccond) comps
  and iter opened looped = function
    | IRange (a, b) -> ex opened looped a; ex opened looped b
    | IArray (a, _) -> ex opened looped a
  and stmt opened looped (s : tstmt) =
    let w = ex opened looped in
    match s.st with
    | SAssign (p, e) when p.root.vid = v.vid ->
        if (marks && opened) || (looped && not (keeps v e)) then ok := false;
        w e
    | SExpr e | SLet (_, e) | SVar (_, e) | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> w e
    | SAssign (p, e) ->
        Option.iter w p.via;
        List.iter (function PIndex i -> w i | PField _ | PTupleIx _ -> ()) p.path;
        w e
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> ex opened true c; ex opened true b
    | SFor (_, it, b) -> iter opened looped it; ex opened true b
    | SLocalFn (_, lam) -> w lam.lbody
  in
  ex false false body;
  !ok

(* the new values a body gives [v]: None when one of them is given some other way than whole *)
let assigned (v : var) (body : texpr) : texpr list option =
  let found = ref (Some []) in
  each_expr
    (fun s -> match s.st, !found with
       | SAssign (p, e), Some l when p.root.vid = v.vid -> found := if p.path = [] && p.via = None then Some (e :: l) else None
       | _ -> ())
    (fun _ -> ()) body;
  !found

(* ---------- the region of a call (section 10.3) ---------- *)

(* An array that grows, or a var of data built here, that would take a mark of its own on the value
   stack but cannot, because another scope's mark may be taken above it before it is done (a push
   or a new value after a nested block joined a string), is made in the region of the call
   instead: blocks of the function's own, not the value stack, that it gives back whole on every
   way out of it. Nothing else can be above it there, so the order of marks is no matter; what
   still is: a push must stand as a statement of its own (`held`, as on the value stack), and a
   new value given in a loop the var was declared outside of must hold the old one (`keeps`),
   or the region would grow on every turn. The region lives as long as the call, not the var's
   scope, so a var declared inside a loop is left on the heap, where each turn's would be freed;
   and so is one in a function that may call itself, directly or through others, by name, a
   trait's method or a function value ([recursive]), where each of the calls open at once would
   hold a region of its own. The code that pushes or assigns must be the
   function's own, not a closure's or the body of a loop over an iterator, which may be written
   as a function of its own; and a value given to a var there calls no builder, whose `__in` copy
   makes what it builds on the value stack. By the vid. *)
let region_vars : (int, unit) Hashtbl.t = Hashtbl.create 16
let in_region (v : var) = Hashtbl.mem region_vars v.vid

(* the functions that may call themselves, directly or through others: by a named call, a method
   of a trait (any impl of it that has the method; one that has not runs a default, which is not
   followed, so the call is taken to reach any function), or a call of a function value (which may
   be any function named as a value, or any closure or local function, which are inside the
   function that writes them). Conservative: a cycle that is not there leaves a region out. *)
let recursive : (string, unit) Hashtbl.t = Hashtbl.create 16

let compute_recursive (prog : tprog) : unit =
  Hashtbl.reset recursive;
  (* the functions a call of a function value may reach *)
  let as_values = ref [] in
  Hashtbl.iter (fun name (f : tfn) ->
      let taken = ref false in
      each_expr (fun s -> match s.st with SLocalFn _ -> taken := true | _ -> ())
        (fun e -> match e.e with
           | XFnRef (g, _) -> as_values := g :: !as_values
           | XLambda _ -> taken := true
           | _ -> ()) f.fbody;
      if !taken then as_values := name :: !as_values) prog.fns;
  let everything = Hashtbl.fold (fun name _ acc -> name :: acc) prog.fns [] in
  let callees = Hashtbl.create 64 in
  Hashtbl.iter (fun name (f : tfn) ->
      let cs = ref [] in
      each_expr (fun _ -> ()) (fun e -> match e.e with
          | XCall (CFn (g, _), _, _) -> cs := g :: !cs
          | XCall (CClosure _, _, _) -> cs := !as_values @ !cs
          | XCall (CTrait (tr, _, m, _, _), _, _) ->
              (match Hashtbl.find_opt impls_of tr with
               | Some impls ->
                   List.iter (fun methods -> match List.assoc_opt m methods with
                       | Some g -> cs := g :: !cs
                       | None -> cs := everything @ !cs) impls
               | None -> ())
          | _ -> ()) f.fbody;
      Hashtbl.replace callees name (List.sort_uniq compare !cs)) prog.fns;
  Hashtbl.iter (fun name _ ->
      let seen = Hashtbl.create 16 in
      let rec reach g =
        if g = name then raise Exit;
        if not (Hashtbl.mem seen g) then begin
          Hashtbl.replace seen g ();
          List.iter reach (match Hashtbl.find_opt callees g with Some l -> l | None -> [])
        end in
      try List.iter reach (match Hashtbl.find_opt callees name with Some l -> l | None -> [])
      with Exit -> Hashtbl.replace recursive name ()) callees

(* whether [v] is declared where a region of the call can hold it: outside every loop, closure
   and local function of the body, with every push onto it and every assignment to it in the
   function's own code, outside a closure, a local function and a loop over an iterator *)
let region_home (v : var) (body : texpr) : bool =
  let ok = ref true and declared = ref false in
  let site inner = if inner then ok := false in
  let iter_block (ss : tstmt list) =
    match ss with
    | { st = SVar (iv, _); _ } :: _ -> String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_"
    | _ -> false in
  let rec ex looped inner (e : texpr) =
    let w = ex looped inner in
    match e.e with
    | XCall (CBuiltin ("push@Array", _), ({ a = { e = XVar x; _ }; _ } :: _ as targs), _) when x.vid = v.vid ->
        site inner; List.iter (fun (ta : targ) -> w ta.a) targs
    | XVar _ | XLit _ | XFnRef _ | XNone -> ()
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
    | XCall (callee, targs, _) ->
        (match callee with CClosure c -> w c | CFn _ | CBuiltin _ | CTrait _ -> ());
        List.iter (fun (ta : targ) -> w ta.a) targs
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
    | XIndex (a, b) | XBin (_, a, b) -> w a; w b
    | XSlice (a, b, c) | XIf (a, b, c) -> w a; w b; w c
    | XBlock (ss, r) ->
        let inner = inner || iter_block ss in
        List.iter (stmt looped inner) ss; ex looped inner r
    | XMatch (sc, arms) -> w sc; List.iter (fun (a : tarm) -> Option.iter w a.guard; w a.body) arms
    | XLambda lam -> ex true true lam.lbody
    | XComp (b, comps) ->
        ex true inner b;
        List.iter (fun (c : tcomp) -> (match c.csrc with IRange (a, b) -> w a; w b | IArray (a, _) -> w a); Option.iter (ex true inner) c.ccond) comps
  and stmt looped inner (s : tstmt) =
    let w = ex looped inner in
    match s.st with
    | SVar (x, e) when x.vid = v.vid -> declared := true; if looped || inner then ok := false; w e
    | SAssign (p, e) when p.root.vid = v.vid -> site inner; w e
    | SExpr e | SLet (_, e) | SVar (_, e) | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e | SYield e | SLend e -> w e
    | SAssign (p, e) ->
        Option.iter w p.via;
        List.iter (function PIndex i -> w i | PField _ | PTupleIx _ -> ()) p.path;
        w e
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> ex true inner c; ex true inner b
    | SFor (_, it, b) -> (match it with IRange (a, c) -> w a; w c | IArray (a, _) -> w a); ex true inner b
    | SLocalFn (_, lam) -> ex true true lam.lbody
  in
  ex false false body;
  !ok && !declared

let compute_arrays_in ?(region = false) (body : texpr) : unit =
  let found = ref [] in
  (* data built here: the names, and what each is given *)
  let here = ref [] in
  each_expr
    (fun s ->
      match s.st with
      | SLet (TPVar v, x) when (small_literal x || region_comp x || joined_string x || builder_call x) && not v.vmut && not v.vcell -> found := v :: !found
      | SVar (v, x) when empty_array x && not v.vcell && not v.vcaptured -> Hashtbl.replace growing v.vid (); found := v :: !found
      | SLet (TPVar v, x) when is_data v.vty && builds x && spine None x && not v.vmut && not v.vcell -> here := (v, [ x ]) :: !here
      | SVar (v, x) when is_data v.vty && spine None x && not v.vcell && not v.vcaptured -> (
          match assigned v body with
          | Some xs when List.for_all (spine (Some v)) xs && List.exists builds (x :: xs) ->
              Hashtbl.replace rebuilding v.vid (); here := (v, x :: xs) :: !here
          | _ -> ())
      | _ -> ())
    (fun e ->
      match e.e with
      | XCall (CFn (g, _), targs, _) ->
          List.iteri (fun i (ta : targ) -> if ta.amode = MBorrow && small_literal ta.a && stays g i then
                         Hashtbl.replace stack_literals (ta.a.l.file, ta.a.l.line, ta.a.l.col) ()) targs
      | _ -> ())
    body;
  let live = Hashtbl.create 8 in
  List.iter (fun (v : var) -> Hashtbl.replace live v.vid ()) !found;
  List.iter (fun ((v : var), _) -> Hashtbl.replace live v.vid ()) !here;
  let again = ref (!found <> [] || !here <> []) in
  while !again do
    again := false;
    (try walk (fun v -> Hashtbl.mem live v.vid) body
     with Escapes (vid, _) -> Hashtbl.remove live vid; again := true)
  done;
  List.iter (fun (v : var) ->
      if Hashtbl.mem growing v.vid then begin
        if Hashtbl.mem live v.vid && pushes_safe v body then Hashtbl.replace grow_arrays v.vid ()
        else if region && Hashtbl.mem live v.vid && pushes_safe ~marks:false v body && region_home v body then
          Hashtbl.replace region_vars v.vid ()
      end
      else if Hashtbl.mem live v.vid then
        Hashtbl.replace (if repr v.vty = TStr then stack_strings else if is_data v.vty then region_lets else stack_arrays) v.vid ()) !found;
  List.iter (fun ((v : var), xs) ->
      if Hashtbl.mem live v.vid && ((not (Hashtbl.mem rebuilding v.vid)) || assigns_safe v body) then
        Hashtbl.replace built_here_vars v.vid ()
      else if region && Hashtbl.mem live v.vid && Hashtbl.mem rebuilding v.vid && assigns_safe ~marks:false v body
              && region_home v body
              && List.for_all (fun x -> List.for_all (fun (n : texpr) -> match n.e with XCall _ -> false | _ -> true) (spine_nodes x)) xs then
        Hashtbl.replace region_vars v.vid ()) !here

let compute_arrays (prog : tprog) : unit =
  Hashtbl.reset stack_arrays;
  Hashtbl.reset stack_literals;
  Hashtbl.reset stack_strings;
  Hashtbl.reset region_lets;
  Hashtbl.reset grow_arrays;
  Hashtbl.reset growing;
  Hashtbl.reset rebuilding;
  Hashtbl.reset built_here_vars;
  Hashtbl.reset region_vars;
  compute_recursive prog;
  Hashtbl.iter (fun name (f : tfn) ->
      if not (List.mem "yield" f.fsig.smods) then compute_arrays_in ~region:(not (Hashtbl.mem recursive name)) f.fbody) prog.fns;
  List.iter (fun (_, body, _, _, where) -> List.iter (fun b -> compute_arrays_in b) (body :: Option.to_list where)) prog.tests

