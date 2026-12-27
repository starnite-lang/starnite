(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Pass 4: resources, typestate and `with` (sections 6.3 to 6.5), and what is done to a checked
   program before a backend sees it.

   A value of a resource type is never copied and never let go: on every path it is consumed
   exactly once, by a `take` parameter, a `return`, a field of another value, or a pattern that
   takes it apart. This pass follows each such value through its function, in the order the
   function runs, and keeps for each variable that holds one whether it is live, and in which
   state, or consumed. It reports

     E0302  a resource used after it was consumed
     E0410  a resource that would be copied or let go silently
     E0411  a resource captured by a closure
     E0412  a resource that is not consumed on a path
     E0413  a resource in a NoAbandon state where it would be abandoned
     E0414  a call that can fail while a resource is live, outside `with`
     E0415  a resource in another state than a use needs
     E0420  a resource in different states on paths that join

   and it writes each `with` as what the backends already have: the abandon of the resource before
   every way out of the block that has not consumed it, and, where a call in the block can fail, a
   `match try` around the block that abandons and fails again. When a block consumes its resource
   on some paths only, a flag that the consuming use clears says on the way out which happened.

   Both backends then see resources as plain values. Their states are in the types only until this
   pass has run: [finish] writes every state as Unit, so a resource has one type and one layout
   whatever state it is in, and takes the effects a program declares (section 7.3) out of the
   effect lists, where the checker kept them with the errors. *)

open Syntax
open Types

let err = Syntax.error

module IM = Map.Make (Int)

type rstate =
  | Live of ty             (* held, with this type: its states as they are at this point *)
  | Moved of loc           (* consumed there *)
  | Maybe of ty * loc      (* consumed on some of the paths that reach this point: the variable of a `with` only *)

type rvar = { var : var; owned : bool; with_ : bool; at : loc; was : ty }   (* was: the type it was bound with *)

type state = rstate IM.t

type use = Consume | Borrow

(* the variable of a `with`, and what the failures that leave its block find it as: the states
   it is live in at the calls that can fail, and whether any of them comes after it was consumed *)
type winfo = { wv : var; mutable wfailed : bool; mutable wfail_tys : ty list; mutable wfail_moved : loc option }
(* takes: the loop takes the elements of an array of resources, which it must all reach *)
type linfo = { entry : state; mutable brk : state option; takes : bool }

(* a try: the state its failures find, whether it takes what an arm hands its handle, and the
   resources that the expression around it held without a name *)
type skind = KFun | KBlock | KLoop of linfo | KTry of state option ref * bool * int | KWith of winfo
type scope = { kind : skind; mutable decl : rvar list }

type env = {
  tb : Typecheck.tables;
  decls : (string, tdecl) Hashtbl.t;
  rt : Typecheck.rtab;
  fns : (string, tfn) Hashtbl.t;                   (* the functions as they were checked *)
  need_flag : (int, unit) Hashtbl.t;               (* variables of a `with` consumed on some paths only *)
  need_state : (int, unit) Hashtbl.t;              (* and those whose abandon depends on the state a failure finds them in *)
  state_ix : (int * string, int) Hashtbl.t;        (* the number that stands for each state of such a variable *)
  derived : (string, string) Hashtbl.t;            (* the derived abandon of a type, by the type *)
  mutable new_fns : (string * tfn) list;
  instances : (string, unit) Hashtbl.t;            (* generic functions followed for the resources a call gave them *)
  mutable touched : bool;                          (* the function being followed has something to rewrite *)
}

type ctx = {
  env : env;
  sub : (string * ty) list;
  mutable cur : state option;                      (* None where the code is not reached *)
  mutable scopes : scope list;
  info : (int, rvar) Hashtbl.t;
  flags : (int, var) Hashtbl.t;                    (* the flag of a variable of a with, and the variable that holds its state: by its id, and minus its id *)
  mutable pending : int;                           (* resources held by the expression being evaluated *)
  ret : ty;
  rewrite : bool;
  lent_exp : (int, ty * ty) Hashtbl.t;             (* a mut parameter: the type it has where the function fails, and where it returns *)
  yielding : bool;                                 (* inside a function that yields, whose frame can be let go at any yield *)
}

let mk e ty l = { e; ty; l }
let unit_e l = mk (XLit LUnit) TUnit l
let tsub ctx t = if ctx.sub = [] then t else subst ctx.sub t
let holds_in env t = Typecheck.holds_resource env.decls t
let holds ctx t = holds_in ctx.env (tsub ctx t)

(* what every `try` written by this pass catches: anything at all, the value an operation's arm
   hands its handle among them, which a `try` of the program lets through *)
let catch_all = TErr [ TNamed (abort_prefix ^ "any", []) ]

let rec has_arrow t =
  match repr t with
  | TNamed (n, _) when n = state_arrow -> true
  | TNamed (_, ts) | TTuple ts | TAny (_, ts) -> List.exists has_arrow ts
  | TArray t -> has_arrow t
  | _ -> false

(* the type before the call, and after it *)
let rec arrow_side first t =
  match repr t with
  | TNamed (n, [ a; b ]) when n = state_arrow -> if first then a else b
  | TNamed (n, ts) -> TNamed (n, List.map (arrow_side first) ts)
  | TTuple ts -> TTuple (List.map (arrow_side first) ts)
  | TArray t -> TArray (arrow_side first t)
  | t -> t

(* ---------- the state ---------- *)

let get ctx (v : var) = match ctx.cur with Some s -> IM.find_opt v.vid s | None -> None
let set ctx (v : var) r = match ctx.cur with Some s -> ctx.cur <- Some (IM.add v.vid r s) | None -> ()

let join_r l (rv : rvar) a b =
  let differ t1 t2 =
    err "E0420" l "'%s' is %s on one path and %s on another that joins it here; both must leave it in the same state" rv.var.vname (show_ty t1) (show_ty t2) in
  let some t m = if rv.with_ then Maybe (t, m)
    else err "E0412" l "'%s' is consumed on one path (line %d) and still live on another that joins it here; consume it on both, or bind it with `with %s = ...:`" rv.var.vname m.line rv.var.vname in
  match a, b with
  | Live t1, Live t2 -> if ty_equal t1 t2 then a else differ t1 t2
  | Moved _, Moved _ -> a
  | Live t, Moved m | Moved m, Live t -> some t m
  | Maybe (t1, m), (Live t2 | Maybe (t2, _)) | Live t2, Maybe (t1, m) -> if ty_equal t1 t2 then Maybe (t1, m) else differ t1 t2
  | Maybe (t, m), Moved _ | Moved _, Maybe (t, m) -> Maybe (t, m)

let join_state ctx l (a : state option) (b : state option) : state option =
  match a, b with
  | None, x | x, None -> x
  | Some sa, Some sb ->
      Some (IM.merge (fun vid x y ->
          match x, y with
          | Some x, Some y -> Some (join_r l (Hashtbl.find ctx.info vid) x y)
          | _ -> None) sa sb)

let strip (s : state) (scs : scope list) =
  List.fold_left (fun s sc -> List.fold_left (fun s rv -> IM.remove rv.var.vid s) s sc.decl) s scs

let declare ctx (v : var) ~owned ~with_ (t : ty) l =
  if ctx.yielding then
    err "E0330" l "'%s' holds a resource, and a function that yields cannot hold one: its frame is let go when its iterator is, with whatever it still held" v.vname;
  let rv = { var = v; owned; with_; at = l; was = t } in
  Hashtbl.replace ctx.info v.vid rv;
  (match ctx.scopes with sc :: _ -> sc.decl <- rv :: sc.decl | [] -> ());
  set ctx v (Live t)

let push ctx kind = ctx.scopes <- { kind; decl = [] } :: ctx.scopes

(* What a scope was lent, a mut parameter or an element of an array a loop goes over with mut, is
   left in the state it is promised in: the one it came in, or for a parameter declared A -> B, A
   where the function fails and B where it returns. *)
let check_lent ctx (s : state) (sc : scope) l ~normal =
  List.iter (fun rv ->
      if not rv.owned then
        match IM.find_opt rv.var.vid s with
        | Some (Live t) ->
            let came, want = match Hashtbl.find_opt ctx.lent_exp rv.var.vid with Some (b, a) -> (b, if normal then a else b) | None -> (rv.was, rv.was) in
            (* a function declared A -> B that changes nothing itself is where the change is made *)
            if not (ty_equal t want) && not (normal && ty_equal t came) then
              err "E0415" l "'%s' is %s here, and it is %s: whoever lent it finds it as %s"
                rv.var.vname (show_ty t)
                (if normal then "to be left as " ^ show_ty want else "to be " ^ show_ty want ^ " wherever the function can fail") (show_ty want)
        | _ -> ()) sc.decl

(* the end of a scope that is reached by running off it: what it declared is gone *)
let pop ctx =
  match ctx.scopes with
  | sc :: rest ->
      (match ctx.cur with
       | Some s ->
           check_lent ctx s sc (match sc.decl with rv :: _ -> rv.at | [] -> noloc) ~normal:true;
           List.iter (fun rv ->
               if rv.owned && not rv.with_ then
                 match IM.find_opt rv.var.vid s with
                 | Some (Live t) ->
                     err "E0412" rv.at "'%s' is not consumed on this path: it is still live, as %s, where its scope ends; consume it, or bind it with `with %s = ...:`"
                       rv.var.vname (show_ty t) rv.var.vname
                 | _ -> ()) sc.decl;
           ctx.cur <- Some (strip s [ sc ])
       | None -> ());
      ctx.scopes <- rest
  | [] -> assert false

(* ---------- abandon (section 6.3) ---------- *)

let rec no_abandon env (t : ty) =
  Typecheck.find_impl env.rt "NoAbandon" [] t <> None
  || (match repr t with
      | TNamed (n, args) when not (is_state_name n) -> (
          (* a value that holds one that cannot be abandoned cannot be either *)
          match Hashtbl.find_opt env.decls n with
          | Some d when List.length d.dparams = List.length args ->
              let sb = List.combine d.dparams args in
              let fts = match d.dbody with
                | DStruct fs -> List.map (fun f -> f.fty) fs
                | DData vs -> List.concat_map (fun (v : variant_info) -> List.map (fun f -> f.fty) v.vfields) vs
                | _ -> [] in
              List.exists (fun ft -> let ft = subst sb ft in Typecheck.holds_resource env.decls ft && no_abandon env ft) fts
          | _ -> false)
      | TArray t -> no_abandon env t
      | TTuple ts -> List.exists (no_abandon env) ts
      | _ -> false)

let fresh_name env base =
  let rec go i = let n = Printf.sprintf "%s_%d" base i in if Hashtbl.mem env.fns n || List.mem_assoc n env.new_fns then go (i + 1) else n in
  go (Hashtbl.length env.derived + 1)

(* the call that abandons [arg], a value of type [t]: the abandon written for the type in that
   state, or the derived one *)
let rec abandon_call env (t : ty) (arg : texpr) : texpr =
  let l = arg.l in
  match Typecheck.impl_method_in env.rt "Abandon" [] "abandon" t with
  | Some (f, tys) -> mk (XCall (CFn (f, tys), [ { amode = MTake; a = arg } ], [])) TUnit l
  | None -> mk (XCall (CFn (derived_abandon env t l, []), [ { amode = MTake; a = arg } ], [])) TUnit l

(* The derived abandon of a type: each field that is a resource is abandoned, in reverse order of
   declaration, and the rest is dropped. It is a function of its own, so that a type that holds
   itself has one. *)
and derived_abandon env (t : ty) (l : loc) : string =
  let key = show_ty t in
  match Hashtbl.find_opt env.derived key with
  | Some n -> n
  | None ->
      let name = fresh_name env "abandon__derived" in
      Hashtbl.replace env.derived key name;
      let self = new_var "self" t false (VParam MTake) in
      let selfe = mk (XVar self) t l in
      (* the pattern of some fields and the abandons of those that are resources, last first *)
      let parts (fts : ty list) : tpat list * tstmt list =
        let ps, calls =
          List.split (List.mapi (fun i ft ->
              if holds_in env ft then begin
                let v = new_var (Printf.sprintf "f%d" i) ft false VLocal in
                (TPVar v, [ { st = SExpr (abandon_call env ft (mk (XVar v) ft l)); sl = l } ])
              end else (TPWild, [])) fts) in
        (ps, List.concat (List.rev calls)) in
      let arm pat calls = { pat; guard = None; body = mk (XBlock (calls, unit_e l)) TUnit l } in
      let body =
        match repr t with
        | TTuple ts ->
            let ps, calls = parts ts in
            mk (XMatch (selfe, [ arm (TPTuple ps) calls ])) TUnit l
        | TNamed (n, args) -> (
            match Hashtbl.find_opt env.decls n with
            | Some ({ dbody = DStruct fs; _ } as d) ->
                let s = List.combine d.dparams args in
                let fts = List.map (fun f -> subst s f.fty) fs in
                if List.exists (holds_in env) fts then begin
                  let ps, calls = parts fts in
                  mk (XMatch (selfe, [ arm (TPStruct (n, args, ps)) calls ])) TUnit l
                end else unit_e l
            | Some ({ dbody = DData vs; _ } as d) ->
                let s = List.combine d.dparams args in
                mk (XMatch (selfe, List.map (fun (v : variant_info) ->
                    let ps, calls = parts (List.map (fun f -> subst s f.fty) v.vfields) in
                    arm (TPVariant (n, args, v.vindex, ps)) calls) vs)) TUnit l
            | _ -> err "E0410" l "%s has no abandon: write `impl Abandon for` it" (show_ty t))
        | _ ->
            err "E0410" l "a value of type %s that holds resources cannot be abandoned as a whole yet; take it apart and abandon each" (show_ty t) in
      let io = Typecheck.abandon_io env.tb t in
      let sg = { sname = name; sdisplay = "abandon"; stparams = []; sparams = [ (MTake, "self", t, None) ]; sret = TUnit;
                 seff = { errs = []; io; poly = false }; sdeclared = true; sexport = false; smods = []; slend = None;
                 suniq = []; slocal = []; sruniq = false; sloc = l; smodule = "core" } in
      env.new_fns <- (name, { fsig = sg; fparams = [ self ]; fbody = body }) :: env.new_fns;
      name

(* what abandons the variable of a `with` on a way out that finds it in state [r] *)
let cleanup ctx l (w : winfo) (r : rstate option) : tstmt list =
  ctx.env.touched <- true;
  let refuse t =
    if no_abandon ctx.env t then
      err "E0413" l "'%s' would be abandoned here, in the state %s, which is declared NoAbandon: no way out of the block may find it in that state"
        w.wv.vname (show_ty t) in
  let wve t = mk (XVar w.wv) t l in
  match r with
  | Some (Live t) -> refuse t; if ctx.rewrite then [ { st = SExpr (abandon_call ctx.env t (wve t)); sl = l } ] else []
  | Some (Maybe (t, _)) ->
      refuse t;
      Hashtbl.replace ctx.env.need_flag w.wv.vid ();
      if not ctx.rewrite then []
      else begin
        let flag = Hashtbl.find ctx.flags w.wv.vid in
        [ { st = SExpr (mk (XIf (mk (XVar flag) TBool l, abandon_call ctx.env t (wve t), unit_e l)) TUnit l); sl = l } ]
      end
  | Some (Moved _) | None -> []

let state_index env (v : var) (t : ty) : int =
  let key = (v.vid, show_ty t) in
  match Hashtbl.find_opt env.state_ix key with
  | Some i -> i
  | None ->
      let i = Hashtbl.fold (fun (vid, _) _ n -> if vid = v.vid then n + 1 else n) env.state_ix 0 in
      Hashtbl.replace env.state_ix key i;
      i

let int_lit (i : int) l = mk (XLit (LInt (string_of_int i))) (TInt IInt) l

(* What abandons the variable of a `with` when a failure leaves its block. The calls that can
   fail may find it in different states, and the failure of any of them comes to one place: when
   the abandon is not the same function for each of those states, a variable that the calls that
   change the state keep up to date says which one it is. *)
let cleanup_fail ctx l (w : winfo) : tstmt list =
  let env = ctx.env in
  match w.wfail_tys with
  | [] -> []
  | tys ->
      List.iter (fun t ->
          if no_abandon env t then
            err "E0413" l "a call in this block can fail while '%s' is in the state %s, which is declared NoAbandon: there is no cleanup to run if it does" w.wv.vname (show_ty t)) tys;
      if w.wfail_moved <> None then Hashtbl.replace env.need_flag w.wv.vid ();
      let calls = List.map (fun t -> (t, abandon_call env t (mk (XVar w.wv) t l))) tys in
      let key (c : texpr) = match c.e with XCall (CFn (f, ts), _, _) -> f ^ "/" ^ String.concat "," (List.map show_ty ts) | _ -> "" in
      (* a state leaves no trace in the function that is called: the same one, for types that differ only in a state, is one call *)
      let rec plain t = match repr t with
        | TNamed (n, _) when is_state_name n -> TUnit
        | TNamed (n, ts) -> TNamed (n, List.map plain ts)
        | TTuple ts -> TTuple (List.map plain ts)
        | TArray t -> TArray (plain t)
        | t -> t in
      let key (c : texpr) = match c.e with XCall (CFn (f, ts), _, _) -> f ^ "/" ^ String.concat "," (List.map (fun t -> show_ty (plain t)) ts) | _ -> key c in
      let same = match calls with (_, c0) :: rest -> List.for_all (fun (_, c) -> key c = key c0) rest | [] -> true in
      if not same then Hashtbl.replace env.need_state w.wv.vid ();
      if not ctx.rewrite then []
      else begin
        let body =
          if same then snd (List.hd calls)
          else begin
            let stv = Hashtbl.find ctx.flags (- w.wv.vid) in
            let rec chain = function
              | [ (_, c) ] -> c
              | (t, c) :: rest ->
                  mk (XIf (mk (XBin (Eq, mk (XVar stv) (TInt IInt) l, int_lit (state_index env w.wv t) l)) TBool l, c, chain rest)) TUnit l
              | [] -> unit_e l in
            chain calls
          end in
        let body =
          if w.wfail_moved = None then body
          else mk (XIf (mk (XVar (Hashtbl.find ctx.flags w.wv.vid)) TBool l, body, unit_e l)) TUnit l in
        [ { st = SExpr body; sl = l } ]
      end

(* ---------- ways out ---------- *)

let live_at ctx (s : state) (sc : scope) (f : rvar -> ty -> unit) =
  List.iter (fun rv ->
      if rv.owned && not rv.with_ then
        match IM.find_opt rv.var.vid s with Some (Live t) -> f rv t | _ -> ()) sc.decl

(* A point where the function may be left by a failure: a call that can fail, or `fail`. The
   failure goes to the nearest `try` around it, or out of the function, and every scope on the
   way is left. *)
let fail_point ctx l ~explicit ?(aborting = false) (what : string) =
  match ctx.cur with
  | None -> ()
  | Some s ->
      if ctx.pending > 0 then
        err "E0414" l "%s can fail while the expression around it holds a resource that has no name yet, and it would be lost; give it a name with let first" what;
      let rec go left = function
        | [] -> ()
        | sc :: rest ->
            check_lent ctx s sc l ~normal:false;
            live_at ctx s sc (fun rv t ->
                if explicit then
                  err "E0412" l "'%s' is still live, as %s, where this fail leaves; consume it first, or bind it with `with %s = ...:`" rv.var.vname (show_ty t) rv.var.vname
                else
                  err "E0414" l "%s can fail while '%s' is live (created at line %d): the failure would leave without consuming it. %s the resource with `with %s = ...:`"
                    what rv.var.vname rv.at.line
                    (if aborting then "An arm of a handle that does not resume leaves from here too, and a try does not capture that: bind" else "Capture it with try, or bind")
                    rv.var.vname);
            (match sc.kind with
             | KWith w ->
                 w.wfailed <- true;
                 ctx.env.touched <- true;
                 let live t =
                   if no_abandon ctx.env t then
                     err "E0413" l "%s can fail while '%s' is in the state %s, which is declared NoAbandon: there is no cleanup to run if it does"
                       what w.wv.vname (show_ty t);
                   if not (List.exists (ty_equal t) w.wfail_tys) then w.wfail_tys <- w.wfail_tys @ [ t ] in
                 (match IM.find_opt w.wv.vid s with
                  | Some (Live t) -> live t
                  | Some (Maybe (t, m)) -> live t; w.wfail_moved <- Some m
                  | Some (Moved m) -> w.wfail_moved <- Some m
                  | None -> ());
                 go (sc :: left) rest
             | KTry (acc, takes, held) ->
                 acc := join_state ctx l !acc (Some (strip s (sc :: left)));
                 (* what an arm of a handle hands its handle goes by a try that was written *)
                 if aborting && not takes then begin
                   if held > 0 then
                     err "E0414" l "%s can leave through an arm of a handle that does not resume, past the try around it, while the expression around that try holds a resource that has no name yet; give it a name with let first" what;
                   go (sc :: left) rest
                 end
             | KFun -> ()
             | KLoop li when li.takes ->
                 err "E0414" l "%s can fail inside a loop that takes the elements of an array of resources: the elements it had not reached would be lost. Capture the failure with try inside the loop" what
             | KBlock | KLoop _ -> go (sc :: left) rest) in
      go [] ctx.scopes

let return_exit ctx l : tstmt list =
  match ctx.cur with
  | None -> []
  | Some s ->
      let cl =
        List.concat_map (fun sc ->
            check_lent ctx s sc l ~normal:true;
            (match sc.kind with
             | KLoop li when li.takes -> err "E0412" l "this return leaves a loop that takes the elements of an array of resources: the elements it had not reached would be let go"
             | _ -> ());
            live_at ctx s sc (fun rv t ->
                err "E0412" l "the function returns here while '%s' is still live, as %s; consume it first, or bind it with `with %s = ...:`" rv.var.vname (show_ty t) rv.var.vname);
            match sc.kind with KWith w -> cleanup ctx l w (IM.find_opt w.wv.vid s) | _ -> []) ctx.scopes in
      ctx.cur <- None;
      cl

(* the end of a turn of a loop: what was declared outside it is as it was when the loop began *)
let back_edge ctx l (li : linfo) (s : state) =
  IM.iter (fun vid r0 ->
      let rv = Hashtbl.find ctx.info vid in
      match r0, IM.find_opt vid s with
      | Live t0, Some (Live t1) ->
          if not (ty_equal t0 t1) then
            err "E0420" l "'%s' is %s at the start of the loop and %s at the end of a turn; a loop body must end in the state it started in" rv.var.vname (show_ty t0) (show_ty t1)
      | Live _, Some (Moved m | Maybe (_, m)) ->
          err "E0412" m "'%s' is consumed inside a loop it was created outside of: the next turn would consume it again; leave the loop with break right after" rv.var.vname
      | (Moved _ | Maybe _), Some (Live _) ->
          err "E0420" l "'%s' was consumed before the loop and is live at the end of a turn; a loop body must end in the state it started in" rv.var.vname
      | _ -> ()) li.entry

let jump_exit ctx l ~brk : tstmt list =
  match ctx.cur with
  | None -> []
  | Some s ->
      let rec upto acc = function
        | [] -> List.rev acc
        | sc :: rest -> (match sc.kind with KLoop _ -> List.rev (sc :: acc) | _ -> upto (sc :: acc) rest) in
      let scs = upto [] ctx.scopes in
      (match List.rev scs with
       | { kind = KLoop li; _ } :: _ when brk && li.takes ->
           err "E0412" l "this break leaves a loop that takes the elements of an array of resources: the elements it had not reached would be let go"
       | _ -> ());
      let cl =
        List.concat_map (fun sc ->
            check_lent ctx s sc l ~normal:true;
            live_at ctx s sc (fun rv t ->
                err "E0412" l "this %s leaves the loop's body while '%s' is still live, as %s" (if brk then "break" else "continue") rv.var.vname (show_ty t));
            match sc.kind with KWith w -> cleanup ctx l w (IM.find_opt w.wv.vid s) | _ -> []) scs in
      (match List.rev scs with
       | { kind = KLoop li; _ } :: _ ->
           let s' = strip s scs in
           if brk then li.brk <- join_state ctx l li.brk (Some s') else back_edge ctx l li s'
       | _ -> ());
      ctx.cur <- None;
      cl

(* ---------- types as they flow ---------- *)

let rec place_like (e : texpr) =
  match e.e with
  | XVar _ -> true
  | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) -> place_like b
  | _ -> false

(* [pty], a type of a declaration that may name the type parameters [ps], against the type a value
   has here: the parameters are bound as they are met, and the states must agree *)
let rec match_state (ps : string list) (binds : (string * ty) list ref) (pty : ty) (aty : ty) : bool =
  match repr pty, repr aty with
  | TParam p, a when List.mem p ps -> (
      match List.assoc_opt p !binds with
      | Some b -> ty_equal b a
      | None -> binds := (p, a) :: !binds; true)
  | TNamed (n, [ a; _ ]), _ when n = state_arrow -> match_state ps binds a aty
  | TNamed (n, xs), TNamed (m, ys) -> n = m && List.length xs = List.length ys && List.for_all2 (match_state ps binds) xs ys
  | TArray x, TArray y -> match_state ps binds x y
  | TTuple xs, TTuple ys -> List.length xs = List.length ys && List.for_all2 (match_state ps binds) xs ys
  | TFn _, TFn _ -> true
  | p, a -> ty_equal p a

let field_types env (t : ty) : ty list option =
  match repr t with
  | TNamed (n, args) -> (
      match Hashtbl.find_opt env.decls n with
      | Some ({ dbody = DStruct fs; _ } as d) when List.length d.dparams = List.length args ->
          let s = List.combine d.dparams args in
          Some (List.map (fun f -> subst s f.fty) fs)
      | _ -> None)
  | _ -> None

let variant_types env (t : ty) (idx : int) : ty list option =
  match repr t with
  | TNamed (n, args) -> (
      match Hashtbl.find_opt env.decls n with
      | Some ({ dbody = DData vs; _ } as d) when List.length d.dparams = List.length args && idx < List.length vs ->
          let s = List.combine d.dparams args in
          Some (List.map (fun f -> subst s f.fty) (List.nth vs idx).vfields)
      | _ -> None)
  | _ -> None

(* the parts of a value of type [t] that a pattern names, with their types *)
let rec pat_parts ctx (p : tpat) (t : ty) : (tpat * ty) list =
  let zip ps ts = if List.length ps = List.length ts then List.combine ps ts else [] in
  match p with
  | TPVariant (_, tys, idx, ps) ->
      let t = match repr t with TNamed _ -> t | _ -> t in
      ignore tys;
      (match variant_types ctx.env t idx with Some ts -> zip ps ts | None -> [])
  | TPStruct (_, _, ps) -> (match field_types ctx.env t with Some ts -> zip ps ts | None -> [])
  | TPTuple ps -> (match repr t with TTuple ts -> zip ps ts | _ -> [])
  | TPArray (ps, _) -> (match repr t with TArray et -> List.map (fun p -> (p, et)) ps | _ -> [])
  | TPErrType (et, p) -> [ (p, et) ]
  | TPWild | TPVar _ | TPLit _ -> []

let rec bind_pat ctx (p : tpat) (t : ty) ~owned l =
  match p with
  | TPVar v -> if holds_in ctx.env t then declare ctx v ~owned ~with_:false t l
  | _ -> List.iter (fun (p, t) -> bind_pat ctx p t ~owned l) (pat_parts ctx p t)

(* whether the pattern lets a resource go: a part that holds one and is given no name *)
let rec pat_discards ctx (p : tpat) (t : ty) : bool =
  match p with
  | TPWild -> holds_in ctx.env t
  | TPVar _ | TPLit _ -> false
  | TPArray (_, true) when holds_in ctx.env t -> true
  | _ -> List.exists (fun (p, t) -> pat_discards ctx p t) (pat_parts ctx p t)

let rec pat_binds ctx (p : tpat) (t : ty) : bool =
  match p with
  | TPVar _ -> holds_in ctx.env t
  | TPWild | TPLit _ -> false
  | _ -> List.exists (fun (p, t) -> pat_binds ctx p t) (pat_parts ctx p t)

let real_errs (es : ty list) = List.filter (fun t -> match repr t with TNamed (n, _) -> not (is_marker_name n) | _ -> true) es
(* a function value that may be the arm of a handle, or call one: an arm that does not resume
   leaves the code that performed the operation, through every try that was written *)
let ty_aborts t = match repr t with
  (* an effect it performs for a handler that is not in sight here: that handler's arm may not resume *)
  | TFn g -> g.feff.poly || List.exists (fun e -> is_abort (repr e) || is_marker (repr e)) g.feff.errs
  | TNamed ("Iter", [ _; e ]) -> (match repr e with TErr es -> List.exists (fun e -> is_abort (repr e)) es | TNamed ("#AnyErr", []) -> true | _ -> false)
  | _ -> false
let takes_aborts t = match repr t with
  | TNamed ("Result", [ _; e ]) -> (match repr e with TErr es -> List.exists (fun e -> is_abort (repr e)) es | e -> is_abort e)
  | _ -> false
let fn_ty_fails t = match repr t with
  | TFn g -> real_errs g.feff.errs <> [] || g.feff.poly
  | TNamed ("Iter", [ _; e ]) -> (match repr e with TErr [] -> false | _ -> true)
  | _ -> false

(* the built-ins that hand each element on, or leave it where it is: the others would copy one or
   let one go *)
let linear_builtins = [ "len@Array"; "push@Array"; "pop@Array"; "insert@Array"; "remove@Array"; "swap@Array"; "reverse@Array" ]

(* ---------- following a function ---------- *)

let rec expr ctx (use : use) (e : texpr) : texpr * ty =
  let re x = { e with e = x } in
  match e.e with
  | XFnRef (u, tys) ->
      (* a generic function made a value for resources is followed for them, as a call of it is *)
      if List.exists (fun t -> holds ctx t) tys then instance ctx u (List.map (tsub ctx) tys) e.l;
      (e, e.ty)
  | XLit _ | XNone -> (e, e.ty)
  | XVar v -> (
      match Hashtbl.find_opt ctx.info v.vid, ctx.cur with
      | None, Some _ when use = Consume && holds ctx e.ty && not (String.length v.vname > 0 && v.vname.[0] = '$') ->
          err "E0410" e.l "'%s' holds a resource and belongs to no function: a constant cannot be a resource, since every use of it would consume it again" v.vname
      | None, _ | _, None -> (e, tsub ctx e.ty)
      | Some rv, Some s -> (
          match IM.find_opt v.vid s with
          | None -> (e, tsub ctx e.ty)
          | Some (Moved m | Maybe (_, m)) ->
              err "E0302" e.l "'%s' is used after it was consumed at line %d; a resource is consumed once" v.vname m.line
          | Some (Live t) ->
              if use = Borrow then (e, t)
              else begin
                if not rv.owned then
                  err "E0410" e.l "'%s' is lent to this function, which cannot consume it: take it with `take %s`, or pass it on as it was passed here" v.vname v.vname;
                set ctx v (Moved e.l);
                let e' =
                  if rv.with_ && ctx.rewrite && Hashtbl.mem ctx.env.need_flag v.vid then begin
                    let flag = Hashtbl.find ctx.flags v.vid in
                    mk (XBlock ([ { st = SAssign ({ root = flag; via = None; path = []; pty = TBool }, mk (XLit (LBool false)) TBool e.l); sl = e.l } ], e)) e.ty e.l
                  end else e in
                (e', t)
              end))
  | XField (b, i, f) ->
      if holds ctx b.ty then begin
        let b', bt = place ctx b in
        let ft = match field_types ctx.env bt with Some ts when i < List.length ts -> List.nth ts i | _ -> tsub ctx e.ty in
        part ctx use e (re (XField (b', i, f))) ft
      end else let b', _ = expr ctx Consume b in (re (XField (b', i, f)), tsub ctx e.ty)
  | XTupleGet (b, i) ->
      if holds ctx b.ty then begin
        let b', bt = place ctx b in
        let ft = match repr bt with TTuple ts when i < List.length ts -> List.nth ts i | _ -> tsub ctx e.ty in
        part ctx use e (re (XTupleGet (b', i))) ft
      end else let b', _ = expr ctx Consume b in (re (XTupleGet (b', i)), tsub ctx e.ty)
  | XIndex (a, ix) ->
      if holds ctx a.ty then begin
        let a', at = place ctx a in
        let ix', _ = expr ctx Consume ix in
        let et = match repr at with TArray t -> t | _ -> tsub ctx e.ty in
        part ctx use e (re (XIndex (a', ix'))) et
      end else begin
        let a', _ = expr ctx Consume a in
        let ix', _ = expr ctx Consume ix in
        (re (XIndex (a', ix')), tsub ctx e.ty)
      end
  | XSlice (a, lo, hi) ->
      if holds ctx a.ty then err "E0410" e.l "a slice would copy the resources of the array; move them out one at a time";
      let a', _ = expr ctx Consume a in
      let lo', _ = expr ctx Consume lo in
      let hi', _ = expr ctx Consume hi in
      (re (XSlice (a', lo', hi')), tsub ctx e.ty)
  | XCall (cl, args, convs) ->
      if use = Consume && ctx.cur <> None && holds ctx e.ty && lends ctx cl then
        err "E0410" e.l "this call lends a resource that stays where it is: it cannot be kept, consumed or returned here. Use it in place, as an argument that is only read";
      call ctx e cl args convs
  | XStruct (n, tys, es) ->
      let es', t = construct ctx e.l (TNamed (n, List.map (tsub ctx) tys)) (fun t -> field_types ctx.env t) es in
      (re (XStruct (n, tys, es')), t)
  | XVariant (n, tys, i, es) ->
      let es', t = construct ctx e.l (TNamed (n, List.map (tsub ctx) tys)) (fun t -> variant_types ctx.env t i) es in
      (re (XVariant (n, tys, i, es')), t)
  | XTuple es ->
      let p0 = ctx.pending in
      let rs = List.map (fun x -> let r = expr ctx Consume x in if holds ctx x.ty then ctx.pending <- ctx.pending + 1; r) es in
      ctx.pending <- p0;
      (re (XTuple (List.map fst rs)), TTuple (List.map snd rs))
  | XArray es ->
      let p0 = ctx.pending in
      let rs = List.map (fun x -> let r = expr ctx Consume x in if holds ctx x.ty then ctx.pending <- ctx.pending + 1; r) es in
      ctx.pending <- p0;
      let t = match rs with
        | (_, t0) :: rest when holds ctx e.ty ->
            List.iter2 (fun (_, t) (x : texpr) ->
                if not (ty_equal t t0) then
                  err "E0415" x.l "this element is %s, and the first is %s: values in different states cannot share a collection; wrap them in a data type" (show_ty t) (show_ty t0))
              rest (List.tl es);
            TArray t0
        | _ -> tsub ctx e.ty in
      (re (XArray (List.map fst rs)), t)
  | XFStr ps -> (re (XFStr (List.map (fun p -> fst (expr ctx Consume p)) ps)), e.ty)
  | XIf (c, a, b) ->
      let c', _ = expr ctx Consume c in
      let s0 = ctx.cur in
      let a', ta = expr ctx use a in
      let sa = ctx.cur in
      ctx.cur <- s0;
      let b', tb = expr ctx use b in
      let sb = ctx.cur in
      ctx.cur <- join_state ctx e.l sa sb;
      let t = joined ctx e [ (sa, ta, a.l); (sb, tb, b.l) ] in
      (re (XIf (c', a', b')), t)
  | XBlock (ss, v) -> block ctx use e ss v
  | XMatch ({ e = XTry inner; _ } as s, arms) ->
      let inner', it, s_ok, s_fail = try_ ctx ~takes:(takes_aborts (tsub ctx s.ty)) inner in
      let st = match repr (tsub ctx s.ty) with TNamed ("Result", [ _; et ]) -> TNamed ("Result", [ it; et ]) | t -> t in
      let start (a : tarm) =
        match a.pat with
        | TPVariant ("Result", _, 0, _) -> s_ok
        | TPVariant ("Result", _, 1, _) -> s_fail
        | _ -> join_state ctx s.l s_ok s_fail in
      arms_ ctx use e { s with e = XTry inner' } st ~consuming:true start arms
  | XMatch (s, arms) ->
      let res = holds ctx s.ty in
      let consuming = res && ((not (place_like s)) || List.exists (fun (a : tarm) -> pat_binds ctx a.pat (tsub ctx s.ty)) arms) in
      let s', st = if res && not consuming then place ctx s else expr ctx Consume s in
      let after = ctx.cur in
      arms_ ctx use e s' st ~consuming (fun _ -> after) arms
  | XLambda lam ->
      (re (XLambda (lambda ctx e.l lam)), e.ty)
  | XBin (((And | Or) as o), a, b) ->
      (* the right side runs on some paths only *)
      let a', _ = expr ctx Consume a in
      let skipped = ctx.cur in
      let b', _ = expr ctx Consume b in
      ctx.cur <- join_state ctx e.l skipped ctx.cur;
      (re (XBin (o, a', b')), e.ty)
  | XBin (o, a, b) ->
      let a', _ = expr ctx Consume a in
      let b', _ = expr ctx Consume b in
      (re (XBin (o, a', b')), e.ty)
  | XNeg a -> (re (XNeg (fst (expr ctx Consume a))), e.ty)
  | XNot a -> (re (XNot (fst (expr ctx Consume a))), e.ty)
  | XConv a -> (re (XConv (fst (expr ctx Consume a))), e.ty)
  | XPack a ->
      if holds ctx a.ty then err "E0410" e.l "a resource cannot be boxed as %s: a trait value can be copied and let go" (show_ty e.ty);
      (re (XPack (fst (expr ctx Consume a))), e.ty)
  | XTry a ->
      let a', at, s_ok, s_fail = try_ ctx ~takes:(takes_aborts (tsub ctx e.ty)) a in
      ctx.cur <- (try join_state ctx e.l s_ok s_fail
                  with Error ("E0420", l, m) -> raise (Error ("E0420", l, m ^ " (a failed call leaves a resource in the state it was in: match on the try, `match try ...:`, so that each arm has its own)")));
      let t = match repr (tsub ctx e.ty) with TNamed ("Result", [ _; et ]) -> TNamed ("Result", [ at; et ]) | t -> t in
      (re (XTry a'), t)
  | XFail a ->
      if holds ctx a.ty then
        err "E0410" a.l "%s" (if is_abort (repr (tsub ctx a.ty)) then "an arm cannot give its handle a resource: what the arm leaves behind is left by the path a failure takes, where a resource could be let go"
                              else "an error cannot hold a resource: a failure can be converted or let go on its way, and the resource with it");
      let a', _ = expr ctx Consume a in
      (* a handle fails again with what its body failed with and it does not take: the calls
         of the body were the points of failure, and here the failure goes on *)
      (match a.e with
       | XVar v when v.vname = "$failure" -> fail_point ctx e.l ~explicit:false ~aborting:true "what this handle handles"
       | _ -> fail_point ctx e.l ~explicit:true "this fail");
      ctx.cur <- None;
      (re (XFail a'), tsub ctx e.ty)
  | XComp (body, comps) ->
      let srcs = List.map (fun (cp : tcomp) -> iter_source ctx cp.csrc) comps in
      let li = { entry = (match ctx.cur with Some s -> s | None -> IM.empty); brk = None;
                 takes = List.exists (fun (_, et, owned) -> owned && holds_in ctx.env et) srcs } in
      push ctx (KLoop li);
      let p0 = ctx.pending in
      if holds ctx body.ty then ctx.pending <- ctx.pending + 1;
      let comps' =
        List.map2 (fun (cp : tcomp) (src, et, owned) ->
            bind_pat ctx cp.cvar et ~owned e.l;
            { cp with csrc = src; ccond = Option.map (fun c -> fst (expr ctx Consume c)) cp.ccond }) comps srcs in
      let body', bt = expr ctx Consume body in
      ctx.pending <- p0;
      loop_end ctx e.l li;
      (re (XComp (body', comps')), if holds ctx e.ty then TArray bt else tsub ctx e.ty)

(* a part of a value that holds resources, read where it is *)
and part ctx use (e : texpr) (e' : texpr) (ft : ty) : texpr * ty =
  if holds ctx e.ty then begin
    if use = Consume then
      err "E0410" e.l "this would copy a resource out of the value that holds it; take the whole value apart with a pattern, as in `let T(a, b) = value`";
    (e', ft)
  end else (e', tsub ctx e.ty)

(* a value that holds a resource, used where it stands: it must have a name, or it would be let go *)
and lends ctx (cl : callee) =
  match cl with
  | CFn (u, _) -> (match Hashtbl.find_opt ctx.env.tb.fns u with Some sg -> sg.slend <> None | None -> false)
  | _ -> false

and place ctx (b : texpr) : texpr * ty =
  if place_like b then expr ctx Borrow b
  else if (match b.e with XCall (cl, _, _) -> lends ctx cl | _ -> false) then expr ctx Borrow b
  else begin
    let r = expr ctx Consume b in
    if ctx.cur <> None then
      err "E0412" b.l "the resource this gives is only read here and is never consumed; give it a name with let, and consume that";
    r
  end

and joined ctx (e : texpr) (branches : (state option * ty * loc) list) : ty =
  if not (holds ctx e.ty) then tsub ctx e.ty
  else
    match List.filter (fun (s, _, _) -> s <> None) branches with
    | [] -> tsub ctx e.ty
    | (_, t0, _) :: rest ->
        List.iter (fun (_, t, l) ->
            if not (ty_equal t t0) then
              err "E0420" l "this path gives %s and another gives %s; both must give the resource in the same state" (show_ty t) (show_ty t0)) rest;
        t0

and try_ ctx ?(takes = false) (a : texpr) : texpr * ty * state option * state option =
  let acc = ref None in
  push ctx (KTry (acc, takes, ctx.pending));
  let p0 = ctx.pending in
  ctx.pending <- 0;
  let a', at = expr ctx Consume a in
  ctx.pending <- p0;
  pop ctx;
  (a', at, ctx.cur, !acc)

and arms_ ctx use (e : texpr) (s' : texpr) (st : ty) ~consuming (start : tarm -> state option) (arms : tarm list) : texpr * ty =
  let results =
    List.map (fun (a : tarm) ->
        ctx.cur <- start a;
        push ctx KBlock;
        if consuming && ctx.cur <> None && pat_discards ctx a.pat st then
          err "E0412" a.body.l "this pattern gives no name to a resource inside the value it takes apart, which would be let go; bind it and consume it";
        bind_pat ctx a.pat st ~owned:consuming a.body.l;
        let before_guard = ctx.cur in
        let g = Option.map (fun g -> fst (expr ctx Consume g)) a.guard in
        (match a.guard, before_guard, ctx.cur with
         | Some g, Some s0, Some s1 when not (IM.equal (fun x y -> match x, y with
             | Live t, Live u -> ty_equal t u
             | Moved _, Moved _ -> true
             | Maybe (t, _), Maybe (u, _) -> ty_equal t u
             | _ -> false) s0 s1) ->
             err "E0410" g.l "a guard cannot consume a resource or change its state: when the guard is false the next arm is tried, with the resource as it was"
         | _ -> ());
        let body, bt = expr ctx use a.body in
        pop ctx;
        ({ a with guard = g; body }, (ctx.cur, bt, a.body.l))) arms in
  ctx.cur <- List.fold_left (fun acc (_, (s, _, _)) -> join_state ctx e.l acc s) None results;
  let t = joined ctx e (List.map snd results) in
  ({ e with e = XMatch (s', List.map fst results) }, t)

(* a struct, or a variant: each field is handed over to the new value *)
and construct ctx l (t : ty) (fields : ty -> ty list option) (es : texpr list) : texpr list * ty =
  let p0 = ctx.pending in
  let rs = List.map (fun x -> let r = expr ctx Consume x in if holds ctx x.ty then ctx.pending <- ctx.pending + 1; r) es in
  ctx.pending <- p0;
  let t' =
    if not (List.exists (fun (x : texpr) -> holds ctx x.ty) es) then t
    else
      match repr t with
      | TNamed (n, args) -> (
          match Hashtbl.find_opt ctx.env.decls n with
          | Some d when List.length d.dparams = List.length args ->
              (* the fields as declared, against what each is given: a type parameter is what its
                 field is given, in the state it is in *)
              let generic = TNamed (n, List.map (fun p -> TParam p) d.dparams) in
              let binds = ref [] in
              (match fields generic with
               | Some fts when List.length fts = List.length rs ->
                   List.iter2 (fun ft ((x : texpr), xt) ->
                       if holds ctx x.ty && not (match_state d.dparams binds ft xt) then
                         err "E0415" x.l "this is %s here, and the field takes %s" (show_ty xt) (show_ty (subst (List.combine d.dparams args) ft)))
                     fts (List.combine es (List.map snd rs))
               | _ -> ());
              TNamed (n, List.map2 (fun p a -> match List.assoc_opt p !binds with Some b -> b | None -> a) d.dparams args)
          | _ -> t)
      | _ -> t in
  (List.map fst rs, t')

and iter_source ctx (src : titer) : titer * ty * bool =
  match src with
  | IRange (a, b) ->
      let a', _ = expr ctx Consume a in
      let b', _ = expr ctx Consume b in
      (IRange (a', b'), TInt IInt, true)
  | IArray (a, m) ->
      if holds ctx a.ty then begin
        let a', at = if m = MTake then expr ctx Consume a else place ctx a in
        let et = match repr at with TArray t -> t | _ -> at in
        (IArray (a', m), et, m = MTake)
      end else begin
        let a', at = expr ctx Consume a in
        (IArray (a', m), (match repr at with TArray t -> t | t -> t), true)
      end

and loop_end ctx l (li : linfo) =
  (match ctx.scopes with
   | sc :: _ ->
       (* the end of a turn: what the turn declared is gone, and the rest is as it began *)
       (match ctx.cur with
        | Some s ->
            check_lent ctx s sc l ~normal:true;
            live_at ctx s sc (fun rv t -> err "E0412" rv.at "'%s' is not consumed by the end of a turn of the loop: it is still live, as %s" rv.var.vname (show_ty t));
            back_edge ctx l li (strip s [ sc ])
        | None -> ());
       ctx.scopes <- List.tl ctx.scopes
   | [] -> assert false)

and lambda ctx l (lam : lambda) : lambda =
  List.iter (fun (v : var) ->
      if Hashtbl.mem ctx.info v.vid then
        err "E0411" l "this closure captures '%s', which holds a resource: a closure can be copied and can outlive the block, so it cannot hold one; pass the resource to it as a parameter" v.vname)
    lam.lcaps;
  let params = List.map2 (fun v (m, t) -> (v, m, t)) lam.lparams lam.lfn.fps in
  let body = run ctx.env ~sub:ctx.sub ~rewrite:ctx.rewrite ~flags:ctx.flags params lam.lfn.fret lam.lbody l in
  { lam with lbody = body }

and call ctx (e : texpr) (cl : callee) (args : targ list) convs : texpr * ty =
  let env = ctx.env in
  let re x = { e with e = x } in
  (* the callee: its parameters and result as declared, the names of its type parameters, and
     what the checker made of them *)
  let cl, closure_fails =
    match cl with
    | CClosure f -> let f', _ = expr ctx Consume f in (CClosure f', fn_ty_fails (tsub ctx f.ty))
    | _ -> (cl, false) in
  let of_sig (sg : fsig) (base : (string * ty) list) =
    (List.map (fun (m, _, t, _) -> (m, t)) sg.sparams, sg.sret, List.map fst base, base,
     (not (List.mem "yield" sg.smods)) && real_errs sg.seff.errs <> []) in
  let combine names tys = if List.length names = List.length tys then List.combine names (List.map (tsub ctx) tys) else [] in
  let params, ret, tps, base, fails =
    match cl with
    | CFn (u, tys) -> (
        match Hashtbl.find_opt env.tb.fns u, Hashtbl.find_opt env.fns u with
        | Some sg, _ -> of_sig sg (combine (List.map fst sg.stparams) tys)
        | None, Some tf -> of_sig tf.fsig (combine (List.map fst tf.fsig.stparams) tys)
        | None, None -> ([], e.ty, [], [], true))
    | CBuiltin (name, tys) -> (
        match Hashtbl.find_opt env.tb.fns (Typecheck.builtin_prefix ^ name) with
        | Some sg -> of_sig sg (combine (List.map fst sg.stparams) tys)
        | None -> ([], e.ty, [], [], false))
    | CTrait (tr, ta, m, self, own) -> (
        match Hashtbl.find_opt env.tb.traits tr with
        | Some info when List.mem_assoc m info.trmethods_ ->
            let sg = List.assoc m info.trmethods_ in
            (* the method the call reaches, where it is known: an impl written for one state of
               a resource takes it in that state *)
            let impl =
              if not (holds ctx self) then None else
              match Typecheck.impl_method_in env.rt tr (List.map (tsub ctx) ta) m (tsub ctx self) with
              | Some (f, tys) -> (
                  match Hashtbl.find_opt env.tb.fns f with
                  | Some isg when List.length isg.stparams = List.length tys && List.length isg.sparams = List.length sg.sparams -> Some (isg, tys)
                  | _ -> None)
              | None -> None in
            (match impl with
             | Some (isg, tys) -> of_sig isg (combine (List.map fst isg.stparams) tys)
             | None ->
                 let ps, r, names, b, f = of_sig sg (combine (List.map fst sg.stparams) (ta @ own)) in
                 (ps, r, "Self" :: names, ("Self", tsub ctx self) :: b, f))
        | _ -> ([], e.ty, [], [], true))
    | CClosure f -> (
        match repr (tsub ctx f.ty) with
        | TFn g -> (g.fps, g.fret, [], [], closure_fails)
        | _ -> ([], e.ty, [], [], true)) in
  (* the arguments, in order: a take parameter consumes, the others read *)
  let p0 = ctx.pending in
  let evaluated =
    List.map (fun (a : targ) ->
        let res = holds ctx a.a.ty in
        let x, t =
          if not res then expr ctx Consume a.a
          else if a.amode = MTake then begin
            let r = expr ctx Consume a.a in
            ctx.pending <- ctx.pending + 1;
            r
          end else place ctx a.a in
        ({ a with a = x }, t, res)) args in
  ctx.pending <- p0;
  (* a resource is given to one parameter of a call: the function would hold it twice, and could
     consume it through one name while it reads or changes it through the other *)
  let rec root (x : texpr) = match x.e with
    | XVar v -> Some v
    | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) -> root b
    | _ -> None in
  let roots = List.filter_map (fun (a : targ) -> if holds ctx a.a.ty then Option.map (fun v -> (v, a)) (root a.a) else None) args in
  List.iteri (fun i ((v : var), (a : targ)) ->
      List.iteri (fun j ((w : var), (b : targ)) ->
          if j > i && v.vid = w.vid && (a.amode <> MBorrow || b.amode <> MBorrow) then
            err "E0302" b.a.l "'%s' is given to this call twice, and once to be %s: the function would hold one resource under two names" v.vname
              (if a.amode = MTake || b.amode = MTake then "taken" else "changed")) roots) roots;
  (* each resource against the parameter it is given to *)
  let binds = ref [] in
  let nparams = List.length params in
  let changes = ref [] in
  List.iteri (fun i ((a : targ), t, res) ->
      if i < nparams then begin
        let _, pty = List.nth params i in
        if res || has_arrow pty then begin
          let orig = (List.nth args i).a in
          let var_of = match orig.e with XVar v when Hashtbl.mem ctx.info v.vid -> Some v | _ -> None in
          if has_arrow pty then begin
            match a.amode, var_of with
            | MMut, Some v -> changes := (v, pty) :: !changes
            | _ -> err "E0415" orig.l "this parameter changes the state of its resource (%s), which is followed only for a variable passed with mut" (show_ty pty)
          end;
          if ctx.cur <> None && not (match_state tps binds pty t) then begin
            let want = subst (!binds @ base) (arrow_side true pty) in
            match var_of with
            | Some v -> err "E0415" orig.l "'%s' is %s here, and this call takes it as %s" v.vname (show_ty t) (show_ty want)
            | None -> err "E0415" orig.l "this is %s here, and this call takes it as %s" (show_ty t) (show_ty want)
          end
        end
      end) evaluated;
  (* a generic function that a call gives resources is followed for them *)
  let given tys = List.exists (fun t -> holds ctx t) tys in
  (match cl with
   | CFn (u, tys) when given tys -> instance ctx u (List.map (tsub ctx) tys) e.l
   | CBuiltin (name, tys) when given tys && not (List.mem name linear_builtins) ->
       err "E0410" e.l "the built-in %s is not available for a value that holds resources: it could copy one or let one go"
         (match String.index_opt name '@' with Some i -> String.sub name 0 i | None -> name)
   | CTrait (tr, ta, m, self, own) when tr <> "Abandon" && (given ta || given own || holds ctx self) -> (
       match Typecheck.impl_method_in env.rt tr (List.map (tsub ctx) ta) m (tsub ctx self) with
       | Some (f, tys) when List.exists (holds_in env) tys -> instance ctx f tys e.l
       | _ -> ())
   | _ -> ());
  (* the call itself: where it can fail, the function may be left here *)
  let hidden_fail = List.exists (fun i -> let (a : targ), _, _ = List.nth evaluated i in fn_ty_fails (tsub ctx a.a.ty))
      (List.init (max 0 (List.length evaluated - nparams)) (fun k -> nparams + k)) in
  let poly_fail =
    List.exists2 (fun (_, pty) ((a : targ), _, _) ->
        (match repr pty with TFn f -> f.feff.poly | TNamed ("Iter", [ _; x ]) -> (match repr x with TNamed ("#AnyErr", []) -> true | _ -> false) | _ -> false)
        && fn_ty_fails (tsub ctx a.a.ty))
      (List.filteri (fun i _ -> i < List.length evaluated) params)
      (List.filteri (fun i _ -> i < nparams) evaluated) in
  let name = match cl with
    | CFn (u, _) -> (match Hashtbl.find_opt env.tb.fns u with Some sg when sg.sdisplay <> "" -> "the call of " ^ sg.sdisplay | _ -> "this call")
    | CBuiltin (n, _) -> "the call of " ^ (match String.index_opt n '@' with Some i -> String.sub n 0 i | None -> n)
    | CTrait (_, _, m, _, _) -> "the call of " ^ m
    | CClosure _ -> "this call" in
  let aborting =
    (match cl with CClosure f -> ty_aborts (tsub ctx f.ty) | _ -> false)
    || List.exists (fun ((a : targ), _, _) -> ty_aborts (tsub ctx a.a.ty)) evaluated in
  if fails || hidden_fail || poly_fail || aborting then fail_point ctx e.l ~explicit:false ~aborting name;
  (* a state the call changes is changed once it has returned *)
  let noted =
    List.concat_map (fun ((v : var), pty) ->
        let after = subst (!binds @ base) (arrow_side false pty) in
        set ctx v (Live after);
        if ctx.rewrite && Hashtbl.mem env.need_state v.vid then
          [ { st = SAssign ({ root = Hashtbl.find ctx.flags (- v.vid); via = None; path = []; pty = TInt IInt }, int_lit (state_index env v after) e.l); sl = e.l } ]
        else []) !changes in
  let args' = List.map (fun (a, _, _) -> a) evaluated in
  let t = if holds ctx e.ty && (params <> [] || tps <> [] || (match cl with CClosure _ -> true | _ -> false)) then subst (!binds @ base) ret else tsub ctx e.ty in
  match cl, evaluated with
  | CTrait ("Abandon", _, "abandon", _, _), [ (a, at, _) ] ->
      (* the abandon of the type in the state it is in here *)
      if no_abandon env at then
        err "E0413" e.l "this is %s here, a state declared NoAbandon: it cannot be abandoned" (show_ty at);
      env.touched <- true;
      (abandon_call env at a.a, TUnit)
  | _ ->
      let c = re (XCall (cl, args', convs)) in
      if noted = [] then (c, t)
      else begin
        (* the state the call left the resource in is written down as soon as it has returned *)
        match repr e.ty with
        | TUnit | TNever -> (mk (XBlock ({ st = SExpr c; sl = e.l } :: noted, { (unit_e e.l) with ty = e.ty })) e.ty e.l, t)
        | _ ->
            let r = new_var "$call" e.ty false VLocal in
            (mk (XBlock ({ st = SLet (TPVar r, c); sl = e.l } :: noted, mk (XVar r) e.ty e.l)) e.ty e.l, t)
      end

(* A generic function, with its type parameters as a call gave them, resources among them: its
   body is followed as written for those types. What it would do to them that a resource does not
   allow is an error of the call. *)
and instance ctx (u : string) (tys : ty list) (l : loc) =
  let env = ctx.env in
  let key = u ^ "[" ^ String.concat ", " (List.map show_ty tys) ^ "]" in
  if not (Hashtbl.mem env.instances key) then begin
    Hashtbl.replace env.instances key ();
    match Hashtbl.find_opt env.fns u with
    | None -> ()
    | Some tf ->
        let sg = tf.fsig in
        if List.length sg.stparams = List.length tys then begin
          let sub = List.combine (List.map fst sg.stparams) tys in
          let params = List.mapi (fun i v -> match List.nth_opt sg.sparams i with Some (m, _, t, _) -> (v, m, t) | None -> (v, MBorrow, v.vty)) tf.fparams in
          let touched = env.touched in
          (try ignore (run env ~sub ~rewrite:false ~flags:(Hashtbl.create 1) params sg.sret tf.fbody sg.sloc)
           with Error (code, (il : loc), msg) ->
             Hashtbl.remove env.instances key;
             raise (Error (code, l, Printf.sprintf "%s cannot be used with %s: %s (%s:%d)"
                             (if sg.sdisplay = "" then u else sg.sdisplay) (String.concat ", " (List.map show_ty tys)) msg il.file il.line)));
          env.touched <- touched
        end
  end

and block ctx use (e : texpr) (ss : tstmt list) (v : texpr) : texpr * ty =
  match ss with
  | { st = SVar (wv, init); sl } :: rest when Hashtbl.mem with_vars wv.vid -> with_ ctx use e wv init sl rest v
  | _ ->
      push ctx KBlock;
      let ss' = List.concat_map (stmt ctx) ss in
      let v', t = expr ctx use v in
      pop ctx;
      ({ e with e = XBlock (ss', v') }, t)

(* with name = init: body (section 6.5) *)
and with_ ctx use (e : texpr) (wv : var) (init : texpr) sl (rest : tstmt list) (body : texpr) : texpr * ty =
  let env = ctx.env in
  env.touched <- true;
  let init', it = expr ctx Consume init in
  if not (holds_in env it) then
    err "E0410" init.l "with binds a resource, and this is %s; a value that is no resource is bound with let" (show_ty it);
  let w = { wv; wfailed = false; wfail_tys = []; wfail_moved = None } in
  push ctx (KWith w);
  declare ctx wv ~owned:true ~with_:true it sl;
  let flag = new_var (wv.vname ^ "$live") TBool true VLocal in
  let stv = new_var (wv.vname ^ "$state") (TInt IInt) true VLocal in
  Hashtbl.replace ctx.flags wv.vid flag;
  Hashtbl.replace ctx.flags (- wv.vid) stv;
  let rest' = List.concat_map (stmt ctx) rest in
  let body', bt = expr ctx use body in
  let l = e.l in
  let at_end = cleanup ctx l w (match ctx.cur with Some s -> IM.find_opt wv.vid s | None -> None) in
  let at_fail = cleanup_fail ctx l w in
  (* the scope ends: the variable of a with is never left live *)
  (match ctx.scopes with
   | sc :: tl -> (match ctx.cur with Some s -> ctx.cur <- Some (strip s [ sc ]) | None -> ()); ctx.scopes <- tl
   | [] -> assert false);
  if not ctx.rewrite then (e, bt)
  else begin
    let t = body.ty in
    let valueless = match repr t with TUnit | TNever -> true | _ -> false in
    (* the value of the block, then what is done on the way out *)
    let then_ (value : texpr) (cl : tstmt list) : texpr =
      if cl = [] then value
      else if valueless then mk (XBlock ({ st = SExpr value; sl = l } :: cl, { (unit_e l) with ty = t })) t l
      else begin
        let r = new_var "$with" t false VLocal in
        mk (XBlock ({ st = SLet (TPVar r, value); sl = l } :: cl, mk (XVar r) t l)) t l
      end in
    let guarded =
      match w.wfailed with
      | false -> then_ body' at_end
      | true ->
          (* a failure inside the block reaches the arm that abandons, and goes on from there *)
          let rt = TNamed ("Result", [ t; catch_all ]) in
          let r = new_var "$with" t false VLocal and ev = new_var "$failure" catch_all false VLocal in
          let again = { (mk (XFail (mk (XVar ev) catch_all l)) TNever l) with ty = t } in
          mk (XMatch (mk (XTry body') rt l,
                      [ { pat = TPVariant ("Result", [ t; catch_all ], 0, [ TPVar r ]); guard = None; body = then_ (mk (XVar r) t l) at_end };
                        { pat = TPVariant ("Result", [ t; catch_all ], 1, [ TPVar ev ]); guard = None;
                          body = mk (XBlock (at_fail, again)) t l } ])) t l in
    let decls =
      { st = SVar (wv, init'); sl }
      :: (if Hashtbl.mem env.need_flag wv.vid then [ { st = SVar (flag, mk (XLit (LBool true)) TBool l); sl } ] else [])
      @ (if Hashtbl.mem env.need_state wv.vid then [ { st = SVar (stv, int_lit (state_index env wv it) l); sl } ] else [])
      @ rest' in
    ({ e with e = XBlock (decls, guarded) }, bt)
  end

and stmt ctx (s : tstmt) : tstmt list =
  let one st = [ { s with st } ] in
  match s.st with
  | SLet (p, e) ->
      let e', t = expr ctx Consume e in
      if ctx.cur <> None && holds ctx e.ty then begin
        if pat_discards ctx p t then
          err "E0412" s.sl "this pattern gives no name to a resource, which would be let go here; bind it and consume it";
        bind_pat ctx p t ~owned:true s.sl
      end;
      one (SLet (p, e'))
  | SVar (v, e) ->
      let e', t = expr ctx Consume e in
      if ctx.cur <> None && holds ctx e.ty then declare ctx v ~owned:true ~with_:false t s.sl;
      one (SVar (v, e'))
  | SAssign (p, e) ->
      let e', t = expr ctx Consume e in
      let p' = { p with via = Option.map (fun x -> fst (expr ctx Consume x)) p.via;
                        path = List.map (function PIndex i -> PIndex (fst (expr ctx Consume i)) | x -> x) p.path } in
      (match Hashtbl.find_opt ctx.info p.root.vid, ctx.cur with
       | Some rv, Some st ->
           if holds ctx p.pty then begin
             if p.path <> [] || p.via <> None then
               err "E0410" s.sl "assigning here would let go of the resource that the field holds; take the value apart with a pattern and build it again";
             if rv.with_ then err "E0410" s.sl "the resource of a with is not replaced: the block abandons the one it was given";
             if not rv.owned then err "E0410" s.sl "'%s' is lent to this function, which cannot replace the resource it holds" p.root.vname;
             (match IM.find_opt p.root.vid st with
              | Some (Live lt) -> err "E0412" s.sl "'%s' still holds a resource, as %s, which this assignment would let go; consume it first" p.root.vname (show_ty lt)
              | _ -> ());
             set ctx p.root (Live t)
           end else begin
             match IM.find_opt p.root.vid st with
             | Some (Moved m | Maybe (_, m)) -> err "E0302" s.sl "'%s' is used after it was consumed at line %d" p.root.vname m.line
             | _ -> ()
           end
       | _ -> ());
      one (SAssign (p', e'))
  | SExpr e ->
      let e', _ = expr ctx Consume e in
      if ctx.cur <> None && holds ctx e.ty then
        err "E0412" e.l "the resource this gives is let go here; give it a name and consume it, or bind it with with";
      one (SExpr e')
  | SReturn e ->
      let e', t = expr ctx Consume e in
      if ctx.cur <> None && holds ctx ctx.ret && not (ty_equal t (tsub ctx ctx.ret)) then
        err "E0415" e.l "this returns %s, and the function is declared to return %s" (show_ty t) (show_ty (tsub ctx ctx.ret));
      let cl = return_exit ctx s.sl in
      if cl = [] then one (SReturn e')
      else (
        match e'.e with
        | XLit _ -> cl @ one (SReturn e')
        | _ ->
            let r = new_var "$ret" e.ty false VLocal in
            ({ s with st = SLet (TPVar r, e') } :: cl) @ one (SReturn (mk (XVar r) e.ty e.l)))
  | SBreak -> let cl = jump_exit ctx s.sl ~brk:true in cl @ [ s ]
  | SContinue -> let cl = jump_exit ctx s.sl ~brk:false in cl @ [ s ]
  | SWhile (c, b) ->
      let li = { entry = (match ctx.cur with Some st -> st | None -> IM.empty); brk = None; takes = false } in
      let c', _ = expr ctx Consume c in
      let after_cond = ctx.cur in
      push ctx (KLoop li);
      let b', _ = expr ctx Consume b in
      loop_end ctx s.sl li;
      let endless = match c.e with XLit (LBool true) -> true | _ -> false in
      ctx.cur <- join_state ctx s.sl li.brk (if endless then None else after_cond);
      one (SWhile (c', b'))
  | SFor (p, src, b) ->
      let src', et, owned = iter_source ctx src in
      let li = { entry = (match ctx.cur with Some st -> st | None -> IM.empty); brk = None; takes = owned && holds_in ctx.env et } in
      let before = ctx.cur in
      push ctx (KLoop li);
      bind_pat ctx p et ~owned s.sl;
      let b', _ = expr ctx Consume b in
      loop_end ctx s.sl li;
      ctx.cur <- join_state ctx s.sl li.brk before;
      one (SFor (p, src', b'))
  | SAssert (e, m) -> one (SAssert (fst (expr ctx Consume e), m))
  | SAssertFails (t, e) ->
      let e', _, s_ok, s_fail = try_ ctx e in
      ctx.cur <- join_state ctx s.sl s_ok s_fail;
      one (SAssertFails (t, e'))
  | SCheck e -> one (SCheck (fst (expr ctx Consume e)))
  | SLocalFn (v, lam) -> one (SLocalFn (v, lambda ctx s.sl lam))
  | SYield e -> one (SYield (fst (expr ctx Consume e)))
  | SLend e -> one (SLend (fst (expr ctx Borrow e)))

(* One function, a closure or a test: its parameters, then its body. *)
and run env ?(yielding = false) ~sub ~rewrite ~flags (params : (var * mode * ty) list) (ret : ty) (body : texpr) (l : loc) : texpr =
  let ctx = { env; sub; cur = Some IM.empty; scopes = [ { kind = KFun; decl = [] } ]; info = Hashtbl.create 8; flags;
              pending = 0; ret; rewrite; lent_exp = Hashtbl.create 4; yielding } in
  List.iter (fun ((v : var), m, t) ->
      let t = tsub ctx t in
      if holds_in env t then begin
        declare ctx v ~owned:(m = MTake) ~with_:false (arrow_side true t) l;
        if m <> MTake then Hashtbl.replace ctx.lent_exp v.vid (arrow_side true t, arrow_side false t)
      end) params;
  let body', bt = expr ctx Consume body in
  if ctx.cur <> None && holds ctx ret && (match repr body.ty with TNever -> false | _ -> true) && not (ty_equal bt (tsub ctx ret)) then
    err "E0415" body.l "this gives %s, and the function is declared to return %s" (show_ty bt) (show_ty (tsub ctx ret));
  pop ctx;
  body'

(* ---------- the program ---------- *)

(* a state is written Unit, and the effects a program declares leave the effect lists *)
let rec erase (t : ty) : ty =
  match repr t with
  | TNamed (n, _) when is_state_name n -> TUnit
  | TNamed (n, ts) -> TNamed (n, List.map erase ts)
  | TAny (n, ts) -> TAny (n, List.map erase ts)
  | TArray t -> TArray (erase t)
  | TTuple ts -> TTuple (List.map erase ts)
  | TErr ts -> TErr (List.map erase (real_errs ts))
  | TFn f -> TFn (erase_fn f)
  | t -> t

and erase_fn (f : fnty) : fnty =
  { fps = List.map (fun (m, t) -> (m, erase t)) f.fps; fret = erase f.fret;
    feff = { f.feff with errs = List.map erase (real_errs f.feff.errs) } }

let rec erase_e (te : texpr) : texpr =
  let z = erase_e in
  let ev (v : var) = v.vty <- erase v.vty in
  let e =
    match te.e with
    | XLit _ | XNone -> te.e
    | XVar v -> ev v; te.e
    | XFStr ps -> XFStr (List.map z ps)
    | XFnRef (n, ts) -> XFnRef (n, List.map erase ts)
    | XCall (cl, args, convs) ->
        let cl = match cl with
          | CFn (n, ts) -> CFn (n, List.map erase ts)
          | CBuiltin (n, ts) -> CBuiltin (n, List.map erase ts)
          | CTrait (t, ta, m, s, o) -> CTrait (t, List.map erase ta, m, erase s, List.map erase o)
          | CClosure f -> CClosure (z f) in
        XCall (cl, List.map (fun a -> { a with a = z a.a }) args,
               List.map (fun cv -> { cv with cfrom = erase cv.cfrom; cto = erase cv.cto }) convs)
    | XField (b, i, f) -> XField (z b, i, f)
    | XTupleGet (b, i) -> XTupleGet (z b, i)
    | XIndex (a, b) -> XIndex (z a, z b)
    | XSlice (a, b, c) -> XSlice (z a, z b, z c)
    | XTuple es -> XTuple (List.map z es)
    | XArray es -> XArray (List.map z es)
    | XStruct (n, ts, es) -> XStruct (n, List.map erase ts, List.map z es)
    | XVariant (n, ts, i, es) -> XVariant (n, List.map erase ts, i, List.map z es)
    | XIf (a, b, c) -> XIf (z a, z b, z c)
    | XBlock (ss, v) -> XBlock (List.map erase_s ss, z v)
    | XMatch (s, arms) -> XMatch (z s, List.map (fun a -> { pat = erase_p a.pat; guard = Option.map z a.guard; body = z a.body }) arms)
    | XLambda lam -> XLambda (erase_lam lam)
    | XBin (o, a, b) -> XBin (o, z a, z b)
    | XNeg a -> XNeg (z a)
    | XNot a -> XNot (z a)
    | XTry a -> XTry (z a)
    | XConv a -> XConv (z a)
    | XPack a -> XPack (z a)
    | XFail a -> XFail (z a)
    | XComp (b, cs) -> XComp (z b, List.map (fun cp -> { cvar = erase_p cp.cvar; csrc = erase_it cp.csrc; ccond = Option.map z cp.ccond }) cs)
  in
  { te with e; ty = erase te.ty }

and erase_lam lam =
  List.iter (fun (v : var) -> v.vty <- erase v.vty) lam.lparams;
  List.iter (fun (v : var) -> v.vty <- erase v.vty) lam.lcaps;
  { lam with lbody = erase_e lam.lbody; lfn = erase_fn lam.lfn }

and erase_it = function
  | IRange (a, b) -> IRange (erase_e a, erase_e b)
  | IArray (a, m) -> IArray (erase_e a, m)

and erase_p = function
  | TPVar v -> v.vty <- erase v.vty; TPVar v
  | TPLit (l, t) -> TPLit (l, erase t)
  | TPVariant (n, ts, i, ps) -> TPVariant (n, List.map erase ts, i, List.map erase_p ps)
  | TPStruct (n, ts, ps) -> TPStruct (n, List.map erase ts, List.map erase_p ps)
  | TPTuple ps -> TPTuple (List.map erase_p ps)
  | TPArray (ps, rest) -> TPArray (List.map erase_p ps, rest)
  | TPErrType (t, p) -> TPErrType (erase t, erase_p p)
  | TPWild -> TPWild

and erase_s (s : tstmt) : tstmt =
  let st =
    match s.st with
    | SLet (p, e) -> SLet (erase_p p, erase_e e)
    | SVar (v, e) -> v.vty <- erase v.vty; SVar (v, erase_e e)
    | SAssign (p, e) ->
        p.root.vty <- erase p.root.vty;
        SAssign ({ p with via = Option.map erase_e p.via; path = List.map (function PIndex i -> PIndex (erase_e i) | x -> x) p.path; pty = erase p.pty }, erase_e e)
    | SExpr e -> SExpr (erase_e e)
    | SReturn e -> SReturn (erase_e e)
    | SBreak | SContinue -> s.st
    | SWhile (c, b) -> SWhile (erase_e c, erase_e b)
    | SFor (p, it, b) -> SFor (erase_p p, erase_it it, erase_e b)
    | SAssert (e, src) -> SAssert (erase_e e, src)
    | SAssertFails (t, e) -> SAssertFails (erase t, erase_e e)
    | SCheck e -> SCheck (erase_e e)
    | SLocalFn (v, lam) -> v.vty <- erase v.vty; SLocalFn (v, erase_lam lam)
    | SLend e -> SLend (erase_e e)
    | SYield e -> SYield (erase_e e)
  in
  { s with st }

(* A function's parameters as the backends are to see them: those the checker added for the
   handlers of its effects (section 7.4) are parameters like the rest. *)
let erase_sig (sg : fsig) (fparams : var list) : fsig =
  let n = List.length sg.sparams in
  let hidden = List.filteri (fun i _ -> i >= n) fparams in
  let extra = List.map (fun (v : var) -> (MBorrow, v.vname, erase v.vty, None)) hidden in
  let pad l = if l = [] then [] else l @ List.map (fun _ -> false) hidden in
  { sg with sparams = List.map (fun (m, nm, t, d) -> (m, nm, erase t, d)) sg.sparams @ extra; sret = erase sg.sret;
            seff = { sg.seff with errs = List.map erase (real_errs sg.seff.errs) };
            stparams = List.map (fun (p, bs) -> (p, List.map (fun (tr, ta) -> (tr, List.map erase ta)) bs)) sg.stparams;
            suniq = pad sg.suniq; slocal = pad sg.slocal }


let finish (prog : tprog) : tprog =
  Hashtbl.iter (fun _ (d : tdecl) ->
      d.dbody <- (match d.dbody with
          | DStruct fs -> DStruct (List.map (fun f -> { f with fty = erase f.fty }) fs)
          | DData vs -> DData (List.map (fun (v : variant_info) -> { v with vfields = List.map (fun f -> { f with fty = erase f.fty }) v.vfields }) vs)
          | DAlias t -> DAlias (erase t)
          | DBuiltin -> DBuiltin)) prog.decls;
  let fns = Hashtbl.create (Hashtbl.length prog.fns) in
  Hashtbl.iter (fun u (tf : tfn) ->
      List.iter (fun (v : var) -> v.vty <- erase v.vty) tf.fparams;
      Hashtbl.replace fns u { tf with fsig = erase_sig tf.fsig tf.fparams; fbody = erase_e tf.fbody }) prog.fns;
  Hashtbl.iter (fun k (tr : trait_info) ->
      Hashtbl.replace prog.traits k { tr with trmethods_ = List.map (fun (m, sg) -> (m, erase_sig sg [])) tr.trmethods_ }) (Hashtbl.copy prog.traits);
  { prog with fns;
              impls = List.map (fun (im : impl_info) -> { im with itargs_ = List.map erase im.itargs_; ifor_ = erase im.ifor_ }) prog.impls;
              tests = List.map (fun (n, b, l, inputs, cond) ->
                  List.iter (fun (v : var) -> v.vty <- erase v.vty) inputs;
                  (n, erase_e b, l, inputs, Option.map erase_e cond)) prog.tests;
              lambdas = [] }

let check (tb : Typecheck.tables) (prog : tprog) : tprog =
  let resources = Hashtbl.length resource_decls > 0 in
  (* a program with neither is left exactly as it was checked: the pass costs it nothing *)
  if not resources && not !effects_declared then prog
  else begin
    let prog =
      if not resources then prog
      else begin
        (* a type that holds a resource is one: it says so where it is declared *)
        Hashtbl.iter (fun k (d : tdecl) ->
            if not (Hashtbl.mem resource_decls k) then begin
              let fts = match d.dbody with
                | DStruct fs -> List.map (fun f -> f.fty) fs
                | DData vs -> List.concat_map (fun (v : variant_info) -> List.map (fun f -> f.fty) v.vfields) vs
                | _ -> [] in
              if List.exists (Typecheck.holds_resource prog.decls) fts then
                err "E0410" d.dloc "type %s holds a resource, so it is one: declare it `resource type %s`" k k
            end) prog.decls;
        (* what `catch_all` names has a declaration, for whatever walks a type *)
        Hashtbl.replace prog.decls (abort_prefix ^ "any")
          { dname = abort_prefix ^ "any"; dparams = []; dbody = DStruct []; dexport = false; dopen = false; dloc = noloc; dmodule = "core" };
        let env = { tb; decls = prog.decls; rt = Typecheck.rtab_of_prog prog; fns = prog.fns; need_flag = Hashtbl.create 8;
                    need_state = Hashtbl.create 8; state_ix = Hashtbl.create 8;
                    derived = Hashtbl.create 8; new_fns = []; instances = Hashtbl.create 8; touched = false } in
        let follow ?(yielding = false) params ret body l =
          env.touched <- false;
          ignore (run env ~yielding ~sub:[] ~rewrite:false ~flags:(Hashtbl.create 4) params ret body l);
          if env.touched then run env ~yielding ~sub:[] ~rewrite:true ~flags:(Hashtbl.create 4) params ret body l else body in
        let fns = Hashtbl.create (Hashtbl.length prog.fns) in
        (* in the order the functions are written in, so that the first violation reported is
           the first in the program *)
        let one u (tf : tfn) =
          if not (Hashtbl.mem fns u) then begin
            let sg = tf.fsig in
            let params = List.mapi (fun i (v : var) -> match List.nth_opt sg.sparams i with Some (m, _, t, _) -> (v, m, t) | None -> (v, MBorrow, v.vty)) tf.fparams in
            Hashtbl.replace fns u { tf with fbody = follow ~yielding:(List.mem "yield" sg.smods) params sg.sret tf.fbody sg.sloc }
          end in
        List.iter (fun u -> match Hashtbl.find_opt prog.fns u with Some tf -> one u tf | None -> ()) prog.fn_order;
        List.iter (fun (u, tf) -> one u tf)
          (List.sort (fun (_, (a : tfn)) (_, (b : tfn)) -> compare (a.fsig.sloc.file, a.fsig.sloc.line, a.fsig.sloc.col) (b.fsig.sloc.file, b.fsig.sloc.line, b.fsig.sloc.col))
             (Hashtbl.fold (fun u tf acc -> (u, tf) :: acc) prog.fns []));
        let tests = List.map (fun (n, b, l, inputs, cond) -> (n, follow [] TUnit b l, l, inputs, cond)) prog.tests in
        List.iter (fun (n, tf) -> Hashtbl.replace fns n tf) env.new_fns;
        { prog with fns; tests; fn_order = prog.fn_order @ List.rev_map fst env.new_fns }
      end in
    finish prog
  end
