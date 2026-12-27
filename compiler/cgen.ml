(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Passes 10, 13 (naive) and 16: monomorphize, insert counts, emit C11 (sections 9, 11).
   Milestone 1 counting is naive (section 22.1): every local owns one reference and is
   released when its scope ends; every copy into an owning position is a dup. *)

open Syntax
open Types

exception Unsupported = Syntax.Unsupported

let unsupported l fmt = Printf.ksprintf (fun m -> raise (Unsupported (m, l))) fmt

type layout = LInline | LBoxed

type st = {
  prog : tprog;
  fwd : Buffer.t;            (* forward typedefs *)
  typedefs : Buffer.t;       (* inline type definitions, in dependency order *)
  boxed_bodies : Buffer.t;   (* boxed type definitions *)
  protos : Buffer.t;
  helpers : Buffer.t;
  funcs : Buffer.t;
  defined : (string, unit) Hashtbl.t;
  pending_boxed : (ty * string) Queue.t;
  instances : (string, unit) Hashtbl.t;
  queue : (string * string * ty list) Queue.t;
  (* each instance, with the instance whose code first asked for it: its function, the size of its
     type arguments, and the C name of the one that asked ("" for a root) *)
  asked_by : (string, string * int * string) Hashtbl.t;
  compiling : string ref;                (* the C name of the instance whose code is being generated *)
  strlits : (string, string) Hashtbl.t;
  dps : (string * Buffer.t * (texpr -> unit)) option ref;   (* the destination of the function being generated as a loop (section 9.5), and its code *)
  reuse : (string * string * Buffer.t) list ref;   (* cells a match took apart, free for a constructor of the same type: C name, type, and the function's code, which a closure inside it does not share *)
  movable : texpr list ref;              (* the last occurrences of owned variables, which may move them (section 9.2) *)
  pinned : (int, unit) Hashtbl.t;        (* variables something borrows from to the end of their scope: never moved *)
  self_sliced : (int, unit) Hashtbl.t;   (* variables assigned a slice of themselves somewhere *)
  view_vars : (int, unit) Hashtbl.t;     (* variables that hold only views of strings that outlive them *)
  loops : (string, bool) Hashtbl.t;   (* whether a function loops, itself or through a call *)
  in_main : bool ref;                  (* the body being generated is main's *)
  entries : (string, string * string) Hashtbl.t;  (* entry wrappers that main calls: prototype and definition, by instance *)
  entry_defs : (string, string * string) Hashtbl.t;  (* the entry wrapper each instance could have *)
  errtypes : (string, int * ty) Hashtbl.t;
  layouts : (string, layout) Hashtbl.t;
  (* for the checks of noalloc and inplace functions (section 9.6, verify.ml) *)
  marking : bool ref;                    (* the function being generated is one of them *)
  cur : (Syntax.loc * string) ref;       (* the expression whose code is being written *)
  marks : (Buffer.t * int * Syntax.loc * string * bool) list ref;   (* where the code of each expression starts, and whether a loop of the program is around it *)
  explain : bool;                        (* --explain-copies: every function is recorded *)
  profile : bool;                        (* --profile-copies: generated code says which statement it is in *)
  excused : (Buffer.t * int * int) list ref;   (* code left out of the checks: none now that a take argument of an inplace function is unique (section 6.2) *)
  from_take : (int, unit) Hashtbl.t;     (* unused since then *)
  trusted : string list ref;             (* cells for reuse taken from a value known to have no other holder: there for certain *)
  records : Verify.fn_record list ref;
  demoted : (string * int, unit) Hashtbl.t;   (* take parameters passed as read-only ones (section 9.4): function, position *)
  names : (string * string) list ref;    (* every function generated, and its name in the program *)
  debug : bool;
  mutable counter : int;
}

let fresh st prefix = st.counter <- st.counter + 1; Printf.sprintf "%s%d" prefix st.counter

let pr buf fmt = Printf.bprintf buf fmt

(* ---------- names ---------- *)

(* A name chosen in the program, as part of a C name. The C names join their parts with
   an underscore, so a name that has one, or that reads like a part of the scheme (Arr,
   Any, E, Tup2, anything starting with Fn or with a lower-case letter, ...), is spelled out instead: Zq, then the name with Z written ZZ and
   an underscore Zu, and a dot, which a module's path puts in the name of its types and traits, Zd.
   A plain name never starts with Z, so the two kinds cannot meet,
   and two different types or traits always get different C names. *)
let mangle_name n =
  let reserved = [ "Int"; "I8"; "I16"; "I32"; "I64"; "U8"; "U16"; "U32"; "U64"; "Float"; "F32"; "Bool"; "Char"; "Unit";
                   "Str"; "Dur"; "Bytes"; "Arr"; "Fn"; "Err"; "Any"; "E" ] in
  let is_tuple_word =
    String.length n > 3 && String.sub n 0 3 = "Tup"
    && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub n 3 (String.length n - 3))
  in
  let plain =
    n <> "" && n.[0] <> 'Z'
    (* Fn followed by a digest is how a function type is named *)
    && not (String.length n >= 2 && String.sub n 0 2 = "Fn")
    (* a C name is stn_ and the name, and the runtime's own names (stn_header, stn_alloc, ...)
       start with a lower-case letter after it *)
    && not (n.[0] >= 'a' && n.[0] <= 'z')
    && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) n
    && (not (List.mem n reserved)) && not is_tuple_word
  in
  if plain then n
  else
    "Zq" ^ String.concat "" (List.map (function 'Z' -> "ZZ" | '_' -> "Zu" | '.' -> "Zd" | c -> String.make 1 c) (List.init (String.length n) (String.get n)))

(* The C name of a type. Every function type is one C type, so [mangle] gives them all the
   name Fn. [mangle_eff] keeps them apart: where two types must stay different by more
   than their C type, because an impl is chosen by them (the trait arguments of a trait
   value, the type an impl is for, the type arguments of an instance), a function type
   goes into the name whole, through a digest of its parameters with their modes, its
   result and its effects as a set. A trait value's own name always uses it for its trait
   arguments. *)
let rec mangle_with (fine : bool) t =
  let go = mangle_with fine in
  match repr t with
  | TInt k -> ikind_name k
  | TFloat -> "Float" | TF32 -> "F32" | TBool -> "Bool" | TChar -> "Char" | TUnit | TNever -> "Unit"
  | TStr -> "Str" | TDur -> "Dur" | TBytes -> "Bytes"
  | TArray t -> "Arr_" ^ go t ^ "_E"
  | TTuple ts -> Printf.sprintf "Tup%d_%s_E" (List.length ts) (String.concat "_" (List.map go ts))
  | TNamed (n, []) -> mangle_name n
  (* what an Iter can fail with is not part of what it is at run time *)
  | TNamed ("Iter", t :: _) -> "Iter_" ^ go t ^ "_E"
  | TNamed (n, ts) -> mangle_name n ^ "_" ^ String.concat "_" (List.map go ts) ^ "_E"
  | TFn f -> if fine then "Fn" ^ fn_digest f else "Fn"
  | TErr _ -> "Err"
  | TAny (n, ts) -> "Any_" ^ mangle_name n ^ "_" ^ String.concat "_" (List.map (mangle_with true) ts) ^ "_E"
  | TParam p -> failwith ("cgen: unsubstituted type parameter " ^ p)
  | TVar _ -> failwith "cgen: unresolved type variable"

and fn_digest (f : fnty) : string =
  let errs = List.sort compare (List.map (mangle_with true) f.feff.errs) in
  let mode = function MMut -> "mut " | MTake -> "take " | MBorrow -> "" in
  let s =
    Printf.sprintf "(%s)->%s!%b,%b,%s"
      (String.concat "," (List.map (fun (m, t) -> mode m ^ mangle_with true t) f.fps))
      (mangle_with true f.fret) f.feff.io f.feff.poly (String.concat "," errs)
  in
  String.sub (Digest.to_hex (Digest.string s)) 0 16

let mangle t = mangle_with false t
let mangle_eff t = mangle_with true t

let c_ident s =
  String.map (fun ch -> if (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch = '_' then ch else '_') s

(* the member of a method table that holds a trait method: prefixed, since a bare method
   name can be a macro in the C headers (isnan, signbit, ...) *)
let vt_member m = "m_" ^ c_ident m

let c_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun ch ->
      match ch with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | '\r' -> Buffer.add_string b "\\r"
      | ch when Char.code ch < 0x20 || Char.code ch >= 0x7F -> Buffer.add_string b (Printf.sprintf "\\%03o" (Char.code ch))
      | ch -> Buffer.add_char b ch)
    s;
  Buffer.add_char b '"';
  (* "??" trigraph sequences cannot occur: '?' is escaped below *)
  let r = Buffer.contents b in
  String.concat "\\?" (String.split_on_char '?' r)

(* ---------- types ---------- *)

let decl st n = Hashtbl.find st.prog.decls n

let decl_subst st n args = let d = decl st n in (d, List.combine d.dparams args)

let variants st t =
  match repr t with
  | TNamed (n, args) -> (
      let d, s = decl_subst st n args in
      match d.dbody with
      | DData vs -> List.map (fun v -> (v, List.map (fun f -> (f.fname_, subst s f.fty)) v.vfields)) vs
      | _ -> [])
  | _ -> []

let struct_fields st t =
  match repr t with
  | TNamed (n, args) -> (
      let d, s = decl_subst st n args in
      match d.dbody with DStruct fs -> List.map (fun f -> (f.fname_, subst s f.fty)) fs | _ -> [])
  | _ -> []

(* the length of a fixed-size array stands in its type as a name no declaration has: not a data
   type and not a struct *)
let is_data st t = match repr t with TNamed (n, _) -> (match Hashtbl.find_opt st.prog.decls n with Some { dbody = DData _; _ } -> true | _ -> false) | _ -> false
let is_struct st t = match repr t with TNamed (n, _) -> (match Hashtbl.find_opt st.prog.decls n with Some { dbody = DStruct _; _ } -> true | _ -> false) | _ -> false

(* A fixed-size array, Array[T, N] (section 3.6): N elements held by value, a C struct of one
   array. Its element type and its length. *)
let is_fixed (t : ty) = match repr t with TNamed ("FixedArray", [ _; _ ]) -> true | _ -> false
let fixed_of (t : ty) : ty * int =
  match fixed_parts t with
  | Some (et, Some n) -> (et, n)
  | _ -> failwith ("cgen: the length of " ^ show_ty t ^ " is not known")

(* By-value containment edges used for the recursion test of section 3.3. *)
let rec by_value_children st t =
  match repr t with
  | TTuple ts -> ts
  | TNamed ("FixedArray", [ et; _ ]) -> [ et ]
  | TNamed _ when is_struct st t -> List.map snd (struct_fields st t)
  | TNamed _ when is_data st t -> List.concat_map (fun (_, fs) -> List.map snd fs) (variants st t)
  | _ -> []

let rec size_of st t =
  match repr t with
  | TInt k -> ikind_bits k / 8
  | TFloat | TDur | TBytes -> 8
  | TF32 | TChar -> 4
  | TBool | TUnit | TNever -> 1
  | TArray _ | TFn _ | TNamed ("Iter", _) -> 8
  | TStr | TErr _ | TAny _ -> 16
  | TTuple ts -> List.fold_left (fun a t -> a + max 8 (size_of st t)) 0 ts
  | TNamed ("FixedArray", [ et; _ ]) -> (match fixed_parts t with Some (_, Some n) -> n * max 1 (size_of st et) | _ -> 8)
  | TNamed _ when is_struct st t -> List.fold_left (fun a (_, t) -> a + max 1 (size_of st t)) 0 (struct_fields st t)
  | TNamed _ when is_data st t -> if layout st t = LBoxed then 8 else 1 + payload_size st t
  | _ -> 8

and payload_size st t =
  List.fold_left (fun a (_, fs) -> max a (List.fold_left (fun a (_, t) -> a + max 1 (size_of st t)) 0 fs)) 0 (variants st t)

and layout st t : layout =
  let key = mangle t in
  match Hashtbl.find_opt st.layouts key with
  | Some l -> l
  | None ->
      (* provisional: assume boxed while deciding, so recursion terminates *)
      Hashtbl.replace st.layouts key LBoxed;
      let rec reaches seen u =
        let k = mangle u in
        if List.mem k seen then false
        else
          List.exists (fun c -> mangle c = key || reaches (k :: seen) c) (by_value_children st u)
      in
      let recursive = reaches [] t in
      let l =
        if recursive then LBoxed
        else if payload_size st t > 16 then LBoxed
        else LInline
      in
      Hashtbl.replace st.layouts key l;
      l

let sig_can_fail_sg (sg : fsig) =
  sg.seff.errs <> [] || List.exists (fun (_, _, t, _) -> match repr t with TFn f -> f.feff.poly | _ -> false) sg.sparams

let rec needs_rc st t =
  match repr t with
  | TStr | TArray _ | TFn _ | TErr _ | TAny _ -> true
  | TNamed (("Map" | "Set" | "Iter" | "Pool"), _) -> true
  | TTuple ts -> List.exists (needs_rc st) ts
  | TNamed ("FixedArray", [ et; _ ]) -> needs_rc st et
  | TNamed _ when is_struct st t -> List.exists (fun (_, t) -> needs_rc st t) (struct_fields st t)
  | TNamed _ when is_data st t -> layout st t = LBoxed || List.exists (fun (_, fs) -> List.exists (fun (_, t) -> needs_rc st t) fs) (variants st t)
  | _ -> false

let rec cty st t : string =
  match repr t with
  | TInt IInt | TInt I64 -> "int64_t"
  | TInt I8 -> "int8_t" | TInt I16 -> "int16_t" | TInt I32 -> "int32_t"
  | TInt U8 -> "uint8_t" | TInt U16 -> "uint16_t" | TInt U32 -> "uint32_t" | TInt U64 -> "uint64_t"
  | TFloat -> "double" | TF32 -> "float" | TBool -> "uint8_t" | TChar -> "uint32_t"
  | TUnit | TNever -> "StnUnit"
  | TStr -> "StnStr"
  | TDur | TBytes -> "int64_t"
  | TArray _ -> "StnArray*"
  | TNamed (("Map" | "Set"), _) -> "StnMap*"
  | TNamed ("Pool", _) -> "StnPool*"
  | TNamed ("Ref", _) -> "stn_ref"
  | TFn _ -> "StnClosure*"
  | TNamed ("Iter", _) -> "StnIter*"
  | TErr _ -> "StnError"
  | TTuple _ | TNamed _ | TAny _ -> ensure_type st t; "stn_" ^ mangle t
  | TParam p -> failwith ("cgen: type parameter " ^ p)
  | TVar _ -> failwith "cgen: type variable"

and fname f = "f_" ^ c_ident f

and ensure_type st t =
  let m = mangle t in
  if not (Hashtbl.mem st.defined m) then begin
    Hashtbl.replace st.defined m ();
    match repr t with
    | TTuple ts ->
        let fields = List.mapi (fun i t -> Printf.sprintf "%s f%d;" (cty st t) i) ts in
        pr st.typedefs "typedef struct { %s } stn_%s;\n" (String.concat " " fields) m;
        emit_helpers st t
    | TNamed ("FixedArray", _) ->
        (* the elements side by side, in a struct so that C copies and passes it as one value *)
        let et, n = fixed_of t in
        pr st.typedefs "typedef struct { %s d[%d]; } stn_%s;\n" (cty st et) (max 1 n) m;
        emit_helpers st t
    | TAny (tr, ta) ->
        (* two words: the counted box and the method table (section 3.4) *)
        let info = Hashtbl.find st.prog.traits tr in
        let s = List.combine info.trparams ta in
        (* the two-word type comes first: a method's types may refer back to it *)
        pr st.typedefs "typedef struct StnVt_%s StnVt_%s;\ntypedef struct { StnAnyBox* box; const StnVt_%s* vt; } stn_%s;\n" m m m m;
        let members =
          List.map
            (fun (m, (sg : fsig)) ->
              let ps = List.map (fun (md, _, pt, _) -> match md with MMut -> cty st (subst s pt) ^ "*" | _ -> cty st (subst s pt)) (List.tl sg.sparams) in
              let ps = String.concat "" (List.map (fun p -> ", " ^ p) ps) in
              let ret = cty st (subst s sg.sret) in
              if sig_can_fail_sg sg then Printf.sprintf "uint8_t (*%s)(%s*, StnError*, StnAnyBox*%s);" (vt_member m) ret ps
              else Printf.sprintf "%s (*%s)(StnAnyBox*%s);" ret (vt_member m) ps)
            info.trmethods_
        in
        (* the table body goes with the prototypes, after every aggregate it mentions *)
        pr st.protos "struct StnVt_%s { %s };\n" m (if members = [] then "uint8_t _empty;" else String.concat " " members);
        emit_helpers st t
    | TNamed _ when is_struct st t ->
        let fs = struct_fields st t in
        let fields = List.map (fun (n, t) -> Printf.sprintf "%s %s;" (cty st t) (fname n)) fs in
        let fields = if fields = [] then [ "uint8_t _empty;" ] else fields in
        pr st.typedefs "typedef struct { %s } stn_%s;\n" (String.concat " " fields) m;
        emit_helpers st t
    | TNamed _ when is_data st t -> (
        match layout st t with
        | LInline ->
            let vs = variants st t in
            let members =
              List.filter_map
                (fun ((v : variant_info), fs) ->
                  if fs = [] then None
                  else Some (Printf.sprintf "struct { %s } %s;" (String.concat " " (List.mapi (fun i (_, t) -> Printf.sprintf "%s f%d;" (cty st t) i) fs)) (c_ident v.vname_)))
                vs
            in
            if members = [] then pr st.typedefs "typedef struct { uint8_t tag; } stn_%s;\n" m
            else pr st.typedefs "typedef struct { uint8_t tag; union { %s } u; } stn_%s;\n" (String.concat " " members) m;
            emit_helpers st t
        | LBoxed ->
            pr st.fwd "typedef struct box_%s* stn_%s;\n" m m;
            Queue.add (t, m) st.pending_boxed)
    | _ -> ()
  end

and flush_boxed st =
  while not (Queue.is_empty st.pending_boxed) do
    let t, m = Queue.pop st.pending_boxed in
    let vs = variants st t in
    let members =
      List.filter_map
        (fun ((v : variant_info), fs) ->
          if fs = [] then None
          else Some (Printf.sprintf "struct { %s } %s;" (String.concat " " (List.mapi (fun i (_, t) -> Printf.sprintf "%s f%d;" (cty st t) i) fs)) (c_ident v.vname_)))
        vs
    in
    pr st.boxed_bodies "struct box_%s { stn_header h; union { %s } u; };\n" m
      (if members = [] then "uint8_t _empty;" else String.concat " " members);
    emit_helpers st t
  done

(* dup_M / drop_M and the element operations used by arrays *)
and emit_helpers st t =
  let m = mangle t in
  let c = "stn_" ^ m in
  if needs_rc st t then begin
    pr st.protos "static inline %s dup_%s(%s x);\nstatic inline void drop_%s(%s x);\n" c m c m c;
    match repr t with
    | TAny _ ->
        pr st.helpers "static inline %s dup_%s(%s x) { stn_dup(x.box); return x; }\n" c m c;
        pr st.helpers "static inline void drop_%s(%s x) { stn_any_drop(x.box); }\n" m c
    | TTuple ts ->
        pr st.helpers "static inline %s dup_%s(%s x) { %s return x; }\n" c m c
          (String.concat " " (List.mapi (fun i t -> if needs_rc st t then dup_stmt st t (Printf.sprintf "x.f%d" i) else "") ts));
        pr st.helpers "static inline void drop_%s(%s x) { %s }\n" m c
          (String.concat " " (List.mapi (fun i t -> if needs_rc st t then drop_stmt st t (Printf.sprintf "x.f%d" i) else "") ts))
    | TNamed ("FixedArray", _) ->
        let et, n = fixed_of t in
        pr st.helpers "static inline %s dup_%s(%s x) { for (int i = 0; i < %d; i++) { %s } return x; }\n" c m c n (dup_stmt st et "x.d[i]");
        pr st.helpers "static inline void drop_%s(%s x) { for (int i = 0; i < %d; i++) { %s } }\n" m c n (drop_stmt st et "x.d[i]")
    | TNamed _ when is_struct st t ->
        let fs = struct_fields st t in
        pr st.helpers "static inline %s dup_%s(%s x) { %s return x; }\n" c m c
          (String.concat " " (List.map (fun (n, t) -> if needs_rc st t then dup_stmt st t ("x." ^ fname n) else "") fs));
        pr st.helpers "static inline void drop_%s(%s x) { %s }\n" m c
          (String.concat " " (List.map (fun (n, t) -> if needs_rc st t then drop_stmt st t ("x." ^ fname n) else "") fs))
    | TNamed _ when layout st t = LInline ->
        let arms f =
          String.concat " "
            (List.map
               (fun ((v : variant_info), fs) ->
                 let body = String.concat " " (List.mapi (fun i (_, t) -> if needs_rc st t then f t (Printf.sprintf "x.u.%s.f%d" (c_ident v.vname_) i) else "") fs) in
                 if body = "" then "" else Printf.sprintf "case %d: %s break;" v.vindex body)
               (variants st t))
        in
        pr st.helpers "static inline %s dup_%s(%s x) { switch (x.tag) { %s default: break; } return x; }\n" c m c (arms (dup_stmt st));
        pr st.helpers "static inline void drop_%s(%s x) { switch (x.tag) { %s default: break; } }\n" m c (arms (drop_stmt st))
    | TNamed _ ->
        (* boxed: one release function per type (section 11.2). The last field of each variant
           that holds a value of this same type is not released by a call: the function goes
           round again on it, so a long list is freed in constant stack (section 9.7). Fields
           before it are released by calls, so a tree still uses stack for its other branches. *)
        pr st.protos "static void release_%s(void* p);\n" m;
        let arms =
          String.concat " "
            (List.map
               (fun ((v : variant_info), fs) ->
                 let last_self =
                   List.fold_left (fun acc (i, (_, ft)) -> if repr ft = repr t || mangle ft = m then Some i else acc) None
                     (List.mapi (fun i f -> (i, f)) fs) in
                 let body =
                   String.concat " "
                     (List.mapi (fun i (_, ft) ->
                          let f = Printf.sprintf "x->u.%s.f%d" (c_ident v.vname_) i in
                          if Some i = last_self then Printf.sprintf "next = %s;" f
                          else if needs_rc st ft then drop_stmt st ft f else "") fs) in
                 if body = "" then "" else Printf.sprintf "case %d: %s break;" v.vindex body)
               (variants st t))
        in
        pr st.helpers
          "static void release_%s(void* p) { if (stn_release_enter(p, release_%s)) return; for (;;) { %s x = (%s)p; %s next = NULL; switch (x->h.tag) { %s default: break; } stn_free(p); if (next == NULL || ((uintptr_t)next & 1)) break; stn_header* h = (stn_header*)next; if (h->flags != 0) { stn_drop(next, release_%s); break; } STN_CHECK_HEADER(next); STN_COUNT_OP(); if (--h->rc != 0) break; if (--stn_release_left < 0) { stn_release_defer(next, release_%s); break; } p = next; } stn_release_leave(); }\n"
          m m c c c arms m m;
        pr st.helpers "static inline %s dup_%s(%s x) { stn_dup(x); return x; }\n" c m c;
        pr st.helpers "static inline void drop_%s(%s x) { stn_drop(x, release_%s); }\n" m c m
    | _ -> ()
  end

and dup_stmt st t e =
  match repr t with
  (* a Str is assigned its duplicate: the duplicate of a view is a buffer of its own *)
  | TStr -> Printf.sprintf "%s = stn_str_dup(%s);" e e
  | TArray _ | TFn _ | TNamed (("Map" | "Set" | "Iter" | "Pool"), _) -> Printf.sprintf "stn_dup(%s);" e
  | TErr _ -> Printf.sprintf "stn_error_dup(%s);" e
  | _ -> ensure_type st t; Printf.sprintf "%s = dup_%s(%s);" e (mangle t) e

and drop_stmt st t e =
  match repr t with
  | TNamed ("__cell", [ ct_ ]) -> Printf.sprintf "stn_drop(%s, release_cell_%s);" e (mangle ct_)
  | TNamed ("__unbusy", _) -> Printf.sprintf "%s->busy = 0;" e
  (* a cell that no constructor took over *)
  | TNamed ("__token", _) -> Printf.sprintf "if (%s) stn_free(%s);" e e
  | TNamed ("__array_length", _) -> e ^ ";"
  (* a closure built in the stack frame (section 10.2): what it captured is released, and there is no block to free *)
  | TNamed ("__stack_cell", [ ct_ ]) ->
      (if st.debug then Printf.sprintf "if (%s->h.rc != 1) stn_trap(\"compiler bug\", \"\", 0, 0, \"a cell kept on the stack was kept\"); " e else "")
      ^ (if needs_rc st ct_ then drop_stmt st ct_ (e ^ "->value") else "")
  | TNamed ("__stack_any", [ at ]) ->
      (if st.debug then Printf.sprintf "if (%s->h.rc != 1) stn_trap(\"compiler bug\", \"\", 0, 0, \"a trait value boxed on the stack was kept\"); " e else "")
      ^ (if needs_rc st at then drop_stmt st at (Printf.sprintf "(*(%s*)%s->data)" (cty st at) e) else "")
  | TNamed ("__stack_closure", [ TNamed (name, _) ]) -> Printf.sprintf "%s_unbind(%s);" name e
  (* the mark of a scope that put values on the value stack: they are all given back at once *)
  | TNamed ("__vs_mark", _) -> Printf.sprintf "stn_vs_release(%s);" e
  | TNamed (("__stack_array" | "__grown_array"), _) ->
      if st.debug then Printf.sprintf "if (%s->h.rc != 1) stn_trap(\"compiler bug\", \"\", 0, 0, \"an array kept on the stack was kept\");" e else ""
  | TStr -> Printf.sprintf "STN_STR_DROP(%s);" e
  | TArray _ -> Printf.sprintf "stn_drop(%s, stn_array_release);" e
  | TNamed (("Map" | "Set"), _) -> Printf.sprintf "stn_drop(%s, stn_map_release);" e
  | TNamed ("Pool", _) -> Printf.sprintf "stn_drop(%s, stn_pool_release);" e
  | TFn _ -> Printf.sprintf "stn_closure_drop(%s);" e
  | TNamed ("Iter", _) -> Printf.sprintf "stn_iter_drop(%s);" e
  | TErr _ -> Printf.sprintf "stn_error_drop(%s);" e
  | _ -> ensure_type st t; Printf.sprintf "drop_%s(%s);" (mangle t) e

(* the statement whose code is being written, for an error about a copy it would make *)
let stmt_loc : Syntax.loc option ref = ref None

(* A for loop over a call of a yielding function that is in sight is written with the function's
   body in place of the loop and the loop's body in place of its yield (section 10.6): no
   iterator is made. [inl_ctx] is the function being written this way, if any: its label, and
   what to write at its yield, given the value. [inl_stack] are the functions so written around
   this point, which are not written into themselves. [inl_lazy] are parameters of such a
   function that stand for a call written the same way where the function loops over them, and
   [known_code] those that are a closure written at the call, by the name of its code. *)
type inl = { ibrk : string; iyield : texpr -> unit; ibody : texpr; iouter : inl option }
let inl_ctx : inl option ref = ref None
let inl_stack : string list ref = ref []
(* The functions of the program being generated, for what looks into the bodies a loop calls. *)
let unroll_fns : (string, tfn) Hashtbl.t ref = ref (Hashtbl.create 1)
(* every function written in place around this point, the bodies of their loops included: the
   variables of a function are named once, so it is not written inside itself there either *)
let inl_open : string list ref = ref []
type lazy_gen = { lu : string; ltys : ty list; largs : lazy_arg list }
and lazy_arg = LVal of string * ty | LCode of string * string * ty | LGen of lazy_gen
let inl_lazy : (int, lazy_gen) Hashtbl.t = Hashtbl.create 8
let known_code : (int, string) Hashtbl.t = Hashtbl.create 8
(* An instance written for closures given at the call (see call_instance): by the instance, the
   parameters that are such a closure, each with the name of its code *)
let spec_codes : (string, (int * string) list) Hashtbl.t = Hashtbl.create 16
(* the instances written for the function that yields which a parameter is given at the call
   (see spec_instance), by instance: the parameter's position and that function's instance *)
let spec_producers : (string, (int * string) list) Hashtbl.t = Hashtbl.create 16
(* a parameter, or the variable a loop reads it through, that likely holds an iterator of a known
   instance: stn_iter_next_as asks that instance by name when it does *)
let known_producer : (int, string) Hashtbl.t = Hashtbl.create 16
(* the instances written for nonnegative integer arguments of known bounds (see spec_instance), by
   instance: the parameter's position and its bound; and, while one is compiled, the bounds of its
   parameters, which start the function's natural_max *)
let spec_bounds : (string, (int * int64) list) Hashtbl.t = Hashtbl.create 16
let instance_bounds : (int * int64) list ref = ref []
(* how many instances for bounds each function has: two at most, so that calls with many different
   bounds do not copy a function many times *)
let bounded_copies : (string, int) Hashtbl.t = Hashtbl.create 8
(* Names for the length of an array that cannot change, by the variable: the array's; and the
   variables of loops over a range from a nonnegative start to such a length, by the variable: the
   array it is a good index of, which is then read without a check of the index. *)
let len_names : (int, int) Hashtbl.t = Hashtbl.create 8
let index_below : (int, int) Hashtbl.t = Hashtbl.create 8
(* an array whose length cannot change while it is in scope: one never assigned, nor lent as mut *)
let fixed_array (v : var) = not v.vmut && not v.vcell && v.vkind <> VParam MMut
(* the instance the last call written called *)
let last_instance = ref ""
(* The parameters of the function being compiled that are closures, by their C name: the code of
   each is read once, where the function starts, into a local of that name with _code after it. A
   closure does not change, and a call that reads the code from the block each time cannot be
   seen through once the block's address has been handed to a call. *)
let code_locals : (string, unit) Hashtbl.t = Hashtbl.create 8
let last_closure : string ref = ref ""
(* the calls of one chain that are to be written in place, while its arguments are evaluated *)
let fuse_pending : string list ref = ref []

(* A yielding function that yields from itself is run through as a plain function when a for
   loop runs over a call of it: [each_names] are the instances compiled that way, [each_fn] the
   code of the one being compiled, and [each_bodies] the code of loop bodies written as functions
   for them to call, each with the type its enclosing function returns. *)
let each_names : (string, unit) Hashtbl.t = Hashtbl.create 8
(* the copies of builders that make their result in the caller's region (Escape.builders) *)
let region_names : (string, unit) Hashtbl.t = Hashtbl.create 8
(* set while such a copy is written: its region sites allocate on the value stack, and it takes no
   mark of its own, since a cell of the result made while a mark is held would go when the mark is
   released *)
let region_entry = ref false
(* the call that the statement being written binds to a name in a region *)
let region_next : texpr option ref = ref None
let region_taken = ref false   (* and whether it was written as a call of the copy *)
(* While a value given to a name that holds data built here (Escape.built_here) is written: the
   expressions of it that are built on the value stack (Escape.spine_nodes), and whether the one
   being written is reached from the value through others of them. Anything else, inside it or not,
   is built as usual. *)
let spine_nodes : texpr list ref = ref []
let spine_ok = ref false
let built_spine (e : texpr) = !spine_ok && List.memq e !spine_nodes
let each_fn : Buffer.t option ref = ref None
let each_bodies : (Buffer.t * ty) list ref = ref []

(* the variable a for loop makes for the call of a yielding function it runs over: which function
   that is, so that the loop asks it for its values by name and the C compiler can see into it *)
let gen_known : (int, string) Hashtbl.t = Hashtbl.create 16

(* whether a value of the type holds an iterator anywhere in it: such a value cannot have a second
   holder either, or the two would advance one iterator between them *)
let holds_iter st (t : ty) : bool =
  let seen = Hashtbl.create 8 in
  let rec go t =
    match repr t with
    | TNamed ("Iter", _) -> true
    | TArray e -> go e
    | TTuple ts -> List.exists go ts
    | TNamed ("FixedArray", [ et; _ ]) -> go et
    | TNamed (("Map" | "Set" | "Pool"), args) -> List.exists go args
    | TNamed _ as t when is_struct st t || is_data st t ->
        let k = mangle t in
        if Hashtbl.mem seen k then false
        else begin
          Hashtbl.replace seen k ();
          if is_struct st t then List.exists (fun (_, ft) -> go ft) (struct_fields st t)
          else List.exists (fun (_, fs) -> List.exists (fun (_, ft) -> go ft) fs) (variants st t)
        end
    | _ -> false in
  go t

(* an operation that makes more than one of each element it is given, where an element holds an
   iterator: each would be the same iterator *)
let no_iter_copies st (t : ty) (what : string) =
  if holds_iter st t then
    raise (Syntax.Error ("E0331", (match !stmt_loc with Some l -> l | None -> fst !(st.cur)),
      Printf.sprintf "%s would copy an iterator: a value of type %s holds one, and an iterator has one holder" what (show_ty t)))

let dup_expr st t e =
  if not (needs_rc st t) then e
  else if (match repr t with TNamed ("Iter", _) -> false | _ -> true) && holds_iter st t then
    raise (Syntax.Error ("E0331", (match !stmt_loc with Some l -> l | None -> fst !(st.cur)),
      Printf.sprintf "a value that holds an iterator cannot be copied: this %s is used again after this, or is only lent. Hand it over at its last use, or take the iterator out of it" (show_ty t)))
  else
    match repr t with
    | TStr -> Printf.sprintf "stn_str_dup(%s)" e
    (* two holders of one iterator would each see the other's values go missing *)
    | TNamed ("Iter", _) ->
        raise (Syntax.Error ("E0331", (match !stmt_loc with Some l -> l | None -> fst !(st.cur)),
          "an iterator cannot be copied: it is used again after this, or it is a parameter that is only lent. Hand it over at its last use, declare the parameter 'take', or make a second iterator"))
    | TArray _ | TFn _ | TNamed (("Map" | "Set" | "Pool"), _) -> Printf.sprintf "(stn_dup(%s), %s)" e e
    | TErr _ -> Printf.sprintf "stn_error_dup(%s)" e
    | _ -> Printf.sprintf "dup_%s(%s)" (mangle t) e

let elem_ops st t =
  let m = mangle t in
  let name = "ops_" ^ m in
  if not (Hashtbl.mem st.defined name) then begin
    Hashtbl.replace st.defined name ();
    let c = cty st t in
    if needs_rc st t then begin
      pr st.protos "static void eldup_%s(void* p);\nstatic void eldrop_%s(void* p);\n" m m;
      pr st.helpers "static void eldup_%s(void* p) { %s }\n" m (dup_stmt st t (Printf.sprintf "(*(%s*)p)" c));
      pr st.helpers "static void eldrop_%s(void* p) { %s }\n" m (drop_stmt st t (Printf.sprintf "(*(%s*)p)" c));
      pr st.protos "static const StnElemOps %s;\n" name;
      pr st.helpers "static const StnElemOps %s = { sizeof(%s), eldup_%s, eldrop_%s };\n" name c m m
    end else begin
      pr st.protos "static const StnElemOps %s;\n" name;
      pr st.helpers "static const StnElemOps %s = { sizeof(%s), NULL, NULL };\n" name c
    end
  end;
  "&" ^ name

(* The prelude's sort_by in C for one element type, once per type, and once per comparison where the
   call names it (`code`): then the comparison is called by name and the C compiler writes it in.
   A stable quicksort: the elements are partitioned around the median of three, out of place into a
   scratch block of the same length and back, keeping their order on each side; a pivot that is not
   after the pivot of the partition it came from is equal to it, and the elements equal to it are
   then put aside at once, done. Runs of sixteen or fewer are sorted by insertion, and a recursion
   deeper than twice the bits of the length goes over to a merge sort. Elements are moved as they
   are, bytes and all: every one stays in the array, so no count changes. The comparisons only read
   the array: what is written while a partition compares goes to the scratch block, and the array
   is written after. When a comparison fails, the array therefore holds each of its elements once
   (an element held out by an insertion goes back to its gap, and a merge puts back what it put
   aside), and the failure goes on. The interpreter takes the same steps (Interp.sort_by_as_built). *)
let sortby_helper ?code st elt =
  let m = mangle elt in
  let name = "sortby_" ^ m ^ (match code with Some c -> "__" ^ c | None -> "") in
  if not (Hashtbl.mem st.defined name) then begin
    Hashtbl.replace st.defined name ();
    let c = cty st elt in
    let call x y = match code with
      (* the comparison named: the C compiler can write it into the sort *)
      | Some cf -> Printf.sprintf "%s(clo, &r, err, %s, %s)" cf x y
      (* as every call of a closure is written, a cast of its code, which the checks of section 9.6
         read as a call through a pointer *)
      | None -> Printf.sprintf "((uint8_t (*)(StnClosure*, uint8_t*, StnError*, %s, %s))before_code)(clo, &r, err, %s, %s)" c c x y in
    (* `CMP(x, y, out)`: out = before(x, y), or the failure returned *)
    let cmp x y out fail = Printf.sprintf "{ uint8_t r; if (%s) { %s return 1; } %s = r; }" (call x y) fail out in
    let args = "StnClosure* clo, void* before_code, StnError* err" and pass = "clo, before_code, err" in
    let p fmt = pr st.helpers fmt in
    pr st.protos "static uint8_t %s(%s* a, size_t n, %s* sc, %s);\n" name c c args;
    (* insertion *)
    p "static uint8_t %s_ins(%s* a, size_t n, %s) {\n" name c args;
    p "  for (size_t i = 1; i < n; i++) {\n    %s x = a[i]; size_t j = i;\n" c;
    p "    while (j > 0) { uint8_t b; %s if (!b) break; a[j] = a[j - 1]; j--; }\n" (cmp "x" "a[j - 1]" "b" "a[j] = x;");
    p "    a[j] = x;\n  }\n  return 0;\n}\n";
    (* merge sort with half the length aside *)
    p "static uint8_t %s_merge(%s* a, size_t n, %s* buf, %s) {\n" name c c args;
    p "  if (n <= 16) return %s_ins(a, n, %s);\n" name pass;
    p "  size_t mid = n / 2;\n";
    p "  if (%s_merge(a, mid, buf, %s) || %s_merge(a + mid, n - mid, buf, %s)) return 1;\n" name pass name pass;
    p "  uint8_t b; %s if (!b) return 0;\n" (cmp "a[mid]" "a[mid - 1]" "b" "");
    p "  memcpy(buf, a, mid * sizeof(%s));\n  size_t i = 0, j = mid, k = 0;\n" c;
    p "  while (i < mid && j < n) {\n    %s\n" (cmp "a[j]" "buf[i]" "b" (Printf.sprintf "memcpy(a + k, buf + i, (mid - i) * sizeof(%s));" c));
    p "    if (b) a[k++] = a[j++]; else a[k++] = buf[i++];\n  }\n";
    p "  memcpy(a + k, buf + i, (mid - i) * sizeof(%s));\n  return 0;\n}\n" c;
    (* stable partition, out of place: each element written to both places it could go, one kept *)
    p "static uint8_t %s_part(%s* a, size_t n, %s* sc, const %s* pv, int le, size_t* left, %s) {\n" name c c c args;
    p "  size_t lt = 0; %s* rt = sc + n;\n" c;
    (* which test is decided once, outside the loop *)
    p "  if (le) for (size_t i = 0; i < n; i++) {\n    %s x = a[i]; uint8_t b;\n" c;
    p "    %s b = !b;\n    rt--; sc[lt] = x; *rt = x; lt += b; rt += b;\n  }\n" (cmp "*pv" "x" "b" "");
    p "  else for (size_t i = 0; i < n; i++) {\n    %s x = a[i]; uint8_t b;\n" c;
    p "    %s\n    rt--; sc[lt] = x; *rt = x; lt += b; rt += b;\n  }\n" (cmp "x" "*pv" "b" "");
    p "  memcpy(a, sc, lt * sizeof(%s));\n" c;
    p "  for (size_t i = 0; i < n - lt; i++) a[lt + i] = sc[n - 1 - i];\n";
    p "  *left = lt;\n  return 0;\n}\n";
    (* the quicksort *)
    p "static uint8_t %s_qs(%s* a, size_t n, %s* sc, const %s* anc, int depth, %s) {\n" name c c c args;
    p "  while (n > 16) {\n";
    p "    if (depth == 0) return %s_merge(a, n, sc, %s);\n    depth--;\n" name pass;
    p "    const %s* x = &a[n / 4]; const %s* y = &a[n / 2]; const %s* z = &a[3 * n / 4]; const %s* m; uint8_t b;\n" c c c c;
    p "    %s\n" (cmp "*y" "*x" "b" "");
    p "    if (b) { %s if (b) m = y; else { %s m = b ? z : x; } }\n" (cmp "*z" "*y" "b" "") (cmp "*z" "*x" "b" "");
    p "    else { %s if (b) m = x; else { %s m = b ? z : y; } }\n" (cmp "*z" "*x" "b" "") (cmp "*z" "*y" "b" "");
    p "    %s pv = *m; size_t l;\n" c;
    p "    if (anc) { %s if (!b) {\n" (cmp "*anc" "pv" "b" "");
    p "      /* not after the ancestor: equal to it; those equal go left, in order, and are done */\n";
    p "      if (%s_part(a, n, sc, &pv, 1, &l, %s)) return 1;\n      a += l; n -= l; anc = NULL; continue;\n    } }\n" name pass;
    p "    if (%s_part(a, n, sc, &pv, 0, &l, %s)) return 1;\n" name pass;
    p "    if (%s_qs(a, l, sc, anc, depth, %s)) return 1;\n" name pass;
    p "    return %s_qs(a + l, n - l, sc, &pv, depth, %s);\n  }\n" name pass;
    p "  return %s_ins(a, n, %s);\n}\n" name pass;
    p "static uint8_t %s(%s* a, size_t n, %s* sc, %s) {\n" name c c args;
    p "  int depth = 2 * (64 - __builtin_clzll((unsigned long long)n | 1));\n";
    p "  return %s_qs(a, n, sc, NULL, depth, %s);\n}\n" name pass
  end;
  name

(* tag of a data value *)
(* ---------- uniqueness (section 6.2) ---------- *)

(* whether some type inside t, t itself included, satisfies [p]: through elements, fields and the
   fields of variants, each named type looked into once *)
let type_exists st (p : ty -> bool) (t : ty) : bool =
  let seen = Hashtbl.create 8 in
  let rec go t =
    let t = repr t in
    p t
    || (match t with
        | TArray et -> go et
        | TTuple ts -> List.exists go ts
        | TNamed ("FixedArray", [ et; _ ]) -> go et
        | TNamed (("Map" | "Set" | "Pool"), args) -> List.exists go args
        | TNamed _ when is_struct st t || is_data st t ->
            let k = mangle t in
            if Hashtbl.mem seen k then false
            else (Hashtbl.replace seen k (); List.exists go (by_value_children st t))
        | _ -> false) in
  go t

(* A block of its own that a write can change or a constructor can use again: an array, a map, a
   set, or a boxed value of a data type. A value is unique when no such block in it has another
   holder. Strings, closures, `any` values and errors cannot be written through a reference, so
   uniqueness does not look inside them. *)
let is_box st (t : ty) =
  match repr t with
  | TArray _ | TNamed (("Map" | "Set" | "Pool"), _) -> true
  | TNamed _ as t when is_data st t -> layout st t = LBoxed
  | _ -> false

let boxy st t = type_exists st (is_box st) t

(* holds something that can run code or carry any value: what it is given it may keep *)
let has_code st t = type_exists st (fun t -> match t with TFn _ | TAny _ | TErr _ | TNamed ("Iter", _) -> true | _ -> false) t

(* no block inside another: what a function given only this can leave shared is this alone *)
let flat st t =
  let t = repr t in
  match t with
  | TArray et -> not (boxy st et)
  | TNamed (("Map" | "Set" | "Pool"), args) -> not (List.exists (boxy st) args)
  | _ -> not (boxy st t)

(* deepcopy_M: a copy of x that shares no block with it (the copy() of section 6.2). x is read, not
   taken. The work is done by deepinto_M(dst, src), which writes the copy of *src to *dst. A value
   of a data type is copied in a loop along the last field of its own type, so a long list is
   copied without a call per cell. Everything else it holds is copied by a call, and those nest
   only STN_COPY_DEPTH deep: past that the place and what belongs there go on a list, and are
   filled in when the nesting has unwound (stn_copy_enter). So the stack a copy needs does not
   grow with the depth of the value, whatever its shape. *)
let rec deep_into st (t : ty) : string =
  ensure_type st t;
  let m = mangle t in
  let name = "deepinto_" ^ m in
  let c = cty st t in
  if not (Hashtbl.mem st.defined name) then begin
    Hashtbl.replace st.defined name ();
    pr st.protos "static void %s(void* dstv, const void* srcv);\n" name;
    (* the copy of the field or element at src, put at dst *)
    let put (ft : ty) dst src =
      if boxy st ft then Printf.sprintf "%s(&%s, &%s);" (deep_into st ft) dst src
      else Printf.sprintf "%s = %s;" dst (dup_expr st ft src) in
    let body =
      match repr t with
      | TArray et ->
          let ec = cty st et in
          Printf.sprintf "StnArray* a = stn_array_clone(*src); %s *dst = a;"
            (if boxy st et then
               (* the clone counted each element once more; the copy takes its place *)
               Printf.sprintf "for (int64_t i = 0; i < a->len; i++) { %s* e = &((%s*)a->data)[i]; %s %s(e, &((%s*)(*src)->data)[i]); }"
                 ec ec (drop_stmt st et "*e") (deep_into st et) ec
             else "")
      | TNamed (("Map" | "Set"), args) ->
          let part off (pt : ty) =
            if boxy st pt then
              let pc = cty st pt in
              Printf.sprintf "{ %s* q = (%s*)(e + m->%s); %s %s(q, o + m->%s); }" pc pc off (drop_stmt st pt "*q") (deep_into st pt) off
            else "" in
          let parts = match args with
            | [ k; v ] -> part "koff" k ^ part "voff" v
            | [ k ] -> part "koff" k
            | _ -> "" in
          (* the clone keeps the order, so the entries of the two are walked side by side *)
          Printf.sprintf "StnMap* m = stn_map_clone(*src); int64_t pos = 0, opos = 0; for (char* e; (e = stn_map_next(m, &pos)) != NULL; ) { const char* o = stn_map_next(*src, &opos); (void)o; %s } *dst = m;" parts
      | TNamed ("Pool", [ et ]) ->
          let ec = cty st et in
          (* the clone counted each element once more; the copy takes its place, slot for slot *)
          Printf.sprintf "StnPool* p = stn_pool_clone(*src); %s *dst = p;"
            (if boxy st et then
               Printf.sprintf "for (uint32_t s = 0; s < p->used; s++) if (STN_POOL_GEN(p, s) & 1) { %s* e = &STN_POOL_ITEM(p, %s, s); %s %s(e, &STN_POOL_ITEM(*src, %s, s)); }"
                 ec ec (drop_stmt st et "*e") (deep_into st et) ec
             else "")
      | TTuple ts ->
          String.concat " " (List.mapi (fun i ft -> put ft (Printf.sprintf "dst->f%d" i) (Printf.sprintf "src->f%d" i)) ts)
      | TNamed ("FixedArray", _) ->
          let et, n = fixed_of t in
          Printf.sprintf "for (int i = 0; i < %d; i++) { %s }" n (put et "dst->d[i]" "src->d[i]")
      | TNamed _ when is_struct st t ->
          String.concat " " (List.map (fun (n, ft) -> put ft ("dst->" ^ fname n) ("src->" ^ fname n)) (struct_fields st t))
      | TNamed _ when layout st t = LInline ->
          let arms = String.concat " "
              (List.map (fun ((v : variant_info), fs) ->
                   if fs = [] then ""
                   else Printf.sprintf "case %d: %s break;" v.vindex
                       (String.concat " " (List.mapi (fun i (_, ft) ->
                            let f = Printf.sprintf "u.%s.f%d" (c_ident v.vname_) i in
                            put ft ("dst->" ^ f) ("src->" ^ f)) fs)))
                  (variants st t)) in
          Printf.sprintf "*dst = *src; switch (src->tag) { %s default: break; }" arms
      | _ ->
          let arms = String.concat " "
              (List.map (fun ((v : variant_info), fs) ->
                   if fs = [] then ""
                   else begin
                     let last_self =
                       List.fold_left (fun acc (i, (_, ft)) -> if mangle ft = m then Some i else acc) None (List.mapi (fun i f -> (i, f)) fs) in
                     Printf.sprintf "case %d: %s break;" v.vindex
                       (String.concat " " (List.mapi (fun i (_, ft) ->
                            let f = Printf.sprintf "u.%s.f%d" (c_ident v.vname_) i in
                            if Some i = last_self then Printf.sprintf "next = x->%s; hole = &n->%s;" f f
                            else put ft ("n->" ^ f) ("x->" ^ f)) fs))
                   end)
                  (variants st t)) in
          Printf.sprintf
            "%s x = *src; for (;;) { if ((uintptr_t)x & 1) { *dst = x; break; } %s n = (%s)stn_alloc(sizeof(struct box_%s)); n->h.tag = x->h.tag; %s next = NULL; %s* hole = NULL; switch (x->h.tag) { %s default: break; } *dst = n; if (hole == NULL) break; dst = hole; x = next; }"
            c c c m c c arms
    in
    pr st.helpers "static void %s(void* dstv, const void* srcv) { if (stn_copy_enter(dstv, srcv, %s)) return; %s* dst = (%s*)dstv; %s const* src = (%s const*)srcv; %s stn_copy_leave(); }\n"
      name name c c c c body
  end;
  name

let deep_copy st (t : ty) (e : string) : string =
  if holds_iter st t then
    raise (Syntax.Error ("E0331", (match !stmt_loc with Some l -> l | None -> fst !(st.cur)),
      Printf.sprintf "a value that holds an iterator cannot be copied, by copy() either: an iterator has one holder (%s)" (show_ty t)))
  else
  if not (boxy st t) then dup_expr st t e
  else begin
    let into = deep_into st t in
    let name = "deepcopy_" ^ mangle t in
    let c = cty st t in
    if not (Hashtbl.mem st.defined name) then begin
      Hashtbl.replace st.defined name ();
      pr st.protos "static %s %s(%s x);\n" c name c;
      pr st.helpers "static %s %s(%s x) { %s r; %s(&r, &x); return r; }\n" c name c c into
    end;
    Printf.sprintf "%s(%s)" name e
  end

let tag_of st t e =
  match layout st t with
  | LInline -> Printf.sprintf "(%s).tag" e
  | LBoxed -> Printf.sprintf "(((uintptr_t)(%s) & 1) ? (int)((uintptr_t)(%s) >> 1) : (int)(%s)->h.tag)" e e e

(* Whether e is variant i. A boxed variant without fields is the number (i << 1) | 1, so it is one
   comparison; one with fields is a pointer, and its tag is read only when another variant has
   fields too. *)
let variant_test st t i e =
  match layout st t with
  | LInline -> Printf.sprintf "(%s).tag == %d" e i
  | LBoxed ->
      let vs = variants st t in
      if snd (List.nth vs i) = [] then Printf.sprintf "((uintptr_t)(%s) == (uintptr_t)%d)" e ((i lsl 1) lor 1)
      else if List.length (List.filter (fun (_, fs) -> fs <> []) vs) = 1 then Printf.sprintf "(((uintptr_t)(%s) & 1) == 0)" e
      else Printf.sprintf "(((uintptr_t)(%s) & 1) == 0 && (%s)->h.tag == %d)" e e i

let variant_field st t (v : variant_info) i e =
  match layout st t with
  | LInline -> Printf.sprintf "(%s).u.%s.f%d" e (c_ident v.vname_) i
  | LBoxed -> Printf.sprintf "(%s)->u.%s.f%d" e (c_ident v.vname_) i

(* ---------- string literals and errors ---------- *)

let str_lit st s =
  match Hashtbl.find_opt st.strlits s with
  | Some n -> n
  | None ->
      let n = fresh st "strlit" in
      Hashtbl.replace st.strlits s n;
      let len = String.length s in
      if len <= 15 then begin
        (* inline: the bytes in two little-endian words, the length in the last byte *)
        let word lo hi =
          let w = ref 0L in
          for i = hi - 1 downto lo do
            let b = if i < len then Char.code s.[i] else if i = 15 then len else 0 in
            w := Int64.logor (Int64.shift_left !w 8) (Int64.of_int b)
          done;
          !w
        in
        (* and for a big-endian target, where the length is the first byte and the bytes follow it *)
        let big lo hi =
          let w = ref 0L in
          for i = lo to hi - 1 do
            let b = if i = 0 then len else if i - 1 < len then Char.code s.[i - 1] else 0 in
            w := Int64.logor (Int64.shift_left !w 8) (Int64.of_int b)
          done;
          !w
        in
        pr st.helpers "#define %s STN_STR_SHORT(UINT64_C(0x%016Lx), UINT64_C(0x%016Lx), UINT64_C(0x%016Lx), UINT64_C(0x%016Lx))\n"
          n (word 0 8) (word 8 16) (big 0 8) (big 8 16)
      end else begin
        pr st.helpers "static struct { stn_header h; int64_t len; char data[%d]; } %s_obj = { { 1, 0, STN_NOCOUNT, 0 }, %d, %s };\n"
          (len + 1) n len (c_string s);
        pr st.helpers "#define %s ((StnStr){ .ptr = %s_obj.data, .w1 = UINT64_C(%d) | STN_STR_HEAP_BIT })\n" n n len
      end;
      n

(* A release function for the heap block at p: drops is what it holds, as C statements. One that
   drops something goes in through stn_release_enter, so that releases cannot nest without bound
   (section 9.7). *)
let release_fn name before drops =
  (* one that drops nothing starts no release, but is a heap block of the budget all the same *)
  if String.trim drops = "" then
    Printf.sprintf "static void %s(void* p) { if (--stn_release_left < 0) { stn_release_defer(p, %s); return; } %s stn_free(p); }\n" name name before
  else Printf.sprintf "static void %s(void* p) { if (stn_release_enter(p, %s)) return; %s %s stn_free(p); stn_release_leave(); }\n" name name before drops

let err_id st t =
  let key = mangle t in
  match Hashtbl.find_opt st.errtypes key with
  | Some (id, _) -> id
  | None ->
      let id = Hashtbl.length st.errtypes + 1 in
      Hashtbl.replace st.errtypes key (id, t);
      let c = cty st t in
      pr st.protos "typedef struct { StnErrBox base; %s value; } errbox_%s;\nstatic StnError errmake_%s(%s v);\n" c key key c;
      Buffer.add_string st.helpers (release_fn ("errbox_release_" ^ key) ""
        (if needs_rc st t then drop_stmt st t (Printf.sprintf "((errbox_%s*)p)->value" key) else ""));
      pr st.helpers "static StnError errmake_%s(%s v) { errbox_%s* b = (errbox_%s*)stn_alloc(sizeof *b); b->base.release = errbox_release_%s; b->value = v; return (StnError){ %d, &b->base }; }\n"
        key c key key key id;
      id

let err_val st t e = Printf.sprintf "(((errbox_%s*)(%s).box)->value)" (mangle t) e

(* ---------- function contexts ---------- *)

type vinfo = VDirect of string | VPtr of string | VCell of string * ty | VCap of string | VCapCell of string * ty

type fkind = FScope | FStmt | FLoop | FTry of string * string | FFun
  | FEach                     (* the body of a loop written as a function of its own, which a yielding function calls *)
  | FGen of string            (* a yielding function written into the loop over it: the label after it *)
  | FInl of string * string   (* the body of that loop, at a yield: the label after the function, and the one after this body *)

type frame = { fk : fkind; mutable owned : (string * ty) list }

type fc = {
  st : st;
  b : Buffer.t;
  mutable ind : int;
  sub : (string * ty) list;
  mutable frames : frame list;
  can_fail : bool;
  ret : ty;
  vars : (int, vinfo) Hashtbl.t;
  self_struct : string option;
  cached : (int, string * string) Hashtbl.t;  (* arrays hoisted for a loop: data and length names *)
  natural_max : (int, int64) Hashtbl.t;  (* proven nonnegative range variables *)
  mutable unique_arrays : int list;
  mutable loop_indices : (texpr * string) list;
  mutable checked_ranges : (int * int64) list; (* array bounds proved at loop entry *)
  mutable unchecked_pops : (int * string) list;    (* exclusive arrays with enough elements for this loop *)
  lend : bool option;                          (* compiling a lend function (lend mut when Some true) *)
}

type r = { c : string; owned : bool }

(* What is known of uniqueness while a function's code is written (section 6.2). All of it is
   about the function being generated; compile_instance clears it.
   A variable is in [u_vars] when the value it holds has no other holder, at any depth: every
   place that uses this leaves out a test the runtime would have passed, and a build with
   STN_CHECK_UNIQUE makes that test again and traps if it fails. *)
(* The lend mut call a place starts at, in the assignment being written: x op= e reads the place
   and then writes it, and the call is made once, for both, the first time it is reached *)
let lent_once : (loc * string option ref) list ref = ref []

let u_vars : (int, unit) Hashtbl.t = Hashtbl.create 32
(* a variable bound to a part of another's value, which it reads where it is: keeping it shares
   something inside the other *)
let u_views : (int, var) Hashtbl.t = Hashtbl.create 32
(* the scope a variable was declared in: only there can an assignment make it unique again, since
   an assignment anywhere else is on some paths and not on others *)
let u_home : (int, frame) Hashtbl.t = Hashtbl.create 32
(* expressions whose value had no other holder when it was produced *)
let u_fresh : texpr list ref = ref []
(* `mut p: unique T` parameters, which must be unique whenever the function can return *)
let u_must : (int, string) Hashtbl.t = Hashtbl.create 4
(* the copies made to give a unique parameter its argument, for --explain-copies *)
let u_copies : (Syntax.loc * string) list ref = ref []
let no_implicit_copies = ref false
let u_returns = ref false   (* the function being generated is declared `-> unique T` *)
(* the parameters of the function being generated that must be handed a unique value *)
let u_dps_needs : (int, unit) Hashtbl.t = Hashtbl.create 4
(* variables that a loop body declares, taken to be unique while the body is read ahead of its code *)
let u_ahead : (int, unit) Hashtbl.t = Hashtbl.create 8
(* how many loops of the program the code being written is inside, and for each unique variable
   how many it was declared inside *)
let u_depth = ref 0
let u_decl_depth : (int, int) Hashtbl.t = Hashtbl.create 32
(* Results that are unique without being declared so (section 6.2). A function that is not
   exported is taken to return a unique value when every value it returns has no other holder,
   given the same of the functions it calls. That is found before any code is kept: the program
   is generated with every candidate assumed unique, the ones that return something that may be
   shared are struck out, and it is generated again, until a whole pass strikes out none. *)
let u_inferred : (string, unit) Hashtbl.t = Hashtbl.create 32
let u_inferring = ref false                       (* a pass that only finds which candidates fail *)
let u_failed : (string, unit) Hashtbl.t = Hashtbl.create 32
let u_cur_fn = ref ""                             (* the function being generated *)
let u_declared = ref false                        (* and whether it is declared -> unique *)
(* The same for take parameters: one of a function that is not exported, not a method and never
   used as a value is taken to be unique when every call hands it a value with no other holder.
   A call that does not strikes the parameter out; it is never copied for. *)
let u_inferred_params : (string * int, unit) Hashtbl.t = Hashtbl.create 32
let u_failed_params : (string * int, unit) Hashtbl.t = Hashtbl.create 32
let u_dps_soft : (int, string * int) Hashtbl.t = Hashtbl.create 4   (* such parameters of the function being generated *)
let u_ret_unique (uname : string) (sg : fsig) =
  sg.slend = None && (sg.sruniq || Hashtbl.mem u_inferred uname)
let u_reset () =
  Hashtbl.reset u_ahead; Hashtbl.reset u_decl_depth; u_depth := 0;
  Hashtbl.reset u_vars; Hashtbl.reset u_views; Hashtbl.reset u_home; Hashtbl.reset u_must; Hashtbl.reset u_dps_needs; Hashtbl.reset u_dps_soft; u_fresh := []; u_returns := false

(* A function declared `-> yield T` is written as a resume function that stops at each yield and
   is entered again at the label after it (section 10.6). Whatever it holds in a C local would be
   lost between the two, so while its code is written every local it declares becomes a field of
   the function's frame instead: the declaration is turned into an assignment here, and the name
   is defined, around the function, to stand for the field. *)
(* a switch of the tests: set, and not to nothing *)
let env_on name = match Sys.getenv_opt name with None | Some "" -> false | Some _ -> true

type gen = {
  gbuf : Buffer.t;                          (* the code of the resume function *)
  mutable gfields : (string * string) list; (* C type and name, last first *)
  mutable gstates : int;                    (* yields so far *)
  mutable grel : (int * string) list;       (* what to drop when released at each state *)
}
let gen_mode : gen option ref = ref None
(* set for the closure literal that comes next: it is an argument for a parameter that stays *)
let stack_closure = ref false
(* the same for the value that is boxed next as a trait value *)
let stack_any = ref false
(* the same for the array literal that comes next *)
let stack_array = ref false
(* the closure last built in a frame: its name, and the type that its release is registered with *)
let last_stack_closure : (string * ty) ref = ref ("", TUnit)
let stacks_on () = (match !gen_mode with None -> true | Some _ -> false) && not (env_on "STN_NO_STACK")
(* a placement on the value stack, which takes a mark *)
let vs_on () = stacks_on () && not !region_entry

(* the arrays that grow on the value stack in the code being written, by the vid: their pushes go
   there, and none of the paths for an array on the heap is taken with them (section 10.2). The
   declaration that is written last for a vid says which it is. *)
let vs_grown : (int, unit) Hashtbl.t = Hashtbl.create 16
let grows_on_vs (v : var) = Hashtbl.mem vs_grown v.vid

let gen_hoist (g : gen) (whole : string) : string =
  let is_id c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
  let keywords = [ "return"; "goto"; "case"; "else"; "do"; "break"; "continue"; "static"; "typedef"; "if"; "while"; "for"; "switch"; "sizeof"; "default"; "extern" ] in
  ignore g;
  (* one statement: a declaration at [i] of [s] becomes an assignment, or nothing *)
  let one (s : string) : string =
    let n = String.length s in
    let decl i =
      (* words and stars up to `=` or the end: all but the last word are the type *)
      let p = ref i in
      let word () = let a = !p in while !p < n && is_id s.[!p] do incr p done; String.sub s a (!p - a) in
      let words = ref [] and stars_after = ref [] in
      let go = ref true in
      while !go do
        let w = word () in
        if w = "" then go := false
        else begin
          let st = ref 0 in
          while !p < n && (s.[!p] = ' ' || s.[!p] = '*') do (if s.[!p] = '*' then incr st); incr p done;
          words := w :: !words; stars_after := !st :: !stars_after
        end
      done;
      match !words with
      | name :: (_ :: _ as tyw) ->
          let tyw = List.rev tyw and st = List.rev (List.tl !stars_after) in
          let t = String.concat " " (List.map2 (fun w k -> w ^ String.make k '*') tyw st) in
          let generated = name.[0] = '_' || String.exists (fun c -> c >= '0' && c <= '9') name in
          let first = List.hd tyw in
          if List.exists (fun w -> List.mem w keywords) (name :: tyw) || (first.[0] >= '0' && first.[0] <= '9') || not generated then None
          else if !p = n then Some (t, name, `Bare)
          else if !p + 1 < n && s.[!p] = '=' && s.[!p + 1] <> '=' then Some (t, name, `Init (!p + 1))
          else None
      | _ -> None in
    (* the declaration is marked, not yet decided: \001 type \002 name \003 for one with a
       value, \004 for one without, and \005 where a value in braces would need its type *)
    let rewrite i prefix =
      match decl i with
      | None -> s
      | Some (t, name, `Bare) -> Printf.sprintf "%s\001%s\002%s\004" prefix t name
      | Some (t, name, `Init j) ->
          let k = ref j in
          while !k < n && s.[!k] = ' ' do incr k done;
          let cast = if !k < n && s.[!k] = '{' then "\005" else "" in
          Printf.sprintf "%s\001%s\002%s\003 = %s%s" prefix t name cast (String.sub s !k (n - !k)) in
    if n > 5 && String.sub s 0 5 = "for (" then rewrite 5 "for (" else rewrite 0 "" in
  (* the statements of the line: cut at each `;` outside brackets, braces and literals *)
  let n = String.length whole in
  let out = Buffer.create (n + 16) in
  let start = ref 0 and depth = ref 0 and i = ref 0 in
  let flush upto with_semi =
    let seg = String.sub whole !start (upto - !start) in
    let lead = ref 0 in
    while !lead < String.length seg && seg.[!lead] = ' ' do incr lead done;
    let body = String.sub seg !lead (String.length seg - !lead) in
    Buffer.add_string out (String.sub seg 0 !lead);
    Buffer.add_string out (one body);
    if with_semi then Buffer.add_char out ';' in
  while !i < n do
    (match whole.[!i] with
     | '"' | '\'' as q ->
         incr i;
         while !i < n && whole.[!i] <> q do (if whole.[!i] = '\\' then incr i); incr i done
     | '(' | '[' | '{' -> incr depth
     | ')' | ']' | '}' -> decr depth
     | ';' when !depth = 0 -> flush !i true; start := !i + 1
     | _ -> ());
    incr i
  done;
  if !start < n then flush n false;
  Buffer.contents out

(* Which of the marked locals must be fields of the frame, and the code with each declaration
   written as what it turned out to be. A local can stay a local of the resume function when no
   value of it is needed after a stop. That holds when it is declared once, nothing that is
   dropped on release names it, no yield lies between its declaration and its last use, and no
   loop whose body does not hold its declaration holds both a use of it and a yield: every way from a
   yield to a use then goes through the declaration again. [always] are fields whatever is found. *)
let gen_settle (g : gen) (body : string) (always : string list) : string * (string * string) list =
  let n = String.length body in
  let is_id c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
  (* declarations: name -> (type, position) list; uses: name -> positions *)
  let decls : (string, (string * int) list) Hashtbl.t = Hashtbl.create 64 in
  let uses : (string, int list) Hashtbl.t = Hashtbl.create 64 in
  let yields = ref [] and loops = ref [] in
  let add tbl k v = Hashtbl.replace tbl k (v :: (try Hashtbl.find tbl k with Not_found -> [])) in
  let close_of i =   (* the brace that closes the first one opened at or after i *)
    let d = ref 0 and j = ref i and res = ref n and fin = ref false in
    while not !fin && !j < n do
      (match body.[!j] with
       | '"' | '\'' as q -> incr j; while !j < n && body.[!j] <> q do (if body.[!j] = '\\' then incr j); incr j done
       | '{' -> incr d
       | '}' -> decr d; if !d = 0 then (res := !j; fin := true)
       | _ -> ());
      incr j
    done; !res in
  let i = ref 0 in
  while !i < n do
    let c = body.[!i] in
    if c = '\001' then begin
      let a = !i + 1 in
      let m = String.index_from body a '\002' in
      let e = ref (m + 1) in
      while body.[!e] <> '\003' && body.[!e] <> '\004' do incr e done;
      add decls (String.sub body (m + 1) (!e - m - 1)) (String.sub body a (m - a), !i);
      i := !e + 1
    end
    else if c = '"' || c = '\'' then begin
      incr i; while !i < n && body.[!i] <> c do (if body.[!i] = '\\' then incr i); incr i done; incr i
    end
    else if is_id c && (!i = 0 || not (is_id body.[!i - 1])) then begin
      let a = !i in
      while !i < n && is_id body.[!i] do incr i done;
      let w = String.sub body a (!i - a) in
      if w = "for" || w = "while" || w = "do" then begin
        (* where the body opens: past the bracketed head, at the first brace *)
        let j = ref !i and d = ref 0 and fin = ref false in
        while not !fin && !j < n do
          (match body.[!j] with
           | '(' -> incr d
           | ')' -> decr d
           | '{' when !d = 0 -> fin := true
           | _ -> ());
          if not !fin then incr j
        done;
        loops := (a, !j, close_of !j) :: !loops
      end
      else if String.length w > 2 && w.[0] = '_' && w.[1] = 'y' && !i < n && body.[!i] = ':' then yields := a :: !yields
      else add uses w a
    end
    else incr i
  done;
  let dropped = String.concat "\n" (List.map snd g.grel) in
  let named_in text w =
    let lw = String.length w and lt = String.length text in
    let rec at k = k + lw <= lt && ((String.sub text k lw = w && (k = 0 || not (is_id text.[k - 1])) && (k + lw = lt || not (is_id text.[k + lw]))) || at (k + 1)) in
    at 0 in
  let strip_const t = if String.length t > 6 && String.sub t 0 6 = "const " then String.sub t 6 (String.length t - 6) else t in
  let field : (string, string) Hashtbl.t = Hashtbl.create 64 in
  let order = ref [] in
  Hashtbl.iter (fun name ds ->
      let us = try Hashtbl.find uses name with Not_found -> [] in
      let keep_local =
        match ds with
        | [ (_, d) ] ->
            (* STN_GEN_ALL keeps every local in the frame: what the tests compare this pass with *)
            not (env_on "STN_GEN_ALL")
            && (not (List.mem name always)) && (not (named_in dropped name))
            (* a short Str holds its bytes in itself: a pointer to them, which the runtime gives
               out for one whose address it is handed, must find them where they were *)
            && not (strip_const (fst (List.hd ds)) = "StnStr" && List.exists (fun u -> u > 0 && body.[u - 1] = '&') us)
            && List.for_all (fun u -> u > d) us
            && (let last = List.fold_left max d us in not (List.exists (fun y -> y > d && y < last) !yields))
            (* a loop whose body does not hold the declaration: its head is run again after the body *)
            && not (List.exists (fun (a, o, e) -> not (d > o && d < e) && e > d && List.exists (fun u -> u > a && u < e) us && List.exists (fun y -> y > o && y < e) !yields) !loops)
        | _ -> false in
      if not keep_local then begin
        let t = fst (List.hd ds) in
        (* a constant local is a field that is assigned once *)
        let t = if String.length t > 6 && String.sub t 0 6 = "const " && not (String.contains t '*') then String.sub t 6 (String.length t - 6) else t in
        Hashtbl.replace field name t;
        order := (snd (List.hd (List.rev ds)), t, name) :: !order
      end) decls;
  (* the code, with each mark written out *)
  let out = Buffer.create n in
  let i = ref 0 in
  let last_type = ref "" and last_field = ref false in
  while !i < n do
    (match body.[!i] with
     | '\001' ->
         let a = !i + 1 in
         let m = String.index_from body a '\002' in
         let e = ref (m + 1) in
         while body.[!e] <> '\003' && body.[!e] <> '\004' do incr e done;
         let t = String.sub body a (m - a) and name = String.sub body (m + 1) (!e - m - 1) in
         let is_field = Hashtbl.mem field name in
         last_type := (if is_field then Hashtbl.find field name else t); last_field := is_field;
         if body.[!e] = '\004' then (if not is_field then (Buffer.add_string out t; Buffer.add_char out ' '; Buffer.add_string out name))
         else (if not is_field then (Buffer.add_string out t; Buffer.add_char out ' '); Buffer.add_string out name);
         i := !e
     | '\005' -> if !last_field then (Buffer.add_char out '('; Buffer.add_string out !last_type; Buffer.add_char out ')')
     | c -> Buffer.add_char out c);
    incr i
  done;
  (Buffer.contents out, List.map (fun (_, t, nme) -> (t, nme)) (List.sort compare !order))

let line fc fmt =
  Printf.ksprintf (fun s ->
      let s = match !gen_mode with Some g when g.gbuf == fc.b -> gen_hoist g s | _ -> s in
      (* a profiled build gives each line of C the line of the statement it came from, which is
         how a count of copies finds its place in the program *)
      (if fc.st.profile then
         let (l : Syntax.loc), _ = !(fc.st.cur) in
         if l.line > 0 then Printf.bprintf fc.b "#line %d %s\n" l.line (c_string l.file));
      Buffer.add_string fc.b (String.make (2 * fc.ind) ' '); Buffer.add_string fc.b s; Buffer.add_char fc.b '\n') fmt

let ts fc t = subst fc.sub t
let ct fc t = cty fc.st (ts fc t)
let rc fc t = needs_rc fc.st (ts fc t)

let loc_args (l : Syntax.loc) = Printf.sprintf "%s, %d, %d" (c_string l.file) l.line l.col

let push fc fk = fc.frames <- { fk; owned = [] } :: fc.frames

(* The check of an array that grows on the value stack comes before anything else the frame gives
   back: a mark of the same frame that was taken after the array was made, given back first, may
   have room the array grew into (section 10.2), which a debug build poisons. *)
let emit_drops fc (f : frame) =
  let grown, rest = List.partition (fun (_, t) -> match t with TNamed ("__grown_array", _) -> true | _ -> false) f.owned in
  List.iter (fun (n, t) -> line fc "%s" (drop_stmt fc.st t n)) (grown @ rest)

let pop fc =
  match fc.frames with
  | f :: rest -> emit_drops fc f; fc.frames <- rest
  | [] -> assert false

(* register an owned value to release when the innermost frame ends *)
let own_in fc name t = match fc.frames with f :: _ -> f.owned <- (name, ts fc t) :: f.owned | [] -> assert false
(* owned by the scope around the statement being compiled, from now: a way out of the statement,
   an error among them, releases it too *)
let own_around fc name t = match fc.frames with _ :: f :: _ -> f.owned <- (name, ts fc t) :: f.owned | _ -> assert false

(* what a frame was to release is handed on: it is no longer the frame's *)
let disown fc name = List.iter (fun (f : frame) -> f.owned <- List.filter (fun (n, _) -> n <> name) f.owned) fc.frames

let tmp fc t init =
  let n = fresh fc.st "_t" in
  line fc "%s %s = %s;" (ct fc t) n init;
  n

(* The address of a Str, for the runtime's string functions, which read a string where it already
   is. Passing an inline string by value would store its two words on the callee's stack just before
   its bytes are read back, and a read that spans both words cannot be forwarded from those stores.
   A name or an indexed element is used in place; anything else is held in a temporary first. *)
let sref fc (c : string) : string =
  let is_ident x =
    x <> "" && (match x.[0] with '0' .. '9' -> false | _ -> true)
    && String.for_all (fun ch -> ch = '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')) x in
  (* the position of the bracket that closes at the end of c, if c ends with one *)
  let opening () =
    let n = String.length c in
    if n = 0 || c.[n - 1] <> ']' then None
    else
      let rec go i depth =
        if i < 0 then None
        else match c.[i] with
          | ']' -> go (i - 1) (depth + 1)
          | '[' -> if depth = 1 then Some i else go (i - 1) (depth - 1)
          | _ -> go (i - 1) depth in
      go (n - 1) 0 in
  let indexed () =
    match opening () with
    | Some i ->
        let base = String.sub c 0 i in
        let pre = "((StnStr*)(" and post = ")->data)" in
        let lp = String.length pre and lq = String.length post and lb = String.length base in
        (* a name, or an element of the data of an array that has a name *)
        is_ident base
        || (lb > lp + lq && String.sub base 0 lp = pre && String.sub base (lb - lq) lq = post
            && is_ident (String.sub base lp (lb - lp - lq)))
    | None -> false in
  let n = String.length c in
  if n > 3 && String.sub c 0 2 = "(*" && c.[n - 1] = ')' && is_ident (String.sub c 2 (n - 3)) then String.sub c 2 (n - 3)
  else if is_ident c || indexed () then "&" ^ c
  else "&" ^ tmp fc TStr c

(* A value for code that is never reached, such as the end of a function whose body always
   fails. 0 is not an initializer for every type, a struct among them, so it is zeroed. *)
let dead_value fc (t : ty) : string =
  let z = fresh fc.st "_z" in
  line fc "%s %s;" (ct fc t) z;
  line fc "memset(&%s, 0, sizeof %s);" z z;
  z

let own fc (x : r) t = if x.owned || not (rc fc t) then x.c else dup_expr fc.st (ts fc t) x.c

let borrow fc (x : r) t =
  if x.owned && rc fc t then begin
    let n = tmp fc t x.c in
    own_in fc n t;
    n
  end else x.c

(* An expression that cannot assign anything: it makes no calls and runs no statements. *)
let rec writes_nothing (e : texpr) =
  match e.e with
  | XLit _ | XVar _ | XFnRef _ | XNone | XLambda _ -> true
  | XField (x, _, _) | XTupleGet (x, _) | XNeg x | XNot x | XConv x -> writes_nothing x
  | XIndex (a, i) -> writes_nothing a && writes_nothing i
  | XSlice (a, lo, hi) -> writes_nothing a && writes_nothing lo && writes_nothing hi
  | XBin (_, a, b) -> writes_nothing a && writes_nothing b
  | XTuple xs | XArray xs | XStruct (_, _, xs) | XVariant (_, _, _, xs) | XFStr xs -> List.for_all writes_nothing xs
  (* a length is read, whatever it is the length of *)
  | XCall (CBuiltin (name, _), args, _) when String.length name > 4 && String.sub name 0 4 = "len@" ->
      List.for_all (fun a -> a.amode = MBorrow && writes_nothing a.a) args
  | _ -> false

(* [first] is a borrowed Str whose use waits for [later], which is about to be generated. Operands
   and arguments are evaluated left to right (section 4.4), and a Str is read by address, so
   [first] is settled now: held with a count of its own, registered before [later] can fail, when
   [later] may assign the variable or element it names; otherwise, when it is an element whose
   index is still to be checked, by its address. A name or a literal is read as it is. *)
let hold_str fc (first : string) (later : texpr) =
  let is_ident x = x <> "" && String.for_all (fun ch -> ch = '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')) x in
  let literal = String.length first > 6 && String.sub first 0 6 = "strlit" in
  let named_element =
    (* a name bound, by its address, to an element of an array that does not change *)
    let n = String.length first in
    n > 3 && String.sub first 0 2 = "(*" && first.[n - 1] = ')' && is_ident (String.sub first 2 (n - 3)) in
  if literal then first
  else if not (writes_nothing later) then begin
    let held = tmp fc TStr (dup_expr fc.st TStr first) in
    own_in fc held TStr;
    held
  end
  else if is_ident first || named_element then first
  else if first <> "" && first.[String.length first - 1] = ']' then begin
    let p = fresh fc.st "_p" in
    line fc "StnStr const* %s = &%s;" p first;
    "(*" ^ p ^ ")"
  end
  else tmp fc TStr first

(* drop everything up to (not including) the first frame satisfying [stop] *)
let drop_until fc stop =
  let rec go = function
    | [] -> ()
    | f :: rest -> if stop f then () else (emit_drops fc f; go rest)
  in
  go fc.frames

(* propagate a failure held in [e]: to the nearest try, or out of the function *)
(* the labels of the frames that catch what a function written in place of a loop fails with,
   while the body of that loop is written: a failure of the body is not the function's *)
let try_skip : string list ref = ref []

let propagate fc (e : string) =
  let rec find = function
    | [] -> None
    | { fk = FTry (lbl, ev); _ } :: _ when not (List.mem lbl !try_skip) -> Some (lbl, ev)
    | _ :: rest -> find rest
  in
  match find fc.frames with
  | Some (lbl, ev) ->
      drop_until fc (fun f -> match f.fk with FTry (l, _) -> not (List.mem l !try_skip) | _ -> false);
      line fc "%s = %s; goto %s;" ev e lbl
  | None when (match !gen_mode with Some g -> g.gbuf == fc.b | None -> false) ->
      (* a function that yields fails where its value was asked for, and has no more *)
      drop_until fc (fun _ -> false);
      line fc "stn_iter_err = %s; _f->h.state = -1; return 3;" e
  | None ->
      drop_until fc (fun _ -> false);
      if fc.can_fail then line fc "*_err = %s; return 1;" e
      else line fc "stn_trap(\"unhandled failure\", __FILE__, __LINE__, 0, \"a failure reached a function that cannot fail\");"

let request_instance : (st -> string -> ty list -> string) ref = ref (fun _ _ _ -> assert false)

let apply_convs fc convs e =
  List.iter
    (fun cv ->
      let from = ts fc cv.cfrom and target = ts fc cv.cto in
      let fid = err_id fc.st from in
      ignore (err_id fc.st target);
      (* the impl is found again for the types as they are here: a generic one is instantiated
         with its own type arguments, which the conversion record does not carry *)
      let cfn, tys = match Typecheck.impl_method_in (Typecheck.rtab_of_prog fc.st.prog) "From" [ from ] "from" target with
        | Some (f, tys) -> (f, tys)
        | None -> (cv.cfn, []) in
      let fn = !request_instance fc.st cfn tys in
      let v = fresh fc.st "_cv" in
      (* `from` is handed the error where it is unless it takes it over: the error is released
         after the call either way, and a count raised for a parameter that is only read would
         never be lowered *)
      let takes = match Hashtbl.find_opt fc.st.prog.fns cfn with
        | Some tf -> (match tf.fsig.sparams with (MTake, _, _, _) :: _ -> not (Hashtbl.mem fc.st.demoted (cfn, 0)) | _ -> false)
        | None -> false in
      let arg = if takes then dup_expr fc.st from (err_val fc.st from e) else err_val fc.st from e in
      line fc "if (%s.type_id == %d) { %s %s = %s(%s); stn_error_drop(%s); %s = errmake_%s(%s); }" e fid (cty fc.st target) v fn
        arg e e (mangle target) v)
    convs

(* ---------- signatures ---------- *)

(* a function, or an iterator, that fails with whatever the caller's does *)
let is_poly_param t = match repr t with
  | TFn f -> f.feff.poly
  | TNamed ("Iter", [ _; e ]) -> (match repr e with TNamed ("#AnyErr", []) -> true | _ -> false)
  | _ -> false

(* a call of a function that yields only makes its iterator: it is asking that for a value that can fail *)
let sig_can_fail (sg : fsig) =
  (not (List.mem "yield" sg.smods))
  && (sg.seff.errs <> [] || List.exists (fun (_, _, t, _) -> is_poly_param t) sg.sparams)

let fn_can_fail_ty (f : fnty) = f.feff.errs <> [] || f.feff.poly

(* The entry main calls a looping function through: every function's own name starts fn_, so a
   name that starts stn_entry_ cannot be one. *)
let entry_name cname = "stn_entry_" ^ cname

(* how large a type is: itself and everything it is made of *)
let rec type_size (t : ty) : int =
  match repr t with
  | TArray e -> 1 + type_size e
  | TTuple ts | TNamed (_, ts) -> List.fold_left (fun n x -> n + type_size x) 1 ts
  | TFn f -> List.fold_left (fun n (_, x) -> n + type_size x) (1 + type_size f.fret) f.fps
  | _ -> 1

let inst_name uname targs =
  "fn_" ^ c_ident uname ^ (if targs = [] then "" else "__" ^ String.concat "__" (List.map mangle_eff targs))

let param_decl st m t name =
  match m with
  (* exclusivity (section 4.3) means nothing else reaches a mut parameter's storage *)
  | MMut -> Printf.sprintf "%s* restrict %s" (cty st t) name
  | _ -> Printf.sprintf "%s %s" (cty st t) name

let var_name (v : var) = Printf.sprintf "v%d_%s" v.vid (c_ident v.vname)

(* cells (section 13.3) *)
let cell_type st t =
  let m = mangle t in
  let n = "cell_" ^ m in
  if not (Hashtbl.mem st.defined n) then begin
    Hashtbl.replace st.defined n ();
    pr st.typedefs "typedef struct { stn_header h; uint8_t busy; %s value; } %s;\n" (cty st t) n;
    pr st.protos "static void release_%s(void* p);\n" n;
    Buffer.add_string st.helpers (release_fn ("release_" ^ n) ""
      (if needs_rc st t then drop_stmt st t (Printf.sprintf "((%s*)p)->value" n) else ""))
  end;
  n

let var_read fc (v : var) : string =
  match Hashtbl.find_opt fc.vars v.vid with
  | Some (VDirect n) -> n
  | Some (VPtr n) -> "(*" ^ n ^ ")"
  | Some (VCell (n, _)) -> n ^ "->value"
  | Some (VCap n) -> n
  | Some (VCapCell (n, _)) -> n ^ "->value"
  | None -> failwith ("cgen: unbound variable " ^ v.vname)

let is_cell fc (v : var) = match Hashtbl.find_opt fc.vars v.vid with Some (VCell _ | VCapCell _) -> true | _ -> false

let cell_ptr fc (v : var) = match Hashtbl.find_opt fc.vars v.vid with Some (VCell (n, _)) | Some (VCapCell (n, _)) -> n | _ -> assert false

(* ---------- expressions ---------- *)

let int_suffix k s =
  match k with
  | U64 -> Printf.sprintf "UINT64_C(%s)" s
  | U32 -> Printf.sprintf "UINT32_C(%s)" s
  | IInt | I64 ->
      (* the most negative Int has no decimal literal in C: its magnitude does not fit int64_t *)
      if s = "9223372036854775808" || s = "-9223372036854775808" then "INT64_MIN" else Printf.sprintf "INT64_C(%s)" s
  | I32 when s = "-2147483648" -> "INT32_MIN"
  | _ -> s

let float_lit f =
  let s = Printf.sprintf "%.17g" f in
  if String.contains s '.' || String.contains s 'e' || String.contains s 'n' || String.contains s 'i' then s else s ^ ".0"

let kname = function
  | IInt | I64 -> "i64" | I32 -> "i32" | I16 -> "i16" | I8 -> "i8"
  | U64 -> "u64" | U32 -> "u32" | U16 -> "u16" | U8 -> "u8"

let unsigned_of = function
  | IInt | I64 | U64 -> "uint64_t" | I32 | U32 -> "uint32_t" | I16 | U16 -> "uint16_t" | I8 | U8 -> "uint8_t"

(* Some m when [e] calls a lend function (section 4.6) *)
let lend_sig fc (e : texpr) : bool option =
  match e.e with
  | XCall (CBuiltin ("entry@Map", _), _, _) -> Some true
  | XCall (CFn (u, _), _, _) -> (Hashtbl.find fc.st.prog.fns u).fsig.slend
  | XCall (CTrait (tr, ta, m, self, _), _, _) -> (
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog fc.st.prog) tr (List.map (ts fc) ta) m (ts fc self) with
      | Some (f, _) -> (Hashtbl.find fc.st.prog.fns f).fsig.slend
      | None -> None)
  | _ -> None

(* a C operand that cannot trap or have effects: a name, a dereferenced name, a number *)
let simple_operand (c : string) =
  let ident_char ch = (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch = '_' || ch = '.' in
  let c = if String.length c > 3 && String.sub c 0 2 = "(*" && c.[String.length c - 1] = ')' then String.sub c 2 (String.length c - 3) else c in
  let c =
    (* INT64_C(5), UINT64_C(5) *)
    match String.index_opt c '(' with
    | Some i when (String.sub c 0 i = "INT64_C" || String.sub c 0 i = "UINT64_C" || String.sub c 0 i = "UINT32_C") && c.[String.length c - 1] = ')' ->
        String.sub c (i + 1) (String.length c - i - 2)
    | _ -> c
  in
  c <> "" && String.for_all (fun ch -> ident_char ch || ch = '-') c

(* The value of a block that ends in return, break, continue, fail or lend: the checker
   gives it the block's type, but control never reaches it. *)
let unreachable_value fc (e : texpr) =
  repr (ts fc e.ty) = TNever
  || (match (e.e, repr (ts fc e.ty)) with XLit LUnit, TUnit -> false | XLit LUnit, _ -> true | _ -> false)

(* Upper bounds for nonnegative machine integers. Unknown values use the
   ordinary checked arithmetic path. Check the proof arithmetic as well. *)
(* [natural_value] bounds what an expression is when it is computed at all: an addition or a
   multiplication of two nonnegative values whose bounds could overflow is still checked, and
   traps rather than give a value beyond Int64.max_int, so its value is bounded by that. A length
   is at most STN_MAX_ALLOC (stn_runtime.h): every path that makes or grows an array traps beyond
   it. [natural_bound] is the bound of a value whose own operation is proven not to overflow, the
   one an addition or a multiplication may be written as plain C on. *)
let max_alloc = Int64.shift_left 1L 40

let rec natural_value fc (e : texpr) =
  match repr (ts fc e.ty) with
  | TInt (IInt | I64) ->
      (match e.e with
       | XLit (LInt value) ->
           let n = Values.parse_int_lit value in
           if n >= 0L then Some n else None
       | XVar v -> Hashtbl.find_opt fc.natural_max v.vid
       | XCall (CBuiltin ("len@Array", _), [ _ ], _) -> Some max_alloc
       | XBin ((Add | Mul as op), a, b) ->
           (match natural_value fc a, natural_value fc b with
            | Some x, Some y -> Some (match natural_fits op x y with Some r -> r | None -> Int64.max_int)
            | _ -> None)
       | XBin (Mod, a, { e = XLit (LInt value); _ }) ->
           let divisor = Values.parse_int_lit value in
           (match natural_value fc a with
            | Some x when divisor > 0L -> Some (min x (Int64.pred divisor))
            | _ -> None)
       | XBin (Div, a, { e = XLit (LInt value); _ }) ->
           let divisor = Values.parse_int_lit value in
           (match natural_value fc a with
            | Some x when divisor > 0L -> Some (Int64.div x divisor)
            | _ -> None)
       | _ -> None)
  | _ -> None

and natural_fits op x y =
  match op with
  | Add when x <= Int64.sub Int64.max_int y -> Some (Int64.add x y)
  | Mul when y = 0L || x <= Int64.div Int64.max_int y -> Some (Int64.mul x y)
  | _ -> None

let natural_bound fc (e : texpr) =
  match e.e with
  | XBin ((Add | Mul as op), a, b) ->
      (match repr (ts fc e.ty), natural_value fc a, natural_value fc b with
       | TInt (IInt | I64), Some x, Some y -> natural_fits op x y
       | _ -> None)
  | _ -> natural_value fc e

let is_pool (t : ty) = match repr t with TNamed ("Pool", _) -> true | _ -> false

(* The slot of the ref [rv] in the pool [pv], for the access [at]: tested against the pool
   (section 12.2), which traps when the element is gone. *)
let pool_slot fc ?(place = false) (at : texpr) ec pv rv loc =
  ignore fc;
  (* a (pool, ref) pair already known to be good needs no test (section 12.3) *)
  if Ranges.proven (if place then Ranges.PoolPlace else Ranges.PoolRef) at then Printf.sprintf "stn_pool_at_sure(%s, %s, STN_POOL_STRIDE(%s), %s)" pv rv ec (loc_args loc)
  else (Ranges.keep (if place then Ranges.PoolPlace else Ranges.PoolRef) at; Printf.sprintf "stn_pool_at(%s, %s, STN_POOL_STRIDE(%s), %s)" pv rv ec (loc_args loc))

(* The index [value] into an array of [len] elements, tested unless the range analysis showed it
   inside for [node] (section 17.2): then a debug build still tests it, as a fault of the compiler. *)
let checked_index (kind : Ranges.kind) (node : texpr) value len loc =
  if Ranges.proven kind node then Printf.sprintf "stn_index_sure(%s, %s, %s)" value len (loc_args loc)
  else (Ranges.keep kind node; Printf.sprintf "stn_index(%s, %s, %s)" value len (loc_args loc))

(* The index [value] of [ix] into a fixed-size array of [n] elements: one written as a number was
   checked against the length by the type checker, and needs no test (section 3.6). *)
let fixed_index (kind : Ranges.kind) (node : texpr) (ix : texpr) value (n : int) loc =
  match ix.e with
  | XLit (LInt s) when (try let k = Values.parse_int_lit s in Int64.compare k 0L >= 0 && Int64.compare k (Int64.of_int n) < 0 with _ -> false) -> value
  | _ -> checked_index kind node value (string_of_int n) loc

let array_index fc ?proof v (index : texpr) value len loc =
  match index.e with
  | XVar j when Hashtbl.find_opt index_below j.vid = Some v.vid -> value
  | _ ->
  match List.assoc_opt v.vid fc.checked_ranges, natural_bound fc index with
  | Some limit, Some upper when upper <= limit -> value
  | _ -> (match proof with
      | Some (kind, node) -> checked_index kind node value len loc
      | None -> Printf.sprintf "stn_index(%s, %s, %s)" value len (loc_args loc))

(* The cells for reuse that are left after an if or a match: those that no branch spent. Each
   branch starts with what there was before, so each may use a cell; after them all, a cell that
   any of them used is gone. *)
(* [afters] holds what each branch that comes out at the join left: one that returns, breaks or
   fails takes its cell with it and has no say in what follows. *)
let unspent before (afters : (string * string * Buffer.t) list list) =
  List.filter (fun (tok, _, _) -> List.for_all (fun after -> List.exists (fun (t', _, _) -> t' = tok) after) afters) before

(* whether control can come out at the end of an expression: not one that always returns, breaks
   or fails, whose type is Never *)
let falls fc (e : texpr) =
  let rec leaves (x : texpr) =
    repr (ts fc x.ty) = TNever
    || (match x.e with
        | XFail _ -> true
        | XBlock (ss, v) ->
            List.exists (fun (s : tstmt) -> match s.st with
                | SReturn _ | SBreak | SContinue -> true
                | SExpr y -> leaves y
                | _ -> false) ss
            || leaves v
        | XIf (_, a, b) -> leaves a && leaves b
        | XMatch (_, arms) -> arms <> [] && List.for_all (fun (a : tarm) -> leaves a.body) arms
        | _ -> false) in
  not (leaves e)

let note fc (at : Syntax.loc * string) =
  let st = fc.st in
  if !(st.marking) then begin
    st.cur := at;
    st.marks := (fc.b, Buffer.length fc.b, fst at, snd at, List.exists (fun (f : frame) -> match f.fk with FLoop | FInl _ -> true | _ -> false) fc.frames) :: !(st.marks)
  end

(* what an expression is, in an error about the code it became *)
let describe (e : texpr) =
  let plain n = match String.index_opt n '@' with Some i -> String.sub n 0 i | None -> n in
  match e.e with
  | XVariant _ -> "this constructor"
  | XStruct _ -> "this struct"
  | XArray _ -> "this array literal"
  | XFStr _ -> "this f-string"
  | XLambda _ -> "this closure"
  | XComp _ -> "this comprehension"
  | XPack _ -> "this conversion to an `any` value"
  | XSlice _ -> "this slice"
  | XCall (CBuiltin (n, _), _, _) -> Printf.sprintf "this call of %s" (plain n)
  | XCall (CTrait (_, _, m, _, _), _, _) -> Printf.sprintf "this call of %s" m
  | XCall (CClosure _, _, _) -> "this call of a function value"
  | XCall (CFn _, _, _) -> "this call"
  | XFail _ -> "this fail"
  | _ -> "this expression"

(* The first call that can come back to the function instance, of itself with the same type
   arguments or of a function that calls it in turn, that is neither in tail position nor the one field of a constructor in tail position
   (rule 5 of section 9.6). A return is a tail position wherever it stands. [returns g] says
   whether g can call the function, directly or through others. *)
let stray_self_call (self : string * ty list -> bool) (targets : texpr -> (string * ty list) list) (returns : string * ty list -> bool) (turned : texpr -> bool) (body : texpr) (walk : (texpr -> unit) -> (tstmt -> unit) -> texpr -> unit) =
  let is_self (x : texpr) = List.exists (fun g -> self g || returns g) (targets x) in
  let tails = ref [] in
  let rec tail (x : texpr) =
    if is_self x then tails := x :: !tails
    else match x.e with
      | XIf (_, a, b) -> tail a; tail b
      | XMatch (_, arms) -> List.iter (fun a -> tail a.body) arms
      | XBlock (_, v) -> tail v
      (* the field of a constructor counts only where the constructor is really turned into a
         turn of a loop (section 9.5): anywhere else the call returns here, and the stack grows *)
      | XVariant (_, _, _, fs) ->
          (match List.filter is_self fs with [ one ] when turned x -> tails := one :: !tails | _ -> ())
      | _ -> () in
  tail body;
  let all = ref [] in
  walk (fun x -> if is_self x then all := x :: !all)
    (fun s -> match s.st with SReturn x -> tail x | _ -> ()) body;
  List.find_opt (fun x -> not (List.exists (fun y -> y == x) !tails)) (List.rev !all)

let rec expr fc (e : texpr) : r =
  let spine_was = !spine_ok in
  let placed = vs_on () && built_spine e in
  spine_ok := placed;
  Fun.protect ~finally:(fun () -> spine_ok := spine_was) @@ fun () ->
  let saved = !(fc.st.cur) in
  note fc (e.l, describe e);
  if !(fc.st.marking) then touch_keys fc e;
  let looping = (match e.e with XComp _ -> true | _ -> false) in
  if looping then incr u_depth;
  let once = match e.e with
    | XCall _ when !lent_once <> [] -> (match List.assoc_opt e.l !lent_once with Some m when lend_sig fc e <> None -> Some m | _ -> None)
    | _ -> None in
  let r = match once with
    | Some { contents = Some c } -> { c; owned = false }
    | Some m -> let r = expr_at fc e in m := Some r.c; r
    | None -> expr_at fc e in
  if looping then decr u_depth;
  note fc saved;
  (* whether the value has no other holder, from what its parts were when their code was written *)
  if boxy fc.st (ts fc e.ty) then begin
    let fresh = match e.e with
      (* a cell built on the value stack is not counted, and is never the only holder's to change *)
      | (XVariant _ | XCall _) when placed -> false
      | XVar v -> r.owned && Hashtbl.mem u_vars v.vid && not v.vcell
      | XArray _ when Escape.literal_stays e -> false
      | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.for_all (u_is_fresh fc) es
      | XCall (CBuiltin ("copy@T", _), _, _) -> true
      | XCall (CBuiltin (("filled@Int" | "repeat@Array" | "chars@Str" | "split@Str"), _), _, _) -> flat fc.st (ts fc e.ty)
      | XCall (CFn (u, _), _, _) -> u_ret_unique u (Hashtbl.find fc.st.prog.fns u).fsig
      | XIf (_, a, b) -> u_is_fresh fc a && u_is_fresh fc b
      | XBlock (_, v) -> u_is_fresh fc v
      | XMatch (_, arms) -> List.for_all (fun (a : tarm) -> u_is_fresh fc a.body) arms
      | XComp (b, _) -> u_is_fresh fc b
      | _ -> false in
    (* said again each time the code is written: the body of a loop may be written twice *)
    let was = List.memq e !u_fresh in
    if fresh && not was then u_fresh := e :: !u_fresh
    else if was && not fresh then u_fresh := List.filter (fun x -> x != e) !u_fresh
  end;
  r

(* The fields of a value being built, made in order: each is owned by the frame until all are
   made, so that one that fails releases those made before it; the value takes them over. *)
(* [ar], the array [a], is read as borrowed and used after [later] is evaluated (section 4.4: left to
   right). When [later] may replace the variable [a] is read from, through a mut argument or an
   assignment, the array as it was is held with a count of its own, released with the frame. A
   variable [later] does not name, and that no closure or cell shares, cannot change meanwhile. *)
and hold_source fc (a : texpr) (ar : r) (later : texpr) : string =
  let av = borrow fc ar a.ty in
  if ar.owned || not (may_replace fc a later) then av
  else begin
    let h = tmp fc a.ty (dup_expr fc.st (ts fc a.ty) av) in
    own_in fc h a.ty;
    h
  end

and may_replace fc (a : texpr) (later : texpr) : bool = rc fc a.ty && may_change a later

(* whether running [later] may give the place [a] is read from another value *)
and may_change (a : texpr) (later : texpr) : bool =
  let rec root (x : texpr) = match x.e with
    | XVar v -> Some v
    | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) -> root b
    | _ -> None in
  let named v = let r = ref false in iter_vars (fun w -> if w.vid = v.vid then r := true) later; !r in
  if writes_nothing later then false
  else match root a with
    | Some v -> v.vcell || v.vcaptured || named v
    | None -> true

and parts fc (es : texpr list) : string list =
  let home = List.hd fc.frames in
  let vs = List.map (fun (x : texpr) ->
      let v = tmp fc x.ty (own fc (expr fc x) x.ty) in
      if rc fc x.ty then home.owned <- (v, ts fc x.ty) :: home.owned;
      v) es in
  home.owned <- List.filter (fun (n, _) -> not (List.mem n vs)) home.owned;
  vs

and expr_at fc (e : texpr) : r =
  let st = fc.st in
  let t = ts fc e.ty in
  match List.find_opt (fun (index, _) -> index == e) fc.loop_indices with
  | Some (_, name) -> { c = name; owned = false }
  | None -> match e.e with
  | XLit l -> lit fc t l
  | XNone -> { c = "0"; owned = false }
  | XFStr ps ->
      let parts = fstr_parts fc ps in
      (match parts with
       | [ p ] -> { c = p; owned = false }
       | _ -> { c = tmp fc TStr (Printf.sprintf "stn_str_concat_n(%d, (StnStr[]){ %s })" (List.length parts) (String.concat ", " parts)); owned = true })
  | XVar v ->
      if is_cell fc v then begin
        let p = cell_ptr fc v in
        line fc "if (%s->busy) stn_trap(\"shared cell busy\", %s, \"a shared cell was accessed while it was lent out\");" p (loc_args e.l);
        if rc fc v.vty then { c = tmp fc v.vty (dup_expr st (ts fc v.vty) (var_read fc v)); owned = true }
        else { c = var_read fc v; owned = false }
      end else if moves fc e v then begin
        (* the last occurrence of an owned variable takes its reference with it (section 9.2): a
           consuming use then needs no dup, and a read releases the value when its statement ends.
           The variable is left holding a value that its release at the end of the scope ignores. *)
        let n = var_read fc v in
        let m = tmp fc v.vty n in
        line fc "%s" (moved_out st (ts fc v.vty) n);
        { c = m; owned = true }
      end else { c = var_read fc v; owned = false }
  | XFnRef (n, tys) ->
      let tys = List.map (ts fc) tys in
      let sg = (Hashtbl.find st.prog.fns n).fsig in
      if List.mem true (u_needs fc n sg tys) then
        raise (Syntax.Error ("E0611", e.l, Printf.sprintf
          "'%s' has a parameter that must be handed a unique value, which a call through a function value cannot check; wrap it: fn(x) -> %s(take x)"
          sg.sdisplay sg.sdisplay));
      { c = fn_closure fc n tys; owned = false }
  | XCall (cl, args, convs) -> call fc e cl args convs
  | XField (b, _, f) ->
      let bv = borrow fc (expr fc b) b.ty in
      { c = Printf.sprintf "(%s).%s" bv (fname f); owned = false }
  | XTupleGet (b, i) ->
      let bv = borrow fc (expr fc b) b.ty in
      { c = Printf.sprintf "(%s).f%d" bv i; owned = false }
  | XIndex (a, i) when is_pool (ts fc a.ty) ->
      (* p[r]: the element where it is, once the pool is seen to hold it (section 12.2) *)
      let av = hold_source fc a (expr fc a) i in
      let rv = tmp fc i.ty (expr fc i).c in
      (* the slot is worked out once, however many times what reads the element writes it *)
      let sv = tmp fc (TInt U32) (pool_slot fc e (ct fc t) av rv e.l) in
      { c = Printf.sprintf "STN_POOL_ITEM(%s, %s, %s)" av (ct fc t) sv; owned = false }
  | XIndex (a, i) when is_fixed (ts fc a.ty) ->
      (* an element of a fixed-size array, where it is; an index written as a number was checked
         against the length by the type checker, and needs no test (section 3.6) *)
      let _, n = fixed_of (ts fc a.ty) in
      let ar = expr fc a in
      let av = borrow fc ar a.ty in
      (* the array is read before its index runs: one the index may change is copied first *)
      let av =
        if ar.owned || not (may_change a i) then av
        else begin
          let h = tmp fc a.ty (dup_expr st (ts fc a.ty) av) in
          if rc fc a.ty then own_in fc h a.ty;
          h
        end in
      let iv = tmp fc (TInt IInt) (expr fc i).c in
      { c = Printf.sprintf "(%s).d[%s]" av (fixed_index Ranges.Index e i iv n e.l); owned = false }
  | XIndex ({ e = XVar v; _ }, i) when Hashtbl.mem fc.cached v.vid ->
      let d, n = Hashtbl.find fc.cached v.vid in
      let iv = tmp fc (TInt IInt) (expr fc i).c in
      { c = Printf.sprintf "%s[%s]" d (array_index fc ~proof:(Ranges.Index, e) v i iv n e.l); owned = false }
  | XIndex (a, i) ->
      let av = hold_source fc a (expr fc a) i in
      let iv = (expr fc i).c in
      let iv = tmp fc (TInt IInt) iv in
      { c = Printf.sprintf "((%s*)(%s)->data)[%s]" (ct fc t) av (checked_index Ranges.Index e iv (Printf.sprintf "stn_len(%s)" av) e.l); owned = false }
  | XSlice (a, lo, hi) ->
      let later = { lo with e = XTuple [ lo; hi ] } in
      let ar = expr fc a in
      (* a string is read by address: it is settled before its bounds, which may assign it *)
      let av = if repr (ts fc a.ty) = TStr then hold_str fc (borrow fc ar a.ty) later else hold_source fc a ar later in
      let lov = tmp fc (TInt IInt) (expr fc lo).c in
      let hiv = tmp fc (TInt IInt) (expr fc hi).c in
      (match repr (ts fc a.ty) with
       (* a slice of a string that cannot change while it is in scope is a view of it: nothing
          is copied until the slice is stored or returned, when its duplicate is a copy *)
       | TStr when view_source fc a && writes_nothing lo && writes_nothing hi ->
           { c = tmp fc t (Printf.sprintf "stn_str_view(%s, %s, %s, %s)" (sref fc av) lov hiv (loc_args e.l)); owned = false }
       | TStr -> { c = tmp fc t (Printf.sprintf "stn_str_slice(%s, %s, %s, %s)" (sref fc av) lov hiv (loc_args e.l)); owned = true }
       | at ->
           no_iter_copies st at "a slice, which is a second array of the same elements,";
           { c = tmp fc t (Printf.sprintf "stn_array_slice(%s, %s, %s, %s)" av lov hiv (loc_args e.l)); owned = true })
  | XTuple es ->
      let vs = parts fc es in
      { c = tmp fc t (Printf.sprintf "(%s){ %s }" (ct fc t) (String.concat ", " vs)); owned = true }
  | XArray es when is_fixed t ->
      (* a fixed-size array from its elements, made in order (section 3.6): no block of its own *)
      let vs = parts fc es in
      { c = tmp fc t (Printf.sprintf "(%s){ { %s } }" (ct fc t) (if vs = [] then "0" else String.concat ", " vs)); owned = true }
  | XArray es when !stack_array ->
      stack_array := false;
      let elt = match repr t with TArray et -> et | _ -> assert false in
      let a = stack_array_of fc elt es in
      own_in fc a (TNamed ("__stack_array", [ elt ]));
      { c = a; owned = false }
  | XArray es ->
      let elt = match repr t with TArray et -> et | _ -> assert false in
      let a = tmp fc t (Printf.sprintf "stn_array_new(%s, %d)" (elem_ops st elt) (max 1 (List.length es))) in
      (* owned by the frame while its elements are made, so that one that fails releases it and
         those already in it; the expression takes it over once it is whole *)
      let home = List.hd fc.frames in
      home.owned <- (a, ts fc t) :: home.owned;
      List.iter
        (fun x ->
          let v = own fc (expr fc x) x.ty in
          let n = tmp fc elt v in
          line fc "STN_PUSH(&%s, %s, %s);" a (cty st elt) n)
        es;
      home.owned <- List.filter (fun (n, _) -> n <> a) home.owned;
      { c = a; owned = true }
  | XStruct (_, _, es) ->
      let fs = struct_fields st t in
      let vs = parts fc es in
      let inits = List.map2 (fun (n, _) v -> Printf.sprintf ".%s = %s" (fname n) v) fs vs in
      let inits = if inits = [] then [ "._empty = 0" ] else inits in
      { c = tmp fc t (Printf.sprintf "(%s){ %s }" (ct fc t) (String.concat ", " inits)); owned = true }
  | XVariant (_, _, i, es) -> construct ~region:((!region_entry && Escape.region_site e) || (vs_on () && built_spine e)) fc t i (parts fc es)
  | XIf (c, a, b) -> (
      let cv = cond fc c in
      match repr t with
      | TUnit | TNever ->
          line fc "if (%s) {" cv;
          fc.ind <- fc.ind + 1;
          let before = !(st.reuse) in
          discard fc a;
          let after_a = !(st.reuse) in
          st.reuse := before;
          fc.ind <- fc.ind - 1;
          line fc "} else {";
          fc.ind <- fc.ind + 1;
          discard fc b;
          st.reuse := unspent before ((if falls fc a then [ after_a ] else []) @ (if falls fc b then [ !(st.reuse) ] else []));
          fc.ind <- fc.ind - 1;
          line fc "}";
          { c = "0"; owned = false }
      | _ ->
          let res = fresh st "_r" in
          line fc "%s %s;" (ct fc t) res;
          line fc "if (%s) {" cv;
          fc.ind <- fc.ind + 1;
          let before = !(st.reuse) in
          assign_into fc res a t;
          let after_a = !(st.reuse) in
          st.reuse := before;
          fc.ind <- fc.ind - 1;
          line fc "} else {";
          fc.ind <- fc.ind + 1;
          assign_into fc res b t;
          st.reuse := unspent before ((if falls fc a then [ after_a ] else []) @ (if falls fc b then [ !(st.reuse) ] else []));
          fc.ind <- fc.ind - 1;
          line fc "}";
          { c = res; owned = true })
  | XBlock ([], v) -> expr fc v
  | XBlock (ss, v) -> (
      match repr t with
      | TUnit | TNever ->
          line fc "{";
          fc.ind <- fc.ind + 1;
          push fc FScope;
          List.iter (stmt fc) ss;
          u_scan fc ~deep:false ~own:false (Some v);
          discard_value fc v;
          pop fc;
          fc.ind <- fc.ind - 1;
          line fc "}";
          { c = "0"; owned = false }
      | _ ->
          let res = fresh st "_r" in
          line fc "%s %s;" (ct fc t) res;
          line fc "{";
          fc.ind <- fc.ind + 1;
          push fc FScope;
          List.iter (stmt fc) ss;
          u_scan fc ~deep:false (Some v);
          push fc FStmt;
          let x = expr fc v in
          if not (unreachable_value fc v) then line fc "%s = %s;" res (own fc x v.ty);
          pop fc;
          pop fc;
          fc.ind <- fc.ind - 1;
          line fc "}";
          { c = res; owned = true })
  | XMatch (s, arms) -> match_ fc t s arms
  | XLambda lam ->
      let on_stack = !stack_closure in
      stack_closure := false;
      { c = closure ~on_stack fc lam; owned = not on_stack }
  | XBin (And, a, b) | XBin (Or, a, b) ->
      let is_and = match e.e with XBin (And, _, _) -> true | _ -> false in
      let av = cond fc a in
      (* When the right side needs no statements of its own, C's && and || keep the
         short circuit and let the C compiler see the loop condition as one test. *)
      let mark = Buffer.length fc.b and saved = fc.frames in
      push fc FStmt;
      let bx = expr fc b in
      let simple = Buffer.length fc.b = mark && (List.hd fc.frames).owned = [] && not bx.owned in
      if simple then begin
        fc.frames <- saved;
        { c = Printf.sprintf "(%s %s %s)" av (if is_and then "&&" else "||") bx.c; owned = false }
      end else begin
        (* The right side is already generated, with its frame still open. Move its
           statements inside the conditional instead of generating it a second time:
           regenerating would make right-nested and/or cost exponential work. *)
        let body = Buffer.sub fc.b mark (Buffer.length fc.b - mark) in
        Buffer.truncate fc.b mark;
        let res = tmp fc TBool av in
        line fc "if (%s%s) {" (if is_and then "" else "!") res;
        Buffer.add_string fc.b body;
        fc.ind <- fc.ind + 1;
        let bv = tmp fc TBool bx.c in
        pop fc;
        line fc "%s = %s;" res bv;
        fc.ind <- fc.ind - 1;
        line fc "}";
        { c = res; owned = false }
      end
  | XBin (op, a, b) -> binop fc e op a b
  | XNeg a -> (
      let av = (expr fc a).c in
      match repr t with
      | TInt k ->
          let sure = Ranges.proven Ranges.Overflow e in
          if not sure then Ranges.keep Ranges.Overflow e;
          { c = Printf.sprintf "stn_sub_%s%s(0, %s, %s)" (if sure then "sure_" else "") (kname k) av (loc_args e.l); owned = false }
      | _ -> { c = Printf.sprintf "(-(%s))" av; owned = false })
  | XNot a -> { c = Printf.sprintf "(!(%s))" (expr fc a).c; owned = false }
  | XTry a -> try_ fc t a
  | XConv a -> conv fc e a t
  | XPack a ->
      (* box the value once; the table says which methods to run (section 3.4) *)
      let at = ts fc a.ty in
      (match repr at with
       | TAny _ ->
           (* a generic function instantiated with a trait value: it is one already *)
           expr fc a
       | _ ->
      let vt = any_vtable fc.st e.l t at in
      let on_stack = !stack_any in
      stack_any := false;
      let v = own fc (expr fc a) a.ty in
      let b = fresh st "_b" in
      if on_stack then begin
        (* The box is in this frame (section 10.2): the parameter it is for cannot outlive the call.
           It is not counted, and what it holds is released where the statement ends. A debug build
           counts it all the same and checks there that nothing kept it. *)
        line fc "struct { StnAnyBox h; %s v; } %s_s; StnAnyBox* %s = &%s_s.h;" (cty st at) b b b;
        line fc "%s->h = (stn_header){ .rc = 1, .flags = %s };" b (if st.debug then "0" else "STN_NOCOUNT");
        line fc "%s->release = anyrel_%s; *(%s*)%s->data = %s;" b (mangle at) (cty st at) b v;
        own_in fc b (TNamed ("__stack_any", [ at ]));
        { c = tmp fc t (Printf.sprintf "(%s){ %s, &%s }" (ct fc t) b vt); owned = false }
      end
      else begin
      line fc "StnAnyBox* %s = (StnAnyBox*)stn_alloc(sizeof(StnAnyBox) + sizeof(%s));" b (cty st at);
      line fc "%s->release = anyrel_%s; *(%s*)%s->data = %s;" b (mangle at) (cty st at) b v;
      { c = tmp fc t (Printf.sprintf "(%s){ %s, &%s }" (ct fc t) b vt); owned = true }
      end)
  | XFail a ->
      let at = ts fc a.ty in
      let v = own fc (expr fc a) a.ty in
      let ev = fresh st "_e" in
      (match repr at with
       | TErr _ -> line fc "StnError %s = %s;" ev v
       | _ -> line fc "StnError %s = errmake_%s(%s);" ev (mangle at) v; ignore (err_id st at));
      propagate fc ev;
      (* control does not come back, but the checker gave the expression the type it was used at,
         and C wants a value of it *)
      { c = (match repr t with TNever | TUnit -> "0" | _ -> dead_value fc t); owned = false }
  | XComp (body, comps) -> { c = comprehension fc t body comps ~region:false; owned = true }

(* The array a comprehension makes: on the heap, or with [region] on the value stack, where the
   caller has taken a mark. With one source and no condition the source says how many elements
   are coming, once it is evaluated and held: the array starts with that much room, up to a
   bound, so it is not copied as it grows and has no slack. Past the bound it grows by doubling,
   so that a body that leaves early has not asked for the whole of a large source. *)
(* the code of each part of an f-string, borrowed; each is held against the code of the parts after it *)
and fstr_parts fc (ps : texpr list) : string list =
  match ps with
  | [] -> []
  | p :: rest ->
      let c = borrow fc (expr fc p) TStr in
      let c = if rest = [] then c else hold_str fc c { p with e = XFStr rest } in
      c :: fstr_parts fc rest

and comprehension fc t (body : texpr) (comps : tcomp list) ~region : string =
  let st = fc.st in
  let elt = match repr t with TArray et -> et | _ -> assert false in
  let a = fresh st "_t" in
  let make room =
    Printf.sprintf "%s(%s, %s)" (if region then "stn_vs_array_new" else "stn_array_new") (elem_ops st elt) room in
  let counted = match comps with
    | [ { ccond = None; csrc = IRange _; _ } ] -> true
    | [ { ccond = None; csrc = IArray ({ e = XCall (CBuiltin (("chars@Str" | "entries@Map" | "items@Set"), _), _, _); _ }, _); _ } ] -> false
    | [ { ccond = None; csrc = IArray (_, m); _ } ] -> m <> MMut
    | _ -> false
  in
  (* an array on the heap is owned by the scope around the comprehension from when it is made
     until it is whole, so that an element that fails releases it; the caller then takes it *)
  let home = List.hd fc.frames in
  let hold () = if not region then home.owned <- (a, t) :: home.owned in
  let count = if counted then begin
      line fc "StnArray* %s;" a;
      Some (fun n -> line fc "%s = %s;" a (make (Printf.sprintf "stn_comp_room(%s)" n)); hold ())
    end else begin
      line fc "StnArray* %s = %s;" a (make "4");
      hold ();
      None
    end in
  comp_loops fc comps ?count (fun () ->
      let v = own fc (expr fc body) body.ty in
      let n = tmp fc elt v in
      line fc "%s(&%s, %s, %s);" (if region then "STN_VS_PUSH" else "STN_PUSH") a (cty st elt) n);
  if not region then home.owned <- List.filter (fun (n, _) -> n <> a) home.owned;
  a

(* the loops of a comprehension, with [sink] run for each element, in a statement frame of its own;
   [count] is given how many turns the first loop makes, once its source is held *)
and comp_loops fc (comps : tcomp list) ?count (sink : unit -> unit) =
      let first = ref true in
      let rec go = function
        | [] ->
            push fc FStmt;
            sink ();
            pop fc
        | cp :: rest ->
            let count = if !first then count else None in
            first := false;
            loop_over fc cp.csrc cp.cvar ?count (fun () ->
                match cp.ccond with
                | Some c ->
                    push fc FStmt;
                    let cv = cond fc c in
                    let k = tmp fc TBool cv in
                    pop fc;
                    line fc "if (%s) {" k;
                    fc.ind <- fc.ind + 1;
                    go rest;
                    fc.ind <- fc.ind - 1;
                    line fc "}"
                | None -> go rest)
      in
      go comps

and lit fc t (l : lit) : r =
  match l with
  | LInt s -> (
      let v = Values.parse_int_lit s in
      match repr t with
      | TInt k -> { c = int_suffix k (Values.int_to_string k v); owned = false }
      | TFloat -> { c = float_lit (Int64.to_float v); owned = false }
      | TF32 -> { c = float_lit (Int64.to_float v) ^ "f"; owned = false }
      | _ -> { c = Int64.to_string v; owned = false })
  | LFloat f -> { c = (if repr t = TF32 then "((float)" ^ float_lit f ^ ")" else float_lit f); owned = false }
  | LStr s -> { c = str_lit fc.st s; owned = false }
  | LChar c -> { c = string_of_int c; owned = false }
  | LBool b -> { c = (if b then "1" else "0"); owned = false }
  | LUnit -> { c = "0"; owned = false }
  | LDur (n, u) -> { c = Printf.sprintf "INT64_C(%Ld)" (Values.dur_value n u); owned = false }

(* evaluate a Bool expression, releasing its temporaries, into a plain C value *)
and cond fc (e : texpr) : string =
  push fc FStmt;
  let v = (expr fc e).c in
  let v = if (List.hd fc.frames).owned = [] then v else tmp fc TBool v in
  pop fc;
  v

and discard fc (e : texpr) =
  push fc FStmt;
  discard_value fc e;
  pop fc

and discard_value fc (e : texpr) =
  let x = expr fc e in
  if x.owned && rc fc e.ty then line fc "%s" (drop_stmt fc.st (ts fc e.ty) x.c)
  else if x.c <> "0" && not (String.length x.c > 0 && x.c.[0] = '_') then line fc "(void)(%s);" x.c

and assign_into fc res (e : texpr) t =
  push fc FStmt;
  let x = expr fc e in
  if not (unreachable_value fc e) then line fc "%s = %s;" res (own fc x t);
  pop fc

and construct ?(region = false) fc t i (vals : string list) : r =
  let st = fc.st in
  let vs = variants st t in
  let v, _ = List.nth vs i in
  match layout st t with
  | LBoxed when region && vals <> [] ->
      (* a cell of a builder's result, in the caller's region: never counted, never freed *)
      let n = fresh st "_b" in
      line fc "%s %s = (%s)stn_vs_alloc(STN_VS_ROUND(sizeof(struct box_%s)));" (ct fc t) n (ct fc t) (mangle t);
      line fc "%s->h = (stn_header){ .rc = 1, .tag = %d, .flags = STN_NOCOUNT };" n i;
      List.iteri (fun j x -> line fc "%s->u.%s.f%d = %s;" n (c_ident v.vname_) j x) vals;
      { c = n; owned = true }
  | LInline ->
      let inits = List.mapi (fun j x -> Printf.sprintf ".u.%s.f%d = %s" (c_ident v.vname_) j x) vals in
      { c = tmp fc t (Printf.sprintf "(%s){ .tag = %d%s }" (ct fc t) i (String.concat "" (List.map (fun s -> ", " ^ s) inits))); owned = true }
  | LBoxed ->
      (* a variant without fields is a tagged word, not a cell: there is no count to raise, so it
         is as good as owned *)
      if vals = [] then { c = Printf.sprintf "((%s)(uintptr_t)((%d << 1) | 1))" (ct fc t) i; owned = true }
      else begin
        let n = fresh st "_b" in
        (* the cell of a value of this type that a match around this took apart is used again
           (section 9.3); it is a counted cell that nothing else held, so its header stands *)
        (* not from inside a loop of the program that the cell was taken apart outside of: the
           loop would find it there once and allocate every other time round *)
        let outside_loop tok =
          let rec go = function
            | [] -> true
            | (f : frame) :: rest -> if List.exists (fun (o, _) -> o = tok) f.owned then true else if (match f.fk with FLoop | FInl _ | FEach -> true | _ -> false) then false else go rest in
          go fc.frames in
        (match List.find_opt (fun (tok, m, b) -> m = mangle t && b == fc.b && outside_loop tok) !(st.reuse) with
         | Some (tok, _, _) ->
             (* allocated only when the cell taken apart was shared, and so not a token; the check
                of an inplace function lets that pass for a cell a take parameter brought, which
                its caller is to hand over unshared, and for no other *)
             (* a cell taken from a value known to have no other holder is there for certain *)
             if List.mem tok !(st.trusted) then line fc "%s %s = %s;" (ct fc t) n tok
             else line fc "%s %s = %s ? %s : (%s)stn_alloc(sizeof(struct box_%s));" (ct fc t) n tok tok (ct fc t) (mangle t);
             (* the cell is spent: a later constructor on this path allocates, and says so *)
             st.reuse := List.filter (fun (t', _, _) -> t' <> tok) !(st.reuse);
             line fc "%s = NULL;" tok
         | None -> line fc "%s %s = (%s)stn_alloc(sizeof(struct box_%s));" (ct fc t) n (ct fc t) (mangle t));
        line fc "%s->h.tag = %d;" n i;
        List.iteri (fun j x -> line fc "%s->u.%s.f%d = %s;" n (c_ident v.vname_) j x) vals;
        { c = n; owned = true }
      end

(* ---------- calls ---------- *)

(* The arguments of a call, as C expressions. A mut place is evaluated where it is written,
   but its address is taken, and its arrays made unique and its indexes checked, once the
   other arguments have run: they can share an array or change its length, and C leaves open
   in which order the arguments of a call are evaluated. With more than one address, each is
   taken into a variable, in order, so the checks run left to right, as in the interpreter. *)
and arg_strings fc (items : [ `Addr of (unit -> string) * ty | `Arg of string ] list) : string list =
  let many = List.length (List.filter (function `Addr _ -> true | `Arg _ -> false) items) > 1 in
  let rec go = function
    | [] -> []
    | `Arg s :: rest -> s :: go rest
    | `Addr (finish, t) :: rest ->
        let lv = finish () in
        if many then begin
          let p = fresh fc.st "_ap" in
          line fc "%s* %s = &%s;" (ct fc t) p lv;
          p :: go rest
        end else ("&" ^ lv) :: go rest
  in
  go items

(* what a function declared `-> unique T` returns must have no other holder *)
and u_result fc (e : texpr) =
  (* the value itself, not the block or the branch it ends *)
  let rec blame (x : texpr) : Syntax.loc =
    let first = function y :: _ -> blame y | [] -> x.l in
    match x.e with
    | XBlock (_, v) -> blame v
    | XIf (_, a, b) -> first (List.filter (fun y -> not (u_is_fresh fc y)) [ a; b ])
    | XMatch (_, arms) -> first (List.filter (fun y -> not (u_is_fresh fc y)) (List.map (fun (a : tarm) -> a.body) arms))
    | _ -> x.l in
  if !u_returns && not (u_is_fresh fc e) && not !u_declared then begin
    (* a result that was only taken to be unique: the function is struck out, and the pass goes on *)
    if !u_inferring then Hashtbl.replace u_failed !u_cur_fn ()
    else failwith (Printf.sprintf "uniqueness: the result of '%s' was inferred to be unique and is not (%s:%d:%d)" !u_cur_fn e.l.file e.l.line e.l.col)
  end else
  if !u_returns && not (u_is_fresh fc e) then
    raise (Syntax.Error ("E0606", blame e,
      "the function is declared to return a unique value, and this one may be shared, or the compiler cannot tell that it is not; build it here, or return copy(...) of it"))

and u_argument ?soft fc (a : texpr) (what : string) : string =
  (* the argument of a parameter that must be unique: handed over as it is when it has no other
     holder, and copied first when it may have one (section 6.2) *)
  let st = fc.st in
  let x = expr fc a in
  if soft <> None && not (u_is_fresh fc a) then begin
    (* the parameter was only taken to be unique: this call strikes it out, and nothing is copied *)
    let key = Option.get soft in
    if !u_inferring then Hashtbl.replace u_failed_params key ()
    else failwith (Printf.sprintf "uniqueness: a parameter of '%s' was inferred to be unique and is handed a value that may be shared (%s:%d:%d)" (fst key) a.l.file a.l.line a.l.col);
    tmp fc a.ty (own fc x a.ty)
  end else
  if u_is_fresh fc a then begin
    let v = tmp fc a.ty (own fc x a.ty) in
    if is_box st (ts fc a.ty) then line fc "STN_ASSUME_UNIQUE(%s);" v;
    v
  end else begin
    if !no_implicit_copies then
      raise (Syntax.Error ("E0609", a.l, Printf.sprintf
        "%s needs a value that nothing else holds, and this one may be shared; pass copy(...) of it, or leave out --no-implicit-copies to have it copied here" what));
    u_copies := (a.l, Printf.sprintf "this argument is copied: %s needs a value that nothing else holds, and this one may be shared" what) :: !u_copies;
    let saved = !(st.cur) in
    note fc (a.l, "this argument, which may be shared and is copied for a parameter that needs a value nothing else holds");
    let c = tmp fc a.ty (deep_copy st (ts fc a.ty) (borrow fc x a.ty)) in
    note fc saved;
    c
  end

and args_c ?(codes : (int * string) list ref = ref []) ?(producers : (int * string) list ref = ref []) ?(needs : bool list = []) ?(soft : (string * int) option list = []) ?(stays : int -> bool = fun _ -> false) ?(callee = "the function") fc (params : (mode * ty) list) (targs : targ list) : string list =
  (* Arguments are evaluated left to right (section 4.4). A read-only argument is a C expression
     that is read when the call is made, after the arguments that follow it have run; when it
     names something they can change, a variable declared with var or a place inside one, and
     one of them can write, its value is taken now. A counted value is held with a count of its
     own until the statement ends, so that what the callee reads is not released under it. *)
  let rec root (x : texpr) = match x.e with
    | XVar v -> Some v
    | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) | XSlice (b, _, _) -> root b
    | _ -> None in
  let can_change (x : texpr) = match root x with
    | Some v -> v.vmut || v.vcell || v.vkind = VParam MMut
    | None -> false in
  let rec with_later = function
    | [] -> []
    | x :: rest -> (x, rest) :: with_later rest in
  let needs = if List.length needs = List.length params then needs else List.map (fun _ -> false) params in
  let what = Printf.sprintf "a unique parameter of %s" callee in
  let soft = if List.length soft = List.length params then soft else List.map (fun _ -> None) params in
  (* A value handed over to a take parameter is the statement's until every argument has been
     evaluated: one that comes after it may fail, and the value is then released with the rest.
     Once they all have been, it is the callee's. *)
  let taken = ref [] in
  let handed c t = (if rc fc t then (own_in fc c t; taken := c :: !taken)); `Arg c in
  let position = ref (-1) in
  let strings = arg_strings fc
    (List.map2
       (fun (need, soft) (((m, pt), ta), later) ->
         incr position;
         (match ta.a.e with XLambda _ -> last_closure := "" | _ -> ());
         let r = match m with
         | MMut when need && not (match u_base ta.a with Some r -> Hashtbl.mem u_vars r.vid | None -> false) ->
             raise (Syntax.Error ("E0607", ta.a.l, Printf.sprintf
               "%s is 'mut ...: unique', and this may be shared: it must be a variable, or a place in one, whose value nothing else holds" what))
         | MTake when need -> handed (u_argument ?soft fc ta.a what) ta.a.ty
         | MMut ->
             let finish = place_deferred_of_expr fc ta.a in
             hold_busy fc ta.a;
             `Addr (finish, ts fc ta.a.ty)
         | MTake -> handed (tmp fc ta.a.ty (own fc (expr fc ta.a) ta.a.ty)) ta.a.ty
         | MBorrow ->
             (* a closure written here for a parameter that stays is built in this frame (section 10.2) *)
             (match ta.a.e with
              | XLambda _ when stays !position && stacks_on () -> stack_closure := true
              | XPack p when stays !position && stacks_on () && (match repr (ts fc p.ty) with TAny _ -> false | _ -> true) -> stack_any := true
              | XArray _ when stays !position && stacks_on () && Escape.literal_stays ta.a -> stack_array := true
              | _ -> ());
             let x = expr fc ta.a in
             stack_closure := false;
             stack_any := false;
             stack_array := false;
             let later_writes = List.exists (fun ((_, (la : targ))) -> la.amode = MMut || not (writes_nothing la.a)) later in
             if later_writes && can_change ta.a && not x.owned then begin
               if rc fc ta.a.ty then begin
                 let held = tmp fc ta.a.ty (dup_expr fc.st (ts fc ta.a.ty) x.c) in
                 own_in fc held ta.a.ty;
                 `Arg held
               end else `Arg (tmp fc ta.a.ty x.c)
             end else `Arg (borrow fc x ta.a.ty) in
         (* a closure written here: the code it runs is known, by name *)
         (match ta.a.e with XLambda _ when !last_closure <> "" -> codes := (!position, !last_closure) :: !codes | _ -> ());
         (* an iterator made here by a call of a function that yields: its instance is known *)
         (match ta.a.e with
          | XCall (CFn (u, _), _, _) when !last_instance <> ""
              && (match Hashtbl.find_opt fc.st.prog.fns u with
                  | Some f -> List.mem "yield" f.fsig.smods && not (hands_on f.fbody)
                  | None -> false) ->
              producers := (!position, !last_instance) :: !producers
          | _ -> ());
         r)
       (List.combine needs soft)
       (with_later (List.combine params targs))) in
  List.iter (disown fc) !taken;
  strings

and call fc (e : texpr) (cl : callee) (targs : targ list) convs : r =
  let st = fc.st in
  let t = ts fc e.ty in
  match cl with
  | CFn (uname, tys) ->
      let tys = List.map (ts fc) tys in
      let tf = Hashtbl.find st.prog.fns uname in
      (match tf.fsig.smodule, tf.fsig.sdisplay, tys, targs with
       | "core", ("sort" | "reverse" as name), [ TInt (IInt | I64) ], [ arg ] ->
           let lv = place_lvalue_of_expr fc arg.a in
           line fc "stn_array_%s_i64(&%s);" name lv;
           { c = "0"; owned = false }
       | "core", "order_of", [ TInt (IInt | I64) ], [ keys ] ->
           let kv = borrow fc (expr fc keys.a) keys.a.ty in
           { c = Printf.sprintf "stn_array_order_i64(%s, %s)" kv (elem_ops st (TInt IInt)); owned = true }
       | "core", "binary_search", [ TInt (IInt | I64) ], [ arr; item ] ->
           (* the arguments as any call has them: the array is taken before the item runs *)
           let av, iv = match args_c fc [ (MBorrow, ts fc arr.a.ty); (MBorrow, ts fc item.a.ty) ] targs with
             | [ a; i ] -> (a, tmp fc (ts fc item.a.ty) i) | _ -> assert false in
           let at = tmp fc (TInt IInt) (Printf.sprintf "stn_array_bsearch_i64(%s, %s)" av iv) in
           let res = fresh st "_bs" in
           line fc "%s %s;" (ct fc t) res;
           line fc "if (%s >= 0) {" at;
           let some = construct fc t 1 [ at ] in
           line fc "  %s = %s;" res some.c;
           line fc "} else {";
           let none = construct fc t 0 [] in
           line fc "  %s = %s;" res none.c;
           line fc "}";
           { c = res; owned = false }
       | "core", "contains", [ TInt (IInt | I64) ], [ arr; item ] ->
           let av, iv = match args_c fc [ (MBorrow, ts fc arr.a.ty); (MBorrow, ts fc item.a.ty) ] targs with
             | [ a; i ] -> (a, tmp fc (ts fc item.a.ty) i) | _ -> assert false in
           { c = Printf.sprintf "stn_array_contains_i64(%s, %s)" av iv; owned = false }
       | "core", "or", _, [ sum; fallback ]
         when not (rc fc sum.a.ty) ->
           let sum_ty = ts fc sum.a.ty in
           (match repr sum_ty with
            | TNamed (("Option" | "Result" as name), _) when layout st sum_ty = LInline ->
                let success = if name = "Option" then 1 else 0 in
                let data = List.nth (variants st sum_ty) success |> fst in
                let sv = tmp fc sum_ty (expr fc sum.a).c in
                (* The default is evaluated eagerly, even on a success. *)
                let default = tmp fc t (expr fc fallback.a).c in
                { c = Printf.sprintf "(%s == %d ? %s : %s)"
                          (tag_of st sum_ty sv) success (variant_field st sum_ty data 0 sv) default;
                  owned = false }
            | _ -> call_instance fc e uname tys tf.fsig targs convs)
       | _ -> call_instance fc e uname tys tf.fsig targs convs)
  | CBuiltin (name, tys) -> builtin fc e name (List.map (ts fc) tys) targs convs
  | CTrait (tr, ta, m, self, _) when (match repr (ts fc self) with TAny _ -> true | _ -> false) ->
      any_call fc e tr (List.map (ts fc) ta) m (ts fc self) targs convs
  | CTrait (tr, ta, m, self, own) -> (
      let self = ts fc self and ta = List.map (ts fc) ta in
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) tr ta m self with
      | Some (f, ftys) ->
          let tf = Hashtbl.find st.prog.fns f in
          (* the impl's own type arguments, then the method's *)
          call_instance fc e f (ftys @ List.map (ts fc) own) tf.fsig targs convs
      | None -> prim_trait fc e tr m self targs)
  | CClosure f ->
      let fv = borrow fc (expr fc f) f.ty in
      let fty = match repr (ts fc f.ty) with TFn ft -> ft | _ -> assert false in
      let ps = fty.fps in
      let avs = args_c fc ps targs in
      (* A closure whose body only fails has the result type Never, which its code writes as Unit,
         while the call may be used at any type: the call is made at the closure's own type, and
         since it never returns a value, the value at the type of the call is one that is never read *)
      let never = repr (ts fc fty.fret) = TNever in
      let rt = if never then fty.fret else t in
      let res = fresh st "_r" and ev = fresh st "_e" in
      line fc "%s %s; StnError %s;" (ct fc rt) res ev;
      let sigc = Printf.sprintf "uint8_t (*)(StnClosure*, %s*, StnError*%s)" (ct fc rt)
          (String.concat "" (List.map (fun (m, pt) -> ", " ^ (match m with MMut -> ct fc pt ^ "*" | _ -> ct fc pt)) ps)) in
      let code = match f.e with
        | XVar v when Hashtbl.mem known_code v.vid -> Hashtbl.find known_code v.vid
        | XVar v when (match Hashtbl.find_opt fc.vars v.vid with Some (VDirect n) -> Hashtbl.mem code_locals n | _ -> false) ->
            Printf.sprintf "((%s)%s_code)" sigc (var_name v)
        | _ -> Printf.sprintf "((%s)%s->code)" sigc fv in
      line fc "if (__builtin_expect(%s(%s, &%s, &%s%s), 0)) {" code fv res ev
        (String.concat "" (List.map (fun a -> ", " ^ a) avs));
      fc.ind <- fc.ind + 1;
      apply_convs fc convs ev;
      propagate fc ev;
      fc.ind <- fc.ind - 1;
      line fc "}";
      if never && repr (ts fc t) <> TNever then { c = (match repr (ts fc t) with TUnit -> "0" | _ -> dead_value fc t); owned = false }
      else { c = res; owned = true }

(* The method table of [any] for the concrete type [at], and the release function of its
   box. One wrapper per method takes the box and forwards the payload to the impl's
   function; an impl that cannot fail is adapted to a trait method that can (section 3.4). *)
and any_vtable st (l : Syntax.loc) (any : ty) (at : ty) : string =
  let tr, ta = match repr any with TAny (tr, ta) -> (tr, ta) | _ -> assert false in
  let info = Hashtbl.find st.prog.traits tr in
  let s = List.combine info.trparams ta in
  let am = mangle any and cm = mangle_eff at in
  let cc = cty st at in
  (* the box is released by the representation of its value alone *)
  let crel = mangle at in
  if not (Hashtbl.mem st.defined ("anyrel_" ^ crel)) then begin
    Hashtbl.replace st.defined ("anyrel_" ^ crel) ();
    pr st.protos "static void anyrel_%s(void* p);\n" crel;
    Buffer.add_string st.helpers (release_fn ("anyrel_" ^ crel) ""
      (if needs_rc st at then drop_stmt st at (Printf.sprintf "(*(%s*)((StnAnyBox*)p)->data)" cc) else ""))
  end;
  let key = "vt_" ^ am ^ "__" ^ cm in
  if not (Hashtbl.mem st.defined key) then begin
    Hashtbl.replace st.defined key ();
    ensure_type st any;
    let entries =
      List.map
        (fun (m, (sg : fsig)) ->
          let recv = Printf.sprintf "*(%s*)b->data" cc in
          let w = Printf.sprintf "vtw_%s__%s__%s" am cm (c_ident m) in
          match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) tr ta m at with
          | None when tr = "Show" && m = "show" ->
              (* the built-in Show of a primitive, tuple or derived type: formatted by the
                 runtime's own code, as a direct call would *)
              let fc = { st; b = Buffer.create 64; ind = 0; sub = []; frames = []; can_fail = false; ret = TStr; vars = Hashtbl.create 1;
                         self_struct = None; cached = Hashtbl.create 4; natural_max = Hashtbl.create 4; unique_arrays = []; loop_indices = []; checked_ranges = []; unchecked_pops = []; lend = None } in
              pr st.helpers "static StnStr %s(StnAnyBox* b) { return %s; }\n" w (show_call fc at (Printf.sprintf "(%s)" recv));
              (m, w)
          | None -> unsupported l "%s cannot be used as %s: its implementation of %s is built in and has no method table" (show_ty at) (show_ty any) tr
          | Some (f, ftys) ->
          let impl_sg = (Hashtbl.find st.prog.fns f).fsig in
          (* a call through the table hands over whatever it was given *)
          if List.mem "inplace" impl_sg.smods && List.exists (fun (md, _, pt, _) -> md = MTake && boxy st pt) impl_sg.sparams then
            raise (Syntax.Error ("E0611", l, Printf.sprintf
              "the method '%s' is an inplace fn with a take parameter, which must be handed a unique value, and a call through 'any' cannot check that" m));
          (* the type checker keeps an impl from failing where its trait method cannot; the
             table calls the impl as the trait describes, so the two must agree *)
          if sig_can_fail_sg impl_sg && not (sig_can_fail_sg sg) then
            unsupported l "%s: the impl of %s.%s can fail, but the trait method cannot" (show_ty at) tr m;
          let iname = !request_instance st f ftys in
          let ps = List.mapi (fun i (md, _, pt, _) -> (md, subst s pt, Printf.sprintf "p%d" i)) (List.tl sg.sparams) in
          let ret = cty st (subst s sg.sret) in
          let plist = String.concat "" (List.map (fun (md, pt, n) -> ", " ^ param_decl st md pt n) ps) in
          let args = String.concat "" (List.map (fun (_, _, n) -> ", " ^ n) ps) in
          (if sig_can_fail_sg sg then begin
             if sig_can_fail_sg impl_sg then
               pr st.helpers "static uint8_t %s(%s* _out, StnError* _err, StnAnyBox* b%s) { return %s(_out, _err, %s%s); }\n" w ret plist iname recv args
             else
               pr st.helpers "static uint8_t %s(%s* _out, StnError* _err, StnAnyBox* b%s) { *_out = %s(%s%s); return 0; }\n" w ret plist iname recv args
           end else
             pr st.helpers "static %s %s(StnAnyBox* b%s) { return %s(%s%s); }\n" ret w plist iname recv args);
          (m, w))
        info.trmethods_
    in
    pr st.helpers "static const StnVt_%s %s = { %s };\n" am key
      (if entries = [] then "0" else String.concat ", " (List.map (fun (m, w) -> Printf.sprintf ".%s = %s" (vt_member m) w) entries))
  end;
  key

(* a call of a trait method on a trait value: through the method table of its box *)
and any_call fc (e : texpr) tr ta m (self : ty) (targs : targ list) convs : r =
  let st = fc.st in
  let t = ts fc e.ty in
  ensure_type st self;
  let info = Hashtbl.find st.prog.traits tr in
  let sg = List.assoc m info.trmethods_ in
  let s = List.combine info.trparams ta in
  let ps = List.map (fun (md, _, pt, _) -> (md, subst s pt)) (List.tl sg.sparams) in
  let recv = List.hd targs in
  let rv = tmp fc self (borrow fc (expr fc recv.a) recv.a.ty) in
  (* a parameter that the trait's method declares local, or that stays in every impl, stays whichever impl runs (section 10.5) *)
  let avs = args_c ~stays:(fun i -> Escape.trait_stays tr m (i + 1)) fc ps (List.tl targs) in
  let rest = String.concat "" (List.map (fun a -> ", " ^ a) avs) in
  let fp = Printf.sprintf "%s.vt->%s" rv (vt_member m) in
  if sig_can_fail_sg sg then begin
    let res = fresh st "_r" and ev = fresh st "_e" in
    line fc "%s %s; StnError %s;" (ct fc t) res ev;
    line fc "if (__builtin_expect(%s(&%s, &%s, %s.box%s), 0)) {" fp res ev rv rest;
    fc.ind <- fc.ind + 1;
    apply_convs fc convs ev;
    propagate fc ev;
    fc.ind <- fc.ind - 1;
    line fc "}";
    { c = res; owned = true }
  end else
    { c = tmp fc t (Printf.sprintf "%s(%s.box%s)" fp rv rest); owned = true }

and call_instance fc (e : texpr) uname tys (sg : fsig) targs convs : r =
  let st = fc.st in
  let t = ts fc e.ty in
  (* main is not compiled hot (see emit_fn), and a function that loops, inlined into it, would lose
     that; main calls it through an entry that is hot and never inlined, where it is inlined *)
  let entry name =
    let is_main = match st.prog.main with Some m -> m = uname | None -> false in
    if !(st.in_main) && sg.slend = None && not (List.mem "yield" sg.smods) && not is_main && loops st uname then begin
      if not (Hashtbl.mem st.entries name) then Hashtbl.replace st.entries name ("", "");
      entry_name name
    end else name in
  let in_region = tys = [] && Escape.is_builder uname
                  && ((!region_entry && Escape.region_site e) || (vs_on () && built_spine e) || (match !region_next with Some x -> x == e | None -> false)) in
  if in_region && not !region_entry then region_taken := true;
  let name = if in_region then lazy (region_instance st uname) else lazy (entry (!request_instance st uname tys)) in
  let s = List.combine (List.map fst sg.stparams) tys in
  let ps = List.mapi (fun i (m, _, pt, _) -> ((if Hashtbl.mem st.demoted (uname, i) then MBorrow else m), subst s pt)) sg.sparams in
  if sg.slend <> None then begin
    (* every parameter it can lend from is passed by address, so the place outlives
       the call; the pointer is good for the rest of the caller's statement *)
    let rec after = function [] -> [] | _ :: rest -> rest :: after rest in
    let avs =
      arg_strings fc
        (List.map2
           (fun ((m, _), later) ta ->
             (* a borrowed place a later argument may replace is held as it is now *)
             let later = { ta.a with e = XTuple (List.map (fun (x : targ) -> x.a) later) } in
             match m with
             | MMut -> let finish = place_deferred_of_expr fc ta.a in hold_busy fc ta.a; `Addr (finish, ts fc ta.a.ty)
             | MTake -> `Arg (tmp fc ta.a.ty (own fc (expr fc ta.a) ta.a.ty))
             | MBorrow -> (
                 (* a value with no count is copied as it is now *)
                 match to_place fc ta.a with
                 | Some p when not (may_change ta.a later) ->
                     `Addr (place_deferred ~write:false fc p, ts fc ta.a.ty)
                 | Some _ when rc fc ta.a.ty -> `Arg ("&" ^ hold_source fc ta.a (expr fc ta.a) later)
                 | _ -> `Arg ("&" ^ tmp fc ta.a.ty (borrow fc (expr fc ta.a) ta.a.ty))))
           (List.combine ps (after targs)) targs)
    in
    let p = fresh st "_lp" in
    line fc "%s* %s = %s(%s);" (ct fc t) p (Lazy.force name) (String.concat ", " avs);
    { c = "(*" ^ p ^ ")"; owned = false }
  end else
  let codes = ref [] and producers = ref [] in
  let avs = args_c ~codes ~producers ~stays:(Escape.stays uname) ~needs:(u_needs fc uname sg tys) ~soft:(u_soft uname sg) ~callee:(Printf.sprintf "'%s'" (if sg.sdisplay = "" then sg.sname else sg.sdisplay)) fc ps targs in
  (* sort_by with a comparison whose code is known here, a closure written at the call or a local
     function: the sort is written here, with a helper for that comparison, which it calls by name
     (see sortby_helper); any other comparison goes through the instance, by its pointer *)
  let sort_code =
    match sg.smodule, sg.sdisplay, tys, targs, avs with
    | "core", "sort_by", [ _ ], [ _; f ], [ _; _ ] -> (
        match f.a.e with
        | XLambda _ when !last_closure <> "" -> Some !last_closure
        | XVar v when Hashtbl.mem known_code v.vid -> Some (Hashtbl.find known_code v.vid)
        | _ -> None)
    | _ -> None in
  match sort_code with
  | Some cf ->
      let elt = List.hd tys in
      let c = cty st elt in
      let helper = sortby_helper ~code:cf st elt in
      let xs = List.nth avs 0 and clo = List.nth avs 1 in
      let n = fresh st "_sn" and buf = fresh st "_sb" and ev = fresh st "_e" and failed = fresh st "_sf" in
      line fc "size_t %s = (size_t)(*%s)->len;" n xs;
      line fc "if (%s > 1) {" n;
      fc.ind <- fc.ind + 1;
      line fc "stn_array_make_unique(%s);" xs;
      line fc "%s* %s = (%s*)stn_sort_buffer(%s, sizeof(%s));" c buf c n c;
      line fc "StnError %s;" ev;
      line fc "uint8_t %s = %s((%s*)(*%s)->data, %s, %s, %s, NULL, &%s);" failed helper c xs n buf clo ev;
      line fc "stn_sort_buffer_free(%s);" buf;
      line fc "if (__builtin_expect(%s, 0)) {" failed;
      fc.ind <- fc.ind + 1;
      if sig_can_fail sg then begin apply_convs fc convs ev; propagate fc ev end
      else line fc "stn_trap(\"unhandled failure\", __FILE__, __LINE__, 0, \"a failure reached a function that cannot fail\");";
      fc.ind <- fc.ind - 1;
      line fc "}";
      fc.ind <- fc.ind - 1;
      line fc "}";
      { c = "0"; owned = false }
  | None ->
  let bounds =
    if !instance_bounds <> [] || env_on "STN_NO_BOUNDS" then [] else
    List.concat (List.mapi (fun i ((m, pt), (ta : targ)) ->
        match m, repr pt, natural_value fc ta.a with
        | (MBorrow | MTake), TInt (IInt | I64), Some v when v < Int64.shift_left 1L 62 ->
            (* rounded up to one less than a power of two, so that calls with nearby bounds share an instance *)
            let r = ref 1L in
            while !r <= v do r := Int64.shift_left !r 1 done;
            [ (i, Int64.pred !r) ]
        | _ -> []) (List.combine ps targs)) in
  let name = match (if in_region then None else spec_instance ~bounds st uname tys targs !codes !producers) with
    | Some cname -> entry cname
    | None -> Lazy.force name in
  last_instance := name;
  if sig_can_fail sg then begin
    let res = fresh st "_r" and ev = fresh st "_e" in
    line fc "%s %s; StnError %s;" (ct fc t) res ev;
    line fc "if (__builtin_expect(%s(&%s, &%s%s), 0)) {" name res ev (String.concat "" (List.map (fun a -> ", " ^ a) avs));
    fc.ind <- fc.ind + 1;
    apply_convs fc convs ev;
    propagate fc ev;
    fc.ind <- fc.ind - 1;
    line fc "}";
    { c = res; owned = true }
  end else
    { c = tmp fc t (Printf.sprintf "%s(%s)" name (String.concat ", " avs)); owned = true }

(* A call that gives a closure whose code is known here, written at the call or a name for one,
   to a parameter that the function calls: the call is made to an instance of its own, in which a
   call of that parameter calls the code by name, so that the C compiler can write it in place,
   as Rust does with a closure, which has a type of its own. A parameter that is a cell, or that
   is mut, may be another closure by the time it is called, and is left alone. *)
and spec_instance ?(bounds = []) st uname tys (targs : targ list) (codes : (int * string) list) (producers : (int * string) list) : string option =
  if env_on "STN_NO_SPECIALIZE" then None else
  let tf = Hashtbl.find st.prog.fns uname in
  if List.length tf.fparams <> List.length targs then None else
  let known = List.concat (List.mapi (fun i ((pv : var), (ta : targ)) ->
      let code = match ta.a.e with
        | XLambda _ -> List.assoc_opt i codes
        | XVar v -> Hashtbl.find_opt known_code v.vid
        | _ -> None in
      match code with
      | Some c when not pv.vcell && not pv.vmut && ta.amode <> MMut && calls_param tf pv -> [ (i, c) ]
      | _ -> []) (List.combine tf.fparams targs)) in
  (* A call that the function reaches from an instance of itself written for known closures, by
     recursion direct or through others: a closure written in that instance has code of its own,
     and an instance for it would write a closure with code of its own again, without end. Such a
     call is given an instance only for the closures that instance was written for, as when it
     passes its own parameter on; any others are called through their value. *)
  let known =
    if known = [] then known else begin
      let rec mine from depth acc =
        if depth > 10_000 then acc else
        let acc = match Hashtbl.find_opt spec_codes from, Hashtbl.find_opt st.asked_by from with
          | Some k, Some (u, _, _) when u = uname -> k :: acc
          | _ -> acc in
        match Hashtbl.find_opt st.asked_by from with
        | Some (_, _, parent) when parent <> from -> mine parent (depth + 1) acc
        | _ -> acc in
      match mine !(st.compiling) 0 [] with
      | [] -> known
      | ks -> if List.mem known ks then known else []
    end in
  (* A function that yields and reads an iterator it is given, given one made at the call by
     another function that yields: an instance of its own asks that one for its values by name,
     once it has checked the iterator is still that one (stn_iter_next_as), which holds whatever
     the function does with the parameter (a take parameter may be given another), so that the C
     compiler can write one into the other where the loop was not fused (bench/iter). *)
  let fed =
    if not (List.mem "yield" tf.fsig.smods) || env_on "STN_NO_PRODUCER" then [] else
    List.filter (fun (i, _) ->
        i < List.length tf.fparams
        && not (List.nth tf.fparams i).vcell) producers
    |> List.sort compare in
  (* A small function given nonnegative integers whose bounds are known at the call, by a loop over
     a range or the length of an array: an instance of its own knows them too, and writes as plain C
     the arithmetic they prove cannot overflow (bench/spectral, whose A(i, j) is called with
     indices). GCC finds some of this itself, from the overflow checks it has already passed;
     Clang does not. Only a function with integer arithmetic, and few nodes, is copied; an
     instance written for bounds asks for no more such instances, so a recursive function gets
     one copy at most. *)
  let bounded =
    if bounds = [] || List.mem "yield" tf.fsig.smods then [] else begin
      let nodes = ref 0 and arith = ref false in
      walk_texpr (fun (x : texpr) ->
          incr nodes;
          match x.e, x.ty with
          | XBin ((Add | Mul | Div | Mod), _, _), TInt (IInt | I64) -> arith := true
          | _ -> ()) (fun _ -> incr nodes) tf.fbody;
      if not !arith || !nodes > 64 then []
      else List.filter (fun (i, _) -> let pv = List.nth tf.fparams i in not pv.vmut && not pv.vcell) bounds
    end in
  let bounded =
    let key = inst_name uname tys ^ "__n" ^ String.concat "_" (List.map (fun (i, b) -> Printf.sprintf "%d_%Ld" i b) bounded) in
    if bounded = [] || Hashtbl.mem bounded_copies key then bounded
    else begin
      let base = inst_name uname tys in
      let n = Option.value ~default:0 (Hashtbl.find_opt bounded_copies base) in
      if n >= 2 then [] else begin Hashtbl.replace bounded_copies base (n + 1); Hashtbl.replace bounded_copies key 1; bounded end
    end in
  if known = [] && fed = [] && bounded = [] then None else begin
    let base = inst_name uname tys in
    let strip c = if Filename.check_suffix c "_code" then Filename.chop_suffix c "_code" else c in
    (* each known closure and each producer is named with its parameter's position: the same
       closures given in another order are another instance *)
    let cname = base ^ (if known = [] then "" else "__k" ^ String.concat "_" (List.map (fun (i, c) -> Printf.sprintf "%d%s" i (strip c)) known))
                ^ (if fed = [] then "" else "__p" ^ String.sub (Digest.to_hex (Digest.string (String.concat "," (List.map (fun (i, c) -> Printf.sprintf "%d:%s" i c) fed)))) 0 8)
                (* each bound is 2^bits - 1: the parameter's position and its bits *)
                ^ (if bounded = [] then "" else "__n" ^ String.concat "_" (List.map (fun (i, b) ->
                    let bits = ref 0 and v = ref b in
                    while !v <> 0L do incr bits; v := Int64.shift_right_logical !v 1 done;
                    Printf.sprintf "%d_%d" i !bits) bounded)) in
    if not (Hashtbl.mem st.instances cname) then begin
      Hashtbl.replace st.instances cname ();
      if known <> [] then Hashtbl.replace spec_codes cname known;
      if fed <> [] then Hashtbl.replace spec_producers cname fed;
      if bounded <> [] then Hashtbl.replace spec_bounds cname bounded;
      let size = List.fold_left (fun n t -> n + type_size t) 0 tys in
      Hashtbl.replace st.asked_by cname (uname, size, !(st.compiling));
      Queue.add (cname, uname, tys) st.queue
    end;
    Some cname
  end

(* whether the body of [tf] calls its parameter [pv] *)
and calls_param (tf : tfn) (pv : var) : bool =
  let found = ref false in
  walk_texpr (fun (x : texpr) -> match x.e with
      | XCall (CClosure { e = XVar v; _ }, _, _) when v.vid = pv.vid -> found := true
      | _ -> ()) (fun _ -> ()) tf.fbody;
  !found

(* a named function used as a value: a constant closure block (section 13.1) *)
and fn_closure fc uname tys : string =
  let st = fc.st in
  let key = "fnclo_" ^ inst_name uname tys in
  if not (Hashtbl.mem st.defined key) then begin
    Hashtbl.replace st.defined key ();
    let tf = Hashtbl.find st.prog.fns uname in
    let sg = tf.fsig in
    let s = List.combine (List.map fst sg.stparams) tys in
    let ps = List.mapi (fun i (m, _, pt, _) -> (m, subst s pt, Printf.sprintf "a%d" i)) sg.sparams in
    let ret = subst s sg.sret in
    let name = !request_instance st uname tys in
    let b = Buffer.create 256 in
    pr b "static uint8_t %s_code(StnClosure* self, %s* out, StnError* err%s) {\n" key (cty st ret)
      (String.concat "" (List.map (fun (m, t, n) -> ", " ^ param_decl st m t n) ps));
    (* a take parameter arrives owned; the callee takes it over *)
    if sig_can_fail sg then pr b "  return %s(out, err%s);\n}\n" name (String.concat "" (List.map (fun (_, _, n) -> ", " ^ n) ps))
    else pr b "  *out = %s(%s);\n  return 0;\n}\n" name (String.concat ", " (List.map (fun (_, _, n) -> n) ps));
    pr st.protos "static uint8_t %s_code(StnClosure* self, %s* out, StnError* err%s);\n" key (cty st ret)
      (String.concat "" (List.map (fun (m, t, n) -> ", " ^ param_decl st m t n) ps));
    Buffer.add_buffer st.funcs b;
    pr st.helpers "static StnClosure %s = { { 1, 0, STN_NOCOUNT, 0 }, (void*)%s_code, NULL };\n" key key
  end;
  "(&" ^ key ^ ")"

and prim_trait fc (e : texpr) tr m self (targs : targ list) : r =
  let st = fc.st in
  let args () = List.map (fun ta -> borrow fc (expr fc ta.a) ta.a.ty) targs in
  match tr with
  | "Show" -> (
      let a = List.hd (args ()) in
      { c = tmp fc TStr (show_call fc self a); owned = true })
  | "Eq" ->
      let a = args () in
      { c = eq_call fc self (List.nth a 0) (List.nth a 1); owned = false }
  | "Ord" ->
      let a = args () in
      { c = cmp_call fc self (List.nth a 0) (List.nth a 1); owned = false }
  | "Add" | "Sub" | "Mul" | "Div" ->
      let op = match tr with "Add" -> Add | "Sub" -> Sub | "Mul" -> Mul | _ -> Div in
      (match targs with
       | [ a; b ] -> binop fc e op a.a b.a
       | _ -> assert false)
  | "Default" -> (
      match repr self with
      | TStr -> { c = str_lit st ""; owned = false }
      | TFloat | TF32 -> { c = "0.0"; owned = false }
      | _ -> { c = "0"; owned = false })
  | "Hash" -> { c = "0"; owned = false }
  | _ -> unsupported e.l "trait %s on %s" tr (show_ty self)

(* show: an owned StnStr for a borrowed value *)
and show_call fc t (a : string) : string =
  let st = fc.st in
  match repr t with
  | TInt U64 -> Printf.sprintf "stn_show_u64(%s)" a
  | TInt (U32 | U16 | U8) -> Printf.sprintf "stn_show_i64((int64_t)%s)" a
  | TInt _ -> Printf.sprintf "stn_show_i64((int64_t)%s)" a
  | TFloat -> Printf.sprintf "stn_show_f64(%s)" a
  | TF32 -> Printf.sprintf "stn_show_f32(%s)" a
  | TBool -> Printf.sprintf "stn_show_bool(%s)" a
  | TChar -> Printf.sprintf "stn_show_char(%s)" a
  | TUnit | TNever -> "stn_show_unit()"
  | TStr -> Printf.sprintf "stn_str_dup(%s)" a
  | TDur -> Printf.sprintf "stn_show_dur(%s)" a
  | TBytes -> Printf.sprintf "stn_show_bytes(%s)" a
  | TErr _ -> Printf.sprintf "stn_show_error(%s)" a
  | TAny ("Show", _) -> Printf.sprintf "%s.vt->%s(%s.box)" a (vt_member "show") a
  | _ -> (
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) "Show" [] "show" t with
      | Some (f, ftys) -> Printf.sprintf "%s(%s)" (!request_instance st f ftys) a
      | None -> (
          match repr t with
          | TTuple ts ->
              let n = "show_" ^ mangle t in
              if not (Hashtbl.mem st.defined n) then begin
                Hashtbl.replace st.defined n ();
                pr st.protos "static StnStr %s(%s x);\n" n (cty st t);
                let parts = List.mapi (fun i et -> Printf.sprintf "%s" (show_call fc et (Printf.sprintf "x.f%d" i))) ts in
                let k = List.length ts in
                let b = Buffer.create 256 in
                pr b "static StnStr %s(%s x) {\n  StnStr p[%d];\n" n (cty st t) (2 * k + 1);
                List.iteri (fun i p -> pr b "  p[%d] = %s;\n" (2 * i + 1) p) parts;
                pr b "  p[0] = %s;\n" (str_lit st "(");
                for i = 1 to k - 1 do pr b "  p[%d] = %s;\n" (2 * i) (str_lit st ", ") done;
                pr b "  p[%d] = %s;\n" (2 * k) (str_lit st ")");
                pr b "  StnStr r = stn_str_concat_n(%d, p);\n" (2 * k + 1);
                List.iteri (fun i _ -> pr b "  STN_STR_DROP(p[%d]);\n" (2 * i + 1)) parts;
                pr b "  return r;\n}\n";
                Buffer.add_buffer st.funcs b
              end;
              Printf.sprintf "%s(%s)" n a
          | _ -> Printf.sprintf "stn_str_new(%s, %d)" (c_string ("<" ^ show_ty t ^ ">")) (String.length (show_ty t) + 2)))

and eq_call fc t a b : string =
  let st = fc.st in
  match repr t with
  | TStr -> Printf.sprintf "stn_str_eq(%s, %s)" a b
  | TInt _ | TFloat | TF32 | TBool | TChar | TDur | TBytes -> Printf.sprintf "((%s) == (%s))" a b
  | TUnit | TNever -> "1"
  | TNamed (("Map" | "Set"), _) -> Printf.sprintf "((uint8_t)stn_map_eq(%s, %s))" a b
  | TNamed ("Ref", _) -> Printf.sprintf "stn_ref_eq(%s, %s)" a b
  | _ -> (
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) "Eq" [] "eq" t with
      | Some (f, ftys) -> Printf.sprintf "%s(%s, %s)" (!request_instance st f ftys) a b
      | None ->
          let n = "eq_" ^ mangle t in
          if not (Hashtbl.mem st.defined n) then begin
            Hashtbl.replace st.defined n ();
            let c = cty st t in
            pr st.protos "static uint8_t %s(%s x, %s y);\n" n c c;
            let body =
              match repr t with
              | TArray et ->
                  Printf.sprintf "if (x->len != y->len) return 0; for (int64_t i = 0; i < x->len; i++) { %s ex = ((%s*)x->data)[i]; %s ey = ((%s*)y->data)[i]; if (!%s) return 0; } return 1;"
                    (cty st et) (cty st et) (cty st et) (cty st et) (eq_call fc et "ex" "ey")
              | TTuple ts -> "return " ^ String.concat " && " ("1" :: List.mapi (fun i et -> eq_call fc et (Printf.sprintf "x.f%d" i) (Printf.sprintf "y.f%d" i)) ts) ^ ";"
              | TNamed ("FixedArray", _) ->
                  let et, k = fixed_of t in
                  Printf.sprintf "for (int i = 0; i < %d; i++) { if (!%s) return 0; } return 1;" k (eq_call fc et "x.d[i]" "y.d[i]")
              | TNamed _ when is_struct st t ->
                  "return " ^ String.concat " && " ("1" :: List.map (fun (fnm, et) -> eq_call fc et ("x." ^ fname fnm) ("y." ^ fname fnm)) (struct_fields st t)) ^ ";"
              | TNamed _ ->
                  let arms =
                    List.map
                      (fun ((v : variant_info), fs) ->
                        Printf.sprintf "case %d: return %s;" v.vindex
                          (String.concat " && " ("1" :: List.mapi (fun i (_, et) -> eq_call fc et (variant_field st t v i "x") (variant_field st t v i "y")) fs)))
                      (variants st t)
                  in
                  Printf.sprintf "if (%s != %s) return 0; switch (%s) { %s } return 1;" (tag_of st t "x") (tag_of st t "y") (tag_of st t "x") (String.concat " " arms)
              | TErr _ -> "return x.type_id == y.type_id;"
              | _ -> "return 0;"
            in
            pr st.helpers "static uint8_t %s(%s x, %s y) { %s }\n" n c c body
          end;
          Printf.sprintf "%s(%s, %s)" n a b)

(* The hash of a value, as a uint64_t: SipHash of the bytes of a number or a string, an impl of Hash
   of the program where there is one, and otherwise one SipHash over the words of its parts, in
   order: for a tuple, a struct or a data type its fields (a data type's tag first), for an array
   its length and elements. A part that is a string or has an impl of its own adds its hash as a word. *)
and hash_call fc t a : string =
  let st = fc.st in
  match repr t with
  | TStr -> Printf.sprintf "stn_str_hash(%s)" a
  | TInt _ | TBool | TChar | TDur | TBytes -> Printf.sprintf "stn_hash_u64((uint64_t)(%s))" a
  | TFloat | TF32 -> Printf.sprintf "stn_hash_f64((double)(%s))" a
  | TUnit | TNever -> "((uint64_t)0)"
  | TNamed ("Ref", _) -> Printf.sprintf "stn_hash_u64(stn_ref_bits(%s))" a
  | _ -> (
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) "Hash" [] "hash" t with
      | Some (f, ftys) -> Printf.sprintf "stn_hash_u64((uint64_t)%s(%s))" (!request_instance st f ftys) a
      | None ->
          let n = "hash_" ^ mangle t in
          if not (Hashtbl.mem st.defined n) then begin
            Hashtbl.replace st.defined n ();
            let c = cty st t in
            pr st.protos "static uint64_t %s(%s x);\n" n c;
            pr st.helpers "static uint64_t %s(%s x) { StnSip s; stn_sip_init(&s); %s return stn_sip_finish(&s); }\n" n c (hash_feed fc t "x")
          end;
          Printf.sprintf "%s(%s)" n a)

(* whether a value of type t can hold another value of type t: through its fields, the elements
   of its arrays and tuples, and the fields of the structs and data types those are *)
and holds_itself st (t : ty) : bool =
  let me = mangle t in
  let seen = Hashtbl.create 8 in
  let rec reach (u : ty) =
    let u = repr u in
    let children = match u with
      | TArray et -> [ et ]
      | TTuple ts -> ts
      | TNamed ("FixedArray", [ et; _ ]) -> [ et ]
      | TNamed (("Map" | "Set" | "Pool"), args) -> args
      | TNamed _ when is_struct st u || is_data st u -> by_value_children st u
      | _ -> [] in
    List.exists (fun c ->
        let k = mangle c in
        k = me || (if Hashtbl.mem seen k then false else (Hashtbl.replace seen k (); reach c))) children in
  reach t

(* statements that add the words of a value to the SipHash stream s *)
and hash_feed fc t a : string =
  let st = fc.st in
  match repr t with
  | TInt _ | TBool | TChar | TDur | TBytes -> Printf.sprintf "stn_sip_word(&s, (uint64_t)(%s));" a
  | TFloat | TF32 -> Printf.sprintf "{ double _d = (double)(%s); uint64_t _b; if (_d == 0) _d = 0; memcpy(&_b, &_d, 8); stn_sip_word(&s, _b); }" a
  | TUnit | TNever -> ""
  | TNamed ("Ref", _) -> Printf.sprintf "stn_sip_word(&s, stn_ref_bits(%s));" a
  | TStr -> Printf.sprintf "stn_sip_word(&s, %s);" (hash_call fc t a)
  | _ when Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) "Hash" [] "hash" t <> None ->
      Printf.sprintf "stn_sip_word(&s, %s);" (hash_call fc t a)
  | TArray et ->
      (* names of their own at each level: an element may be an array too *)
      let i = fresh st "_hi" and x = fresh st "_hx" in
      Printf.sprintf "stn_sip_word(&s, (uint64_t)(%s)->len); for (int64_t %s = 0; %s < (%s)->len; %s++) { %s %s = ((%s*)(%s)->data)[%s]; %s }"
        a i i a i (cty st et) x (cty st et) a i (hash_feed fc et x)
  | TTuple ts -> String.concat " " (List.mapi (fun i et -> hash_feed fc et (Printf.sprintf "(%s).f%d" a i)) ts)
  | TNamed ("FixedArray", _) ->
      let et, k = fixed_of t in
      let i = fresh st "_hi" in
      Printf.sprintf "for (int %s = 0; %s < %d; %s++) { %s }" i i k i (hash_feed fc et (Printf.sprintf "(%s).d[%s]" a i))
  | TNamed _ when is_struct st t && holds_itself st t ->
      (* a struct that holds itself, through an array of itself or of another struct that holds
         it: a function of its own, as for a data type below, and for the same reason *)
      let n = "hfeed_" ^ mangle t in
      if not (Hashtbl.mem st.defined n) then begin
        Hashtbl.replace st.defined n ();
        let c = cty st t in
        pr st.protos "static void %s(StnSip* sp, %s x);\n" n c;
        let body = String.concat " " (List.map (fun (fnm, et) -> hash_feed fc et (Printf.sprintf "(x).%s" (fname fnm))) (struct_fields st t)) in
        pr st.helpers "static void %s(StnSip* sp, %s x) { StnSip s = *sp; %s *sp = s; }\n" n c body
      end;
      Printf.sprintf "%s(&s, %s);" n a
  | TNamed _ when is_struct st t -> String.concat " " (List.map (fun (fnm, et) -> hash_feed fc et (Printf.sprintf "(%s).%s" a (fname fnm))) (struct_fields st t))
  | TNamed _ when is_data st t ->
      (* A function of its own for each data type, named before its body is written: a type that
         holds itself, directly or through an array or a tuple, then calls the function where
         writing its fields out in place would never end. It adds to the same stream, so the
         words hashed, and the hash, are what they were. *)
      let n = "hfeed_" ^ mangle t in
      if not (Hashtbl.mem st.defined n) then begin
        Hashtbl.replace st.defined n ();
        let c = cty st t in
        pr st.protos "static void %s(StnSip* sp, %s x);\n" n c;
        let arms =
          List.map
            (fun ((v : variant_info), fs) ->
              Printf.sprintf "case %d: { %s break; }" v.vindex
                (String.concat " " (List.mapi (fun i (_, et) -> hash_feed fc et (variant_field st t v i "x")) fs)))
            (variants st t)
        in
        pr st.helpers "static void %s(StnSip* sp, %s x) { StnSip s = *sp; stn_sip_word(&s, (uint64_t)%s); switch (%s) { %s } *sp = s; }\n"
          n c (tag_of st t "x") (tag_of st t "x") (String.concat " " arms)
      end;
      Printf.sprintf "%s(&s, %s);" n a
  | _ -> Printf.sprintf "stn_sip_word(&s, %s);" (hash_call fc t a)

(* The table of a Map[K, V] or a Set[K]: how its keys are hashed, compared, counted, and its values. *)
and map_ops fc (t : ty) : string =
  let st = fc.st in
  let k, v = match repr t with TNamed ("Map", [ k; v ]) -> (k, Some v) | TNamed ("Set", [ k ]) -> (k, None) | _ -> failwith "cgen: map_ops" in
  let name = "mapops_" ^ mangle t in
  if not (Hashtbl.mem st.defined name) then begin
    Hashtbl.replace st.defined name ();
    let m = mangle t in
    let kc = cty st k in
    pr st.protos "static uint64_t mhash_%s(const void* p);\nstatic int meq_%s(const void* a, const void* b);\nstatic const StnMapOps %s;\n" m m name;
    pr st.helpers "static uint64_t mhash_%s(const void* p) { return %s; }\n" m (hash_call fc k (Printf.sprintf "(*(const %s*)p)" kc));
    pr st.helpers "static int meq_%s(const void* a, const void* b) { return %s; }\n" m
      (eq_call fc k (Printf.sprintf "(*(const %s*)a)" kc) (Printf.sprintf "(*(const %s*)b)" kc));
    let counted (x : ty) = if needs_rc st x then (ignore (elem_ops st x); let xm = mangle x in ("eldup_" ^ xm, "eldrop_" ^ xm)) else ("NULL", "NULL") in
    let kd, kr = counted k in
    let vsize, vd, vr, veq =
      match v with
      | None -> ("0", "NULL", "NULL", "NULL")
      | Some v ->
          let vc = cty st v in
          let vd, vr = counted v in
          let has_eq = Typecheck.find_impl (Typecheck.rtab_of_prog st.prog) "Eq" [] v <> None in
          let veq =
            if has_eq then begin
              Hashtbl.replace st.defined ("mveq_" ^ m) ();
              pr st.protos "static int mveq_%s(const void* a, const void* b);\n" m;
              pr st.helpers "static int mveq_%s(const void* a, const void* b) { return %s; }\n" m
                (eq_call fc v (Printf.sprintf "(*(const %s*)a)" vc) (Printf.sprintf "(*(const %s*)b)" vc));
              "mveq_" ^ m
            end else "NULL"
          in
          (Printf.sprintf "sizeof(%s)" vc, vd, vr, veq)
    in
    (* a key of 64 bits that is compared as a number, or a Str with no Eq of the program's, is hashed
       and compared inside the runtime *)
    let kind = match repr k with TInt (IInt | I64 | U64) | TDur | TBytes -> "STN_KEY_I64" | TStr -> "STN_KEY_STR" | _ -> "0" in
    pr st.helpers "static const StnMapOps %s = { sizeof(%s), %s, mhash_%s, meq_%s, %s, %s, %s, %s, %s, %s };\n" name kc vsize m m kd kr vd vr veq kind
  end;
  "&" ^ name

(* An operation on a Map or Set runs the hash and the equality of its keys, and a comparison of
   two maps the equality of their values, from inside the runtime, through the table the map
   carries. The code of the operation therefore does not name them. For the checks of section
   9.6, which read that code, they are named here: a hash written in the program that allocates
   is an allocation of every lookup. Keys the runtime hashes itself, integers and strings, have
   nothing to name. *)
and touch_keys fc (e : texpr) =
  let st = fc.st in
  let operands = match e.e with
    | XCall (_, args, _) -> List.map (fun a -> a.a.ty) args
    | XIndex (a, _) -> [ a.ty ]
    | XBin (_, a, b) -> [ a.ty; b.ty ]
    | _ -> [] in
  let compares = match e.e with
    | XCall (CTrait (("Eq" | "Ord"), _, _, _, _), _, _) -> true
    | _ -> false in
  List.iter (fun (t : ty) ->
      let t = ts fc t in
      match repr t with
      | TNamed ("Map", [ k; _ ]) | TNamed ("Set", [ k ]) ->
          let runtime_key = match repr k with TInt (IInt | I64 | U64) | TDur | TBytes | TStr -> true | _ -> false in
          let m = mangle t in
          ignore (map_ops fc t);
          if not runtime_key then line fc "(void)mhash_%s; (void)meq_%s;" m m;
          if compares && Hashtbl.mem st.defined ("mveq_" ^ m) then line fc "(void)mveq_%s;" m
      | _ -> ()) operands

(* a lookup of the key k in the table m, inline when the key is a 64-bit integer *)
and map_find_call (kt : ty) m k =
  match repr kt with
  | TInt (IInt | I64 | U64) | TDur | TBytes -> Printf.sprintf "stn_map_find_i64(%s, (uint64_t)%s)" m k
  | TStr -> Printf.sprintf "stn_map_find_str(%s, %s)" m k
  | _ -> Printf.sprintf "stn_map_find(%s, &%s)" m k

and cmp_call fc t a b : string =
  let st = fc.st in
  match repr t with
  | TStr -> Printf.sprintf "((int64_t)stn_str_cmp(%s, %s))" (sref fc a) (sref fc b)
  | TInt _ | TFloat | TF32 | TBool | TChar | TDur | TBytes -> Printf.sprintf "((int64_t)(((%s) > (%s)) - ((%s) < (%s))))" a b a b
  | _ -> (
      match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) "Ord" [] "cmp" t with
      | Some (f, ftys) -> Printf.sprintf "%s(%s, %s)" (!request_instance st f ftys) a b
      | None -> "0")

(* The multiplier, shift and correction that divide a signed 64-bit integer by d >= 3, d not a
   power of two, with a multiply (Hacker's Delight, section 10-4): q is the high half of x * m,
   plus x when [add], shifted right by s, plus one when x is negative. Clang, knowing a value is not
   negative, divides it as unsigned, which for divisors such as 7 takes a longer sequence, so the
   runtime does it this way when compiled by clang (stn_div_magic). *)
and signed_magic (d : int64) : (int64 * int * bool) option =
  if Int64.compare d 3L < 0 || Int64.logand d (Int64.sub d 1L) = 0L then None
  else begin
    let ( <. ) a b = Int64.unsigned_compare a b < 0 and ( >=. ) a b = Int64.unsigned_compare a b >= 0 in
    let two63 = Int64.min_int in
    let anc = Int64.sub (Int64.sub two63 1L) (Int64.unsigned_rem two63 d) in
    let q1 = ref (Int64.unsigned_div two63 anc) in
    let r1 = ref (Int64.sub two63 (Int64.mul !q1 anc)) in
    let q2 = ref (Int64.unsigned_div two63 d) in
    let r2 = ref (Int64.sub two63 (Int64.mul !q2 d)) in
    let p = ref 63 in
    let continue = ref true in
    while !continue do
      incr p;
      q1 := Int64.mul 2L !q1; r1 := Int64.mul 2L !r1;
      if !r1 >=. anc then begin q1 := Int64.add !q1 1L; r1 := Int64.sub !r1 anc end;
      q2 := Int64.mul 2L !q2; r2 := Int64.mul 2L !r2;
      if !r2 >=. d then begin q2 := Int64.add !q2 1L; r2 := Int64.sub !r2 d end;
      let delta = Int64.sub d !r2 in
      continue := !q1 <. delta || (!q1 = delta && !r1 = 0L)
    done;
    let m = Int64.add !q2 1L in
    Some (m, !p - 64, Int64.compare m 0L < 0)
  end

(* The multiplier and shift that divide 0 <= x < 2^63 by d >= 3, d not a power of two, as
   (x * m) >> (64 + s) taken unsigned with no correction: s is ceil(log2 d) - 1 and m is
   ceil(2^(64 + s) / d), which is below 2^64, and whose error m * d - 2^(64 + s) is below
   d <= 2^(s + 1), small enough for every x below 2^63 (Hacker's Delight, section 10-9). *)
and unsigned_magic (d : int64) : int64 * int =
  let ( >=. ) a b = Int64.unsigned_compare a b >= 0 in
  let l = ref 0 in
  while Int64.unsigned_compare (Int64.shift_left 1L !l) d < 0 do incr l done;
  let s = !l - 1 in
  (* floor(2^(64 + s) / d) by long division; d < 2^63, so 2r + 1 does not overflow *)
  let q = ref 0L and r = ref 0L in
  for i = 64 + s downto 0 do
    r := Int64.add (Int64.mul 2L !r) (if i = 64 + s then 1L else 0L);
    q := Int64.mul 2L !q;
    if !r >=. d then begin q := Int64.add !q 1L; r := Int64.sub !r d end
  done;
  (Int64.add !q 1L, s)

(* x % d == 0 (or != 0) for an Int x and a literal d that is not a power of two, as a multiply
   and a compare (Granlund and Montgomery; Lemire, Kaser and Kurz for the signed form): d is
   d0 * 2^k with d0 odd, P the inverse of d0 modulo 2^64, and x is a multiple of d when
   rotr(x * P + A, k) <= Q. GCC finds this itself outside loops; inside one both compilers lose
   it to their rewriting of the counter, and clang then divides in full. For a value known not to
   be negative A is 0 and Q is floor((2^64 - 1) / d); otherwise A = floor((2^63 - 1) / d0) with its
   low k bits cleared, and Q = 2A / 2^k. *)
and divisibility fc op (a : texpr) (b : texpr) : r option =
  let lit (e : texpr) = match e.e with XLit (LInt l) -> Some (Values.parse_int_lit l) | _ -> None in
  let modulus (e : texpr) =
    match e.e with
    | XBin (Mod, x, d) -> (
        match repr (ts fc x.ty), lit d with
        | TInt (IInt | I64), Some d when Int64.compare d 2L >= 0 -> Some (x, d)
        | _ -> None)
    | _ -> None
  in
  let case = match op with
    | Eq | Ne -> (
        match modulus a, lit b, lit a, modulus b with
        | Some m, Some 0L, _, _ | _, _, Some 0L, Some m -> Some m
        | _ -> None)
    | _ -> None
  in
  match case with
  | None -> None
  | Some (x, d) ->
      let k = ref 0 and d0 = ref d in
      while Int64.logand !d0 1L = 0L do d0 := Int64.shift_right_logical !d0 1; incr k done;
      if !d0 = 1L then None
      else begin
        let p = ref !d0 in
        for _ = 1 to 6 do p := Int64.mul !p (Int64.sub 2L (Int64.mul !d0 !p)) done;
        let bound = natural_bound fc x in
        let xv = borrow fc (expr fc x) x.ty in
        let c =
          match bound with
          | Some n when Int64.compare n 0xffff_ffffL <= 0 && Int64.compare d 0xffff_ffffL <= 0 ->
              (* in 32 bits, as the remainder of such a value was before: a smaller multiply *)
              let mask = 0xffff_ffffL in
              Printf.sprintf "stn_divides32((uint32_t)(%s), UINT32_C(%Lu), UINT32_C(%Lu), %d, UINT32_C(%Lu))" xv d (Int64.logand !p mask) !k
                (Int64.div mask d)
          | _ ->
              let a, q =
                if bound <> None then (0L, Int64.unsigned_div (-1L) d)
                else
                  let a = Int64.logand (Int64.div Int64.max_int !d0) (Int64.neg (Int64.shift_left 1L !k)) in
                  (a, Int64.shift_right_logical (Int64.mul 2L a) !k)
              in
              Printf.sprintf "stn_divides((uint64_t)(%s), UINT64_C(%Lu), UINT64_C(%Lu), %d, UINT64_C(%Lu))" xv !p a !k q
        in
        Some { c = (if op = Eq then c else "(!" ^ c ^ ")"); owned = false }
      end

and binop fc (e : texpr) op (a : texpr) (b : texpr) : r =
  match divisibility fc op a b with
  | Some r -> r
  | None ->
  let st = fc.st in
  let at = ts fc a.ty in
  let xa = expr fc a in
  if op = Add && repr at = TStr && xa.owned then begin
    (* a + b where a is a value of this expression's own, a result or a variable at its last use:
       b is appended to it in place when nothing else holds its buffer (section 9.3). It stays
       registered for release until then, for the paths on which b fails, and is emptied after. *)
    let av = borrow fc xa a.ty in
    let bv = sref fc (borrow fc (expr fc b) b.ty) in
    let res = tmp fc TStr (Printf.sprintf "stn_str_append(%s, %s)" av bv) in
    line fc "%s = (StnStr){ .w0 = 0, .w1 = 0 };" av;
    { c = res; owned = true }
  end else
  let ab = borrow fc xa a.ty in
  let ab = if repr at = TStr then hold_str fc ab b else ab in
  (* Operands are evaluated left to right (section 4.4), but C leaves the order of a
     call's arguments open, and either side may trap. So the left operand stays an
     expression only when it is a variable or a literal and the right one emits no
     statements; otherwise it is saved in a temporary ahead of the right one's code. *)
  let mark = Buffer.length fc.b in
  let bb = borrow fc (expr fc b) b.ty in
  let ab =
    if repr at = TStr then ab
    else if rc fc a.ty || (Buffer.length fc.b = mark && simple_operand ab) then ab
    else begin
      let right = Buffer.sub fc.b mark (Buffer.length fc.b - mark) in
      Buffer.truncate fc.b mark;
      let n = tmp fc a.ty ab in
      Buffer.add_string fc.b right;
      n
    end
  in
  let la = loc_args e.l in
  let plain o = { c = Printf.sprintf "((%s) %s (%s))" ab o bb; owned = false } in
  match (op, repr at) with
  | (Eq | Ne | Lt | Le | Gt | Ge), TStr ->
      let c = match op with
        | Eq -> Printf.sprintf "stn_str_eq(%s, %s)" ab bb
        | Ne -> Printf.sprintf "(!stn_str_eq(%s, %s))" ab bb
        | Lt -> Printf.sprintf "(stn_str_cmp(%s, %s) < 0)" (sref fc ab) (sref fc bb)
        | Le -> Printf.sprintf "(stn_str_cmp(%s, %s) <= 0)" (sref fc ab) (sref fc bb)
        | Gt -> Printf.sprintf "(stn_str_cmp(%s, %s) > 0)" (sref fc ab) (sref fc bb)
        | _ -> Printf.sprintf "(stn_str_cmp(%s, %s) >= 0)" (sref fc ab) (sref fc bb) in
      { c; owned = false }
  | (Eq | Ne), (TUnit | TNever) -> { c = (if op = Eq then "1" else "0"); owned = false }
  | Eq, _ -> plain "=="
  | Ne, _ -> plain "!="
  | Lt, _ -> plain "<"
  | Le, _ -> plain "<="
  | Gt, _ -> plain ">"
  | Ge, _ -> plain ">="
  | Add, TStr -> { c = tmp fc TStr (Printf.sprintf "stn_str_concat(%s, %s)" (sref fc ab) (sref fc bb)); owned = true }
  | Add, TInt (IInt | I64) when natural_bound fc e <> None -> plain "+"
  | Mul, TInt (IInt | I64) when natural_bound fc e <> None -> plain "*"
  | Mod, TInt (IInt | I64) when natural_bound fc e <> None ->
      let uint = match natural_value fc a, natural_value fc b with
        | Some a, Some b when max a b <= 0xffff_ffffL -> "uint32_t"
        | _ -> "uint64_t"
      in
      { c = Printf.sprintf "((int64_t)((%s)(%s) %% (%s)(%s)))" uint ab uint bb; owned = false }
  | (Div | Mod), TInt k
    when (match b.e with
          | XLit (LInt lit) -> (let d = Values.parse_int_lit lit in d <> 0L && d <> -1L)
          | _ -> false) ->
      (* a divisor that is a literal other than 0 and -1 can neither be zero nor overflow the
         quotient, so the division is plain C, which the C compiler turns into shifts and multiplies *)
      (* both operands are converted to the type first: a literal such as INT64_C(-9223372036854775808)
         can be unsigned in C, which would make the division unsigned *)
      let d = match b.e with XLit (LInt lit) -> Values.parse_int_lit lit | _ -> 0L in
      (match k, signed_magic d with
       (* a dividend known to be nonnegative, by a positive divisor: unsigned, with neither the
          rounding fix-up of a signed division nor its test of the sign *)
       | (IInt | I64), _ when d > 0L && natural_value fc a <> None ->
           { c = Printf.sprintf "((int64_t)((uint64_t)(%s) %s UINT64_C(%Lu)))" ab (if op = Div then "/" else "%") d; owned = false }
       | (IInt | I64), Some (m, sh, add) ->
           let um, us = unsigned_magic d in
           { c = Printf.sprintf "stn_%s_magic(%s, INT64_C(%Ld), (int64_t)UINT64_C(%Lu), %d, %d, UINT64_C(%Lu), %d)" (if op = Div then "div" else "rem")
                   ab d m sh (if add then 1 else 0) um us; owned = false }
       | _ ->
      let ct = cty fc.st (TInt k) in
      { c = Printf.sprintf "((%s)((%s)(%s) %s (%s)(%s)))" ct ct ab (if op = Div then "/" else "%") ct bb; owned = false })
  | (Add | Sub | Mul | Div | Mod), (TInt k) ->
      let f = match op with Add -> "add" | Sub -> "sub" | Mul -> "mul" | Div -> "div" | _ -> "rem" in
      (* a result the range analysis showed to fit, or a divisor it showed not to be zero, is
         plain C (section 17.2); a debug build tests it all the same, as a fault of the compiler *)
      let rk = match op with Div | Mod -> Ranges.Division | _ -> Ranges.Overflow in
      let sure = Ranges.proven rk e in
      if not sure then Ranges.keep rk e;
      { c = Printf.sprintf "stn_%s_%s%s(%s, %s, %s)" f (if sure then "sure_" else "") (kname k) ab bb la; owned = false }
  | (Add | Sub), (TDur | TBytes) ->
      { c = Printf.sprintf "stn_%s_i64(%s, %s, %s)" (if op = Add then "add" else "sub") ab bb la; owned = false }
  | (AddW | SubW | MulW), TInt k ->
      let o = match op with AddW -> "+" | SubW -> "-" | _ -> "*" in
      let u = unsigned_of k in
      { c = Printf.sprintf "((%s)(%s)((%s)(%s) %s (%s)(%s)))" (ct fc at) u u ab o u bb; owned = false }
  | Mod, (TFloat | TF32) -> { c = Printf.sprintf "fmod(%s, %s)" ab bb; owned = false }
  | Add, _ -> plain "+"
  | Sub, _ -> plain "-"
  | Mul, _ -> plain "*"
  | Div, _ -> plain "/"
  | _ -> unsupported e.l "operator on %s" (show_ty at)

and conv fc (e : texpr) (a : texpr) target : r =
  let from = ts fc a.ty in
  let av = tmp fc from (expr fc a).c in
  let la = loc_args e.l in
  let tname = show_ty target in
  let fits lo hi = Printf.sprintf "if (%s) stn_conv_trap(%s, %s);" in
  ignore fits;
  match (repr from, repr target) with
  | TInt fk, TInt tk ->
      let c = ct fc target in
      (* range check by comparing as mathematical integers *)
      let fs = ikind_signed fk and ts_ = ikind_signed tk in
      let check =
        if fk = tk then None
        else if fs && ts_ then (if ikind_bits tk >= ikind_bits fk then None else Some (Printf.sprintf "(%s)(%s) != %s" (ct fc from) (Printf.sprintf "(%s)%s" c av) av))
        else if (not fs) && not ts_ then (if ikind_bits tk >= ikind_bits fk then None else Some (Printf.sprintf "%s > (%s)%s" av (ct fc from) (Printf.sprintf "UINT%d_MAX" (ikind_bits tk))))
        else if fs && not ts_ then
          Some (if ikind_bits tk >= ikind_bits fk then Printf.sprintf "%s < 0" av
                else Printf.sprintf "%s < 0 || (uint64_t)%s > (uint64_t)UINT%d_MAX" av av (ikind_bits tk))
        else (* unsigned to signed *)
          Some (Printf.sprintf "(uint64_t)%s > (uint64_t)INT%d_MAX" av (ikind_bits tk))
      in
      (match check with
       | Some ck when Ranges.proven Ranges.Conversion e -> line fc "STN_SURE_NOT(%s, %s);" ck la
       | Some ck -> Ranges.keep Ranges.Conversion e; line fc "if (%s) stn_conv_trap(%s, %s);" ck (c_string tname) la
       | None -> ());
      { c = Printf.sprintf "((%s)%s)" c av; owned = false }
  | (TBool | TChar), TInt tk ->
      if ikind_bits tk < 32 && repr from = TChar then
        line fc "if ((uint64_t)%s > (uint64_t)%s) stn_conv_trap(%s, %s);" av
          (if ikind_signed tk then Printf.sprintf "INT%d_MAX" (ikind_bits tk) else Printf.sprintf "UINT%d_MAX" (ikind_bits tk)) (c_string tname) la;
      { c = Printf.sprintf "((%s)%s)" (ct fc target) av; owned = false }
  | TInt _, (TFloat | TF32) | (TFloat | TF32 | TBool | TChar), (TFloat | TF32) -> { c = Printf.sprintf "((%s)%s)" (ct fc target) av; owned = false }
  | (TFloat | TF32), TInt tk ->
      let lo = if ikind_signed tk then Printf.sprintf "(double)INT%d_MIN" (ikind_bits tk) else "0.0" in
      let hi = if tk = U64 then "18446744073709551616.0" else if ikind_signed tk then Printf.sprintf "((double)INT%d_MAX + 1.0)" (ikind_bits tk) else Printf.sprintf "((double)UINT%d_MAX + 1.0)" (ikind_bits tk) in
      line fc "if (!(trunc(%s) >= %s && trunc(%s) < %s)) stn_conv_trap(%s, %s);" av lo av hi (c_string tname) la;
      { c = Printf.sprintf "((%s)%s)" (ct fc target) av; owned = false }
  | TInt _, TChar ->
      line fc "stn_check_char((int64_t)%s, %s);" av la;
      { c = Printf.sprintf "((uint32_t)%s)" av; owned = false }
  | _ -> { c = Printf.sprintf "((%s)%s)" (ct fc target) av; owned = false }

and try_ fc t (a : texpr) : r =
  let st = fc.st in
  let res = fresh st "_r" and ev = fresh st "_te" and lbl = fresh st "try_fail" and done_ = fresh st "try_done" in
  let ok_t, err_t = match repr t with TNamed ("Result", [ o; e ]) -> (o, e) | _ -> assert false in
  line fc "%s %s; StnError %s;" (ct fc t) res ev;
  line fc "{";
  fc.ind <- fc.ind + 1;
  push fc (FTry (lbl, ev));
  push fc FStmt;
  let x = expr fc a in
  let v = tmp fc ok_t (own fc x ok_t) in
  pop fc;
  fc.frames <- List.tl fc.frames;
  let okv = construct fc t 0 [ v ] in
  line fc "%s = %s;" res okv.c;
  line fc "goto %s;" done_;
  fc.ind <- fc.ind - 1;
  line fc "}";
  line fc "%s:;" lbl;
  line fc "{";
  fc.ind <- fc.ind + 1;
  let payload =
    match repr err_t with
    | TErr _ -> ev
    | _ ->
        ignore (err_id st err_t);
        let p = tmp fc err_t (dup_expr st err_t (err_val st err_t ev)) in
        line fc "stn_error_drop(%s);" ev;
        p
  in
  let errv = construct fc t 1 [ payload ] in
  line fc "%s = %s;" res errv.c;
  fc.ind <- fc.ind - 1;
  line fc "}";
  line fc "%s:;" done_;
  { c = res; owned = true }

(* ---------- match (section 5.5) ---------- *)

and pat_test fc (t : ty) (p : tpat) (v : string) : string list * (string * var * ty) list =
  let st = fc.st in
  let t = ts fc t in
  match p with
  | TPWild -> ([], [])
  | TPVar var -> ([], [ (v, var, t) ])
  | TPLit (l, lt) -> (
      let x = (lit fc (ts fc lt) l).c in
      match repr t with
      | TStr -> ([ Printf.sprintf "stn_str_eq(%s, %s)" v x ], [])
      | TUnit -> ([], [])
      | _ -> ([ Printf.sprintf "(%s) == (%s)" v x ], []))
  | TPVariant (_, _, i, ps) ->
      let vinfo, fs = List.nth (variants st t) i in
      let tests = [ variant_test st t i v ] in
      let sub = List.mapi (fun j (p, (_, ft)) -> pat_test fc ft p (variant_field st t vinfo j v)) (List.combine ps fs) in
      (tests @ List.concat_map fst sub, List.concat_map snd sub)
  | TPStruct (_, _, ps) ->
      let fs = struct_fields st t in
      let sub = List.map2 (fun p (n, ft) -> pat_test fc ft p (Printf.sprintf "(%s).%s" v (fname n))) ps fs in
      (List.concat_map fst sub, List.concat_map snd sub)
  | TPTuple ps -> (
      match repr t with
      | TTuple ts_ ->
          let sub = List.mapi (fun i (p, ft) -> pat_test fc ft p (Printf.sprintf "(%s).f%d" v i)) (List.combine ps ts_) in
          (List.concat_map fst sub, List.concat_map snd sub)
      | _ -> ([], []))
  | TPArray (ps, rest) ->
      (* the length is tested first, and && goes no further when it fails; elements are read where they are *)
      let et = match repr t with TArray et -> et | _ -> TUnit in
      let n = List.length ps in
      let sub = List.mapi (fun i p -> pat_test fc et p (Printf.sprintf "((%s*)(%s)->data)[%d]" (cty st et) v i)) ps in
      (Printf.sprintf "stn_len(%s) %s %d" v (if rest then ">=" else "==") n :: List.concat_map fst sub, List.concat_map snd sub)
  | TPErrType (et, p) ->
      let et = ts fc et in
      let id = err_id st et in
      let tests, binds = pat_test fc et p (err_val st et v) in
      (Printf.sprintf "(%s).type_id == %d" v id :: tests, binds)

and bind_pattern fc binds =
  List.iter
    (fun (path, (var : var), t) ->
      let n = var_name var in
      line fc "%s %s = %s;" (cty fc.st t) n path;
      Hashtbl.replace fc.vars var.vid (VDirect n))
    binds

(* Destination passing (section 9.5). A call of a function to itself whose result goes straight
   into a field of a constructor that the function then returns is in constructor-tail position.
   The function is generated as a loop: the constructor is built with that field empty and stored
   where the previous turn left a destination, the destination becomes the empty field, and the
   parameters take the call's arguments. Stack use is then constant. [dps_field] says which field
   of a constructor holds such a call, when the call can be turned into a turn of the loop: a
   take parameter takes any argument, and any other parameter must be passed on as it is, unless
   it holds nothing counted. *)
and dps_self fc cname (params : (var * mode * ty) list) (x : texpr) : bool =
  let st = fc.st in
  match x.e with
  | XCall (CFn (u, tys), args, []) when inst_name u (List.map (ts fc) tys) = cname && List.length args = List.length params ->
      List.for_all2 (fun ((v : var), m, t) (a : targ) ->
          match m with
          | MTake -> a.amode = MTake
          | MMut -> false
          | MBorrow -> not (needs_rc st t) || (match a.a.e with XVar w -> w.vid = v.vid | _ -> false))
        params args
  | _ -> false

(* the parameters' next values, from the arguments of a call that becomes a turn of the loop *)
and dps_next fc (params : (var * mode * ty) list) (call : texpr) : (string * string) list =
  let st = fc.st in
  match call.e with
  | XCall (_, args, _) ->
      List.concat
        (List.map2 (fun ((v : var), m, pt) (a : targ) ->
             match m with
             | MTake when Hashtbl.mem u_dps_needs v.vid ->
                 [ (var_name v, u_argument ?soft:(Hashtbl.find_opt u_dps_soft v.vid) fc a.a "a unique parameter of this function") ]
             | MTake -> [ (var_name v, tmp fc pt (own fc (expr fc a.a) a.a.ty)) ]
             | MBorrow when not (needs_rc st pt) -> [ (var_name v, tmp fc pt (expr fc a.a).c) ]
             | _ -> [])
           params args)
  | _ -> []

and dps_field fc cname (params : (var * mode * ty) list) (e : texpr) : int option =
  let st = fc.st in
  match e.e with
  | XVariant (_, _, _, es) when is_data st (ts fc e.ty) && layout st (ts fc e.ty) = LBoxed ->
      let self = dps_self fc cname params in
      let hits = List.filteri (fun _ x -> self x) es in
      (match hits with
       | [ call ] ->
           let k = ref (-1) in
           List.iteri (fun j x -> if x == call then k := j) es;
           (* Nothing may run between the call and the constructor, and what follows the call is
              read before it here, where the program reads it after: so it is a literal, or a
              variable the call cannot change. A variable in a shared cell can be changed by a
              closure that the call runs. *)
           let rest_plain = List.for_all (fun (x : texpr) -> match x.e with
               | XLit _ -> true
               | XVar v -> not v.vcell && not v.vcaptured
               | _ -> false)
               (List.filteri (fun j _ -> j > !k) es) in
           if rest_plain then Some !k else None
       | _ -> None)
  | _ -> None

(* whether a body returns a constructor with such a call from a tail position *)
and dps_body fc cname params (e : texpr) : bool =
  let rec tail (e : texpr) =
    match e.e with
    | XBlock (_, v) -> tail v
    | XIf (_, a, b) -> tail a || tail b
    | XMatch (_, arms) -> List.exists (fun (a : tarm) -> tail a.body) arms
    | _ -> dps_field fc cname params e <> None in
  (* what a return statement returns is in tail position too, wherever the statement is *)
  let returned = ref false in
  walk_texpr (fun _ -> ())
    (fun (s : tstmt) -> match s.st with SReturn r -> if tail r then returned := true | _ -> ())
    e;
  tail e || !returned

(* generates e, in tail position of a function that is a loop: every path stores the value at the
   destination and returns, or stores a constructor with an empty field and goes round again *)
and dps_tail fc cname params dst (e : texpr) : unit =
  let st = fc.st in
  let again = dps_tail fc cname params dst in
  note fc (e.l, describe e);
  match e.e with
  | XBlock (ss, v) ->
      line fc "{";
      fc.ind <- fc.ind + 1;
      push fc FScope;
      List.iter (stmt fc) ss;
      u_scan fc ~deep:false (Some v);
      again v;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}"
  | XIf (c, a, b) ->
      let cv = cond fc c in
      line fc "if (%s) {" cv;
      fc.ind <- fc.ind + 1;
      let before = !(st.reuse) in
      again a;
      let after_a = !(st.reuse) in
      st.reuse := before;
      fc.ind <- fc.ind - 1;
      line fc "} else {";
      fc.ind <- fc.ind + 1;
      again b;
      st.reuse := unspent before [ after_a; !(st.reuse) ];
      fc.ind <- fc.ind - 1;
      line fc "}"
  | XMatch (s, arms) -> ignore (match_ ~tail:again fc e.ty s arms)
  | XVariant (_, _, i, es) when dps_field fc cname params e <> None ->
      let k = Option.get (dps_field fc cname params e) in
      let t = ts fc e.ty in
      push fc FStmt;
      let next = ref [] in
      let vals =
        List.mapi (fun j (x : texpr) ->
            if j <> k then begin
              let c = tmp fc x.ty (own fc (expr fc x) x.ty) in
              u_result fc x;
              c
            end else begin
              (* the call's arguments, in its place among the fields; the field itself stays empty *)
              next := dps_next fc params x;
              Printf.sprintf "(%s)(uintptr_t)1" (cty st t)
            end) es in
      let cell = construct fc t i vals in
      let vinfo, _ = List.nth (variants st t) i in
      line fc "*%s = %s;" dst cell.c;
      line fc "%s = &%s;" dst (variant_field st t vinfo k cell.c);
      drop_until fc (fun _ -> false);
      List.iter (fun (p, v) -> line fc "%s = %s;" p v) !next;
      (* to the top of the function, whatever loops of the program this is inside *)
      line fc "goto stn_dps_turn;";
      pop fc
  | XCall _ when dps_self fc cname params e ->
      (* a call of the function to itself in tail position is another turn, to the same destination *)
      push fc FStmt;
      let next = dps_next fc params e in
      drop_until fc (fun _ -> false);
      List.iter (fun (p, v) -> line fc "%s = %s;" p v) next;
      (* to the top of the function, whatever loops of the program this is inside *)
      line fc "goto stn_dps_turn;";
      pop fc
  | _ ->
      push fc FStmt;
      let x = expr fc e in
      u_result fc e;
      if repr (ts fc e.ty) <> TNever then begin
        let rv = tmp fc fc.ret (own fc x e.ty) in
        line fc "*%s = %s;" dst rv
      end;
      drop_until fc (fun _ -> false);
      line fc "return _res;";
      pop fc

and match_ ?tail fc t (s : texpr) arms : r =
  let simple p = match p with TPVar _ | TPWild -> true | _ -> false in
  let arm_of i = List.find_opt (fun (a : tarm) -> match a.pat with TPVariant (_, _, j, [ p ]) -> j = i && simple p | _ -> false) arms in
  match s.e, arm_of 0, arm_of 1 with
  | XTry a, Some ok_arm, Some err_arm
    when List.length arms = 2 && List.for_all (fun (a : tarm) -> a.guard = None) arms ->
      match_try ?tail fc t s.ty a ok_arm err_arm
  | _ -> match_general ?tail fc t s arms

(* `match try e:` with an arm for Ok and one for Err, each binding a name or nothing: the arms are
   reached from the call's own success and failure, with no Result made between them, which for a
   Result that is boxed would be an allocation for every call. The value or the error is held by
   its arm and released at the end of it, as the field of the Result would have been. *)
and match_try ?tail fc t rty (a : texpr) (ok_arm : tarm) (err_arm : tarm) : r =
  let st = fc.st in
  let t = if tail <> None then TUnit else t in
  (* the Result as this instance has it, its type parameters substituted *)
  let ok_t, err_t = match repr (ts fc rty) with TNamed ("Result", [ o; e ]) -> (o, e) | _ -> assert false in
  let has_value = match repr t with TUnit | TNever -> false | _ -> true in
  let res = fresh st "_r" and ev = fresh st "_te" and lbl = fresh st "try_fail" and endl = fresh st "match_end" in
  if has_value then line fc "%s %s;" (ct fc t) res;
  line fc "StnError %s;" ev;
  let arm_body (arm : tarm) name ty =
    push fc FScope;
    if rc fc ty then own_in fc name ty;
    (match arm.pat with
     | TPVariant (_, _, _, [ TPVar var ]) -> bind_pattern fc [ (name, var, ts fc ty) ]
     | _ -> ());
    note fc (arm.body.l, "this arm");
    u_scan fc ~deep:false (Some arm.body);
    (match tail with
     | Some emit -> emit arm.body
     | None -> if has_value then assign_into fc res arm.body t else discard fc arm.body);
    pop fc;
    line fc "goto %s;" endl in
  line fc "{";
  fc.ind <- fc.ind + 1;
  push fc (FTry (lbl, ev));
  push fc FStmt;
  let x = expr fc a in
  let v = tmp fc ok_t (own fc x ok_t) in
  pop fc;
  fc.frames <- List.tl fc.frames;
  arm_body ok_arm v ok_t;
  fc.ind <- fc.ind - 1;
  line fc "}";
  line fc "%s:;" lbl;
  line fc "{";
  fc.ind <- fc.ind + 1;
  let payload =
    match repr err_t with
    | TErr _ -> ev
    | _ ->
        ignore (err_id st err_t);
        let p = tmp fc err_t (dup_expr st err_t (err_val st err_t ev)) in
        line fc "stn_error_drop(%s);" ev;
        p
  in
  arm_body err_arm payload err_t;
  fc.ind <- fc.ind - 1;
  line fc "}";
  line fc "%s:;" endl;
  { c = (if has_value then res else "0"); owned = has_value }

and match_general ?tail fc t (s : texpr) arms : r =
  let st = fc.st in
  let t = if tail <> None then TUnit else t in
  (* The arms bind borrowed views into the scrutinee, so it must outlive the match even
     when an arm overwrites the place it was read from: hold a reference of our own. *)
  let sx = expr fc s in
  (* whether the match was handed its reference, by a variable at its last use or a result, or
     took one of its own from something borrowed, which still holds the value *)
  let handed = sx.owned in
  (* No reference is needed for a variable this function only borrows and cannot assign: a
     read-only parameter, or what a match on one bound. Whoever lent it holds it for the whole
     call, and nothing here can move it or overwrite it. *)
  let lent = (not sx.owned) && (match s.e with
      | XVar v when not v.vmut && not v.vcell ->
          (match Hashtbl.find_opt fc.vars v.vid with
           | Some (VDirect n) -> not (List.exists (fun (f : frame) -> List.exists (fun (o, _) -> o = n) f.owned) fc.frames)
           | _ -> false)
      | _ -> false) in
  let sv = if lent then tmp fc s.ty sx.c else tmp fc s.ty (own fc sx s.ty) in
  if rc fc s.ty && not lent then own_in fc sv s.ty;
  let has_value = match repr t with TUnit | TNever -> false | _ -> true in
  let res = fresh st "_r" and endl = fresh st "match_end" in
  (* the cells for reuse there were before the match, and what each arm left of them *)
  let outer = !(st.reuse) and arm_afters = ref [] in
  if has_value then line fc "%s %s;" (ct fc t) res;
  List.iter
    (fun arm ->
      let tests, binds = pat_test fc s.ty arm.pat sv in
      let test = if tests = [] then "1" else String.concat " && " tests in
      line fc "if (%s) {" test;
      fc.ind <- fc.ind + 1;
      (* what an arm does before its body, taking the value apart, is put down to the arm *)
      note fc (arm.body.l, "this arm");
      bind_pattern fc binds;
      (* An arm that takes a boxed value apart into variables consumes it (section 9.3). If
         nothing else holds the value, its fields move into the variables and its cell is kept
         for a constructor of the same type in the arm; otherwise the variables are duplicated
         and the value released. Either way the variables are owned, and the match's own
         reference is spent. *)
      let fields =
        match arm.pat with
        (* only a value the match was handed: one it borrowed is still held by what lent it, so
           its cell could never be used again, and its fields are read where they are *)
        | TPVariant (_, _, i, ps)
          when handed && ps <> [] && is_data st (ts fc s.ty) && layout st (ts fc s.ty) = LBoxed
               && List.for_all (function TPVar _ | TPWild -> true | _ -> false) ps ->
            let vinfo, fs = List.nth (variants st (ts fc s.ty)) i in
            Some (List.mapi (fun j (p, (_, ft)) -> (p, ft, variant_field st (ts fc s.ty) vinfo j sv)) (List.combine ps fs))
        | _ -> None in
      let body () =
        push fc FScope;
        let saved = !(st.reuse) in
        (match fields with
         | Some fs ->
             let sty = ts fc s.ty in
             let tok = fresh st "_tok" in
             (* a value known to have no other holder is taken apart with no test (rule 4 of
                section 9.3), and what is moved out of it has no other holder either *)
             let known = match s.e with XVar v -> Hashtbl.mem u_vars v.vid | _ -> u_is_fresh fc s in
             if known then begin
               st.trusted := tok :: !(st.trusted);
               line fc "STN_ASSUME_UNIQUE(%s);" sv;
               line fc "%s %s = %s;" (cty st sty) tok sv;
               List.iter (fun (p, ft, path) -> match p with
                   | TPWild when needs_rc st ft -> line fc "%s" (drop_stmt st ft path)
                   | _ -> ()) fs
             end else begin
             line fc "%s %s = NULL;" (cty st sty) tok;
             line fc "if (stn_unique(%s)) {" sv;
             line fc "  %s = %s;" tok sv;
             List.iter (fun (p, ft, path) -> match p with
                 | TPWild when needs_rc st ft -> line fc "  %s" (drop_stmt st ft path)
                 | _ -> ()) fs;
             line fc "} else {";
             List.iter (fun (p, ft, _) -> match p with
                 | TPVar v when needs_rc st ft -> line fc "  %s" (dup_stmt st ft (var_name v))
                 | _ -> ()) fs;
             line fc "  %s" (drop_stmt st sty sv);
             line fc "}"
             end;
             (* Rule 1 of section 9.6: a take parameter is taken to be held by nothing else, and so
                is what is moved out of it. The path for a shared value is let pass only there. A
                value the function got some other way, the result of a call for one, may be shared
                by the function's own doing, and then its copies are the function's. *)
             line fc "%s = (%s)(void*)1;" sv (cty st sty);
             own_in fc tok (TNamed ("__token", []));
             List.iter (fun (p, ft, _) -> match p with
                 | TPVar v when needs_rc st ft -> own_in fc (var_name v) ft
                 | _ -> ()) fs;
             (* a guard reads the parts before they are moved out, and may have kept one *)
             let guarded = List.exists (fun (a : tarm) -> a.guard <> None) arms in
             List.iter (fun (p, _, _) -> match p with
                 | TPVar v -> u_declare fc v; if known && not guarded then u_add fc v
                 | _ -> ()) fs;
             st.reuse := (tok, mangle sty, fc.b) :: saved
         | None -> ());
        (* the arm is read again now that what it binds is known *)
        u_scan fc ~deep:false (Some arm.body);
        (match tail with
         | Some emit -> emit arm.body   (* which leaves the function, or goes round its loop *)
         | None -> if has_value then assign_into fc res arm.body t else discard fc arm.body);
        pop fc;
        if falls fc arm.body then arm_afters := !(st.reuse) :: !arm_afters;
        st.reuse := saved;
        line fc "goto %s;" endl
      in
      (match arm.guard with
       | Some g ->
           let gv = cond fc g in
           line fc "if (%s) {" gv;
           fc.ind <- fc.ind + 1;
           body ();
           fc.ind <- fc.ind - 1;
           line fc "}"
       | None -> body ());
      fc.ind <- fc.ind - 1;
      line fc "}")
    arms;
  st.reuse := unspent outer !arm_afters;
  line fc "stn_trap(\"unreachable\", %s, \"no match arm applied\");" (loc_args s.l);
  line fc "%s:;" endl;
  { c = (if has_value then res else "0"); owned = has_value }

(* ---------- closures (section 13) ---------- *)

and closure ?on_stack ?register fc (lam : lambda) : string =
  (* a closure's code runs wherever the closure is called, so it never builds in a builder's region *)
  let saved = !region_entry in
  region_entry := false;
  Fun.protect ~finally:(fun () -> region_entry := saved) (fun () -> closure_code ?on_stack ?register fc lam)

and closure_code ?(on_stack = false) ?(register = true) fc (lam : lambda) : string =
  let st = fc.st in
  let name = fresh st ("clo_" ^ c_ident lam.lname ^ "_") in
  last_closure := name ^ "_code";
  let ft = { lam.lfn with fps = List.map (fun (m, t) -> (m, ts fc t)) lam.lfn.fps; fret = ts fc lam.lfn.fret } in
  let caps = lam.lcaps in
  let cap_field (v : var) = Printf.sprintf "c%d_%s" v.vid (c_ident v.vname) in
  let cap_ctype (v : var) =
    if is_cell fc v then cell_type st (ts fc v.vty) ^ "*" else ct fc v.vty
  in
  (* the closure block type *)
  pr st.typedefs "typedef struct { StnClosure base; %s } %s_t;\n"
    (String.concat " " (List.map (fun v -> cap_ctype v ^ " " ^ cap_field v ^ ";") caps)) name;
  pr st.protos "static void %s_release(void* p);\n" name;
  Buffer.add_string st.helpers (release_fn (name ^ "_release") (Printf.sprintf "%s_t* self = (%s_t*)p; (void)self;" name name)
    (String.concat " "
       (List.map
          (fun v ->
            if is_cell fc v then Printf.sprintf "stn_drop(self->%s, release_%s);" (cap_field v) (cell_type st (ts fc v.vty))
            else if rc fc v.vty then drop_stmt st (ts fc v.vty) ("self->" ^ cap_field v)
            else "")
          caps)));
  (* the code *)
  let b = Buffer.create 1024 in
  let params = List.map (fun (v : var) -> (v, (match v.vkind with VParam m -> m | VLocal -> MBorrow))) lam.lparams in
  let header =
    Printf.sprintf "static uint8_t %s_code(StnClosure* self_, %s* _out, StnError* _err%s)" name (cty st ft.fret)
      (String.concat "" (List.map (fun (v, m) -> ", " ^ param_decl st m (ts fc v.vty) (var_name v)) params))
  in
  pr st.protos "%s;\n" header;
  let fc' = { st; b; ind = 1; sub = fc.sub; frames = []; can_fail = true; ret = ft.fret; vars = Hashtbl.create 16; self_struct = Some name; cached = Hashtbl.create 4; natural_max = Hashtbl.create 4; unique_arrays = []; loop_indices = []; checked_ranges = []; unchecked_pops = []; lend = None } in
  List.iter
    (fun (v : var) ->
      if is_cell fc v then Hashtbl.replace fc'.vars v.vid (VCapCell (Printf.sprintf "((%s_t*)self_)->%s" name (cap_field v), ts fc v.vty))
      else Hashtbl.replace fc'.vars v.vid (VCap (Printf.sprintf "((%s_t*)self_)->%s" name (cap_field v))))
    caps;
  pr b "%s {\n" header;
  push fc' FFun;
  List.iter
    (fun (v, m) ->
      match m with
      | MMut -> Hashtbl.replace fc'.vars v.vid (VPtr (var_name v))
      | MTake -> Hashtbl.replace fc'.vars v.vid (VDirect (var_name v)); if rc fc' v.vty then own_in fc' (var_name v) v.vty
      | MBorrow -> Hashtbl.replace fc'.vars v.vid (VDirect (var_name v)))
    params;
  (* a closure's result is its own, whatever the function around it is declared to return *)
  let outer_returns = !u_returns in
  u_returns := false;
  incr u_depth;
  u_scan fc' ~deep:false (Some lam.lbody);
  let x = expr fc' lam.lbody in
  decr u_depth;
  u_returns := outer_returns;
  let rv = own fc' x lam.lbody.ty in
  let rv = if repr (ts fc' lam.lbody.ty) = TNever then "0" else rv in
  let rt = tmp fc' ft.fret rv in
  pop fc';
  line fc' "*_out = %s;" rt;
  line fc' "return 0;";
  pr b "}\n";
  Buffer.add_buffer st.funcs b;
  (* Build the block: on the heap, or in this frame when the closure cannot outlive the statement.
     One in the frame is not counted, and what it captured is released where the statement ends.
     A debug build counts it all the same and checks there that nothing kept it. *)
  let o = fresh st "_clo" in
  if on_stack then begin
    pr st.protos "static inline void %s_unbind(%s_t* self);\n" name name;
    pr st.helpers "static inline void %s_unbind(%s_t* self) { (void)self; %s%s }\n" name name
      (if st.debug then "if (self->base.h.rc != 1) stn_trap(\"compiler bug\", \"\", 0, 0, \"a closure built on the stack was kept\"); " else "")
      (String.concat " "
         (List.map
            (fun v ->
              if is_cell fc v then Printf.sprintf "stn_drop(self->%s, release_%s);" (cap_field v) (cell_type st (ts fc v.vty))
              else if rc fc v.vty then drop_stmt st (ts fc v.vty) ("self->" ^ cap_field v)
              else "")
            caps));
    line fc "%s_t %s_s; %s_t* %s = &%s_s;" name o name o o;
    line fc "%s->base.h = (stn_header){ .rc = 1, .flags = %s };" o (if st.debug then "0" else "STN_NOCOUNT");
    last_stack_closure := (o, TNamed ("__stack_closure", [ TNamed (name, []) ]));
    if register then own_in fc o (snd !last_stack_closure)
  end
  else line fc "%s_t* %s = (%s_t*)stn_alloc(sizeof(%s_t));" name o name name;
  line fc "%s->base.code = (void*)%s_code; %s->base.release = %s_release;" o name o name;
  List.iter
    (fun (v : var) ->
      if is_cell fc v then begin
        let p = cell_ptr fc v in
        line fc "stn_dup(%s); %s->%s = %s;" p o (cap_field v) p
      end else line fc "%s->%s = %s;" o (cap_field v) (dup_expr st (ts fc v.vty) (var_read fc v)))
    caps;
  (* closures inside this one were compiled since: the code named last is this one's again *)
  last_closure := name ^ "_code";
  Printf.sprintf "((StnClosure*)%s)" o

(* ---------- places ---------- *)

(* an lvalue for a place, making every array on the way unshared (section 4.5) *)
and place_lvalue ?(write = true) fc (p : place) : string =
  (* every block on the way into a variable whose value has no other holder is written as it is *)
  let sure = p.via = None && Hashtbl.mem u_vars p.root.vid in
  let root () =
    match p.via with
    | Some call -> (expr fc call).c
    | None ->
    match Hashtbl.find_opt fc.vars p.root.vid with
    | Some (VDirect n) -> n
    | Some (VPtr n) -> "(*" ^ n ^ ")"
    | Some (VCell (n, _)) | Some (VCapCell (n, _)) -> n ^ "->value"
    | Some (VCap n) -> n
    | None -> failwith "cgen: unbound place root"
  in
  let rec go lv (t : ty) = function
    | [] -> lv
    | PField (_, f) :: rest ->
        let ft = List.assoc f (struct_fields fc.st t) in
        go (Printf.sprintf "%s.%s" lv (fname f)) ft rest
    | PTupleIx i :: rest ->
        let ft = match repr t with TTuple ts_ -> List.nth ts_ i | _ -> assert false in
        go (Printf.sprintf "%s.f%d" lv i) ft rest
    | PIndex ix :: rest when is_pool t ->
        let et = match repr t with TNamed ("Pool", [ et ]) -> et | _ -> assert false in
        let rv = tmp fc ix.ty (expr fc ix).c in
        if write then (if sure then line fc "STN_ASSUME_UNIQUE(%s);" lv else line fc "stn_pool_make_unique(&%s);" lv);
        let sv = tmp fc (TInt U32) (pool_slot fc ~place:true ix (cty fc.st et) lv rv ix.l) in
        go (Printf.sprintf "STN_POOL_ITEM(%s, %s, %s)" lv (cty fc.st et) sv) et rest
    | PIndex ix :: rest when is_fixed t ->
        (* an element of a fixed-size array is part of the place that holds the array *)
        let et, n = fixed_of t in
        let iv = tmp fc (TInt IInt) (expr fc ix).c in
        go (Printf.sprintf "%s.d[%s]" lv (fixed_index Ranges.Place ix ix iv n ix.l)) et rest
    | PIndex ix :: rest ->
        let et = match repr t with TArray et -> et | _ -> assert false in
        let iv = tmp fc (TInt IInt) (expr fc ix).c in
        if write then (if sure then line fc "STN_ASSUME_UNIQUE(%s);" lv else line fc "stn_array_make_unique(&%s);" lv);
        go (Printf.sprintf "((%s*)(%s)->data)[%s]" (cty fc.st et) lv (checked_index Ranges.Place ix iv (Printf.sprintf "stn_len(%s)" lv) ix.l)) et rest
  in
  match ((if p.via = None then Hashtbl.find_opt fc.cached p.root.vid else None), p.path) with
  | Some (d, n), PIndex ix :: rest ->
      (* hoisted for this loop: already unshared, and its data and length are fixed *)
      let et = match repr (ts fc p.root.vty) with TArray et -> et | _ -> assert false in
      let iv = tmp fc (TInt IInt) (expr fc ix).c in
      go (Printf.sprintf "%s[%s]" d (array_index fc ~proof:(Ranges.Place, ix) p.root ix iv n ix.l)) et rest
  | _ ->
      let start = root () in
      let t0 = match p.via with Some call -> ts fc call.ty | None -> ts fc p.root.vty in
      go start t0 p.path

(* Like place_lvalue, but only the index expressions are evaluated now. Making each array on
   the way unique and checking each index are left to the function returned, which emits them
   when it is called. A call takes the address of a mut place once its other arguments have
   run, and one of them can share an array or change its length. *)
and place_deferred ?(write = true) fc (p : place) : unit -> string =
  let rec go (t : ty) = function
    | [] -> fun lv -> lv
    | PField (_, f) :: rest ->
        let ft = List.assoc f (struct_fields fc.st t) in
        let k = go ft rest in
        fun lv -> k (Printf.sprintf "%s.%s" lv (fname f))
    | PTupleIx i :: rest ->
        let ft = match repr t with TTuple ts_ -> List.nth ts_ i | _ -> assert false in
        let k = go ft rest in
        fun lv -> k (Printf.sprintf "%s.f%d" lv i)
    | PIndex ix :: rest when is_pool t ->
        let et = match repr t with TNamed ("Pool", [ et ]) -> et | _ -> assert false in
        let rv = tmp fc ix.ty (expr fc ix).c in
        let k = go et rest in
        fun lv ->
          if write then (if p.via = None && Hashtbl.mem u_vars p.root.vid then line fc "STN_ASSUME_UNIQUE(%s);" lv
                         else line fc "stn_pool_make_unique(&%s);" lv);
          let sv = tmp fc (TInt U32) (pool_slot fc ~place:true ix (cty fc.st et) lv rv ix.l) in
          k (Printf.sprintf "STN_POOL_ITEM(%s, %s, %s)" lv (cty fc.st et) sv)
    | PIndex ix :: rest when is_fixed t ->
        let et, n = fixed_of t in
        let iv = tmp fc (TInt IInt) (expr fc ix).c in
        let k = go et rest in
        fun lv -> k (Printf.sprintf "%s.d[%s]" lv (fixed_index Ranges.Place ix ix iv n ix.l))
    | PIndex ix :: rest ->
        let et = match repr t with TArray et -> et | _ -> assert false in
        let iv = tmp fc (TInt IInt) (expr fc ix).c in
        let k = go et rest in
        fun lv ->
          if write then (if p.via = None && Hashtbl.mem u_vars p.root.vid then line fc "STN_ASSUME_UNIQUE(%s);" lv
                         else line fc "stn_array_make_unique(&%s);" lv);
          k (Printf.sprintf "((%s*)(%s)->data)[%s]" (cty fc.st et) lv (checked_index Ranges.Place ix iv (Printf.sprintf "stn_len(%s)" lv) ix.l))
  in
  match ((if p.via = None then Hashtbl.find_opt fc.cached p.root.vid else None), p.path) with
  | Some (d, n), PIndex ix :: rest ->
      let et = match repr (ts fc p.root.vty) with TArray et -> et | _ -> assert false in
      let iv = tmp fc (TInt IInt) (expr fc ix).c in
      let k = go et rest in
      fun () -> k (Printf.sprintf "%s[%s]" d (array_index fc ~proof:(Ranges.Place, ix) p.root ix iv n ix.l))
  | _ ->
      let start = place_root fc p in
      let t0 = match p.via with Some call -> ts fc call.ty | None -> ts fc p.root.vty in
      let k = go t0 p.path in
      fun () -> k start

(* where a place starts: its variable, or the place a lend call lends *)
and place_root fc (p : place) : string =
  match p.via with
  | Some call -> (expr fc call).c
  | None ->
  match Hashtbl.find_opt fc.vars p.root.vid with
  | Some (VDirect n) -> n
  | Some (VPtr n) -> "(*" ^ n ^ ")"
  | Some (VCell (n, _)) | Some (VCapCell (n, _)) -> n ^ "->value"
  | Some (VCap n) -> n
  | None -> failwith "cgen: unbound place root"

(* a place expression's address, to be taken later: see place_deferred *)
and place_deferred_of_expr ?(write = true) fc (e : texpr) : unit -> string =
  match to_place fc e with
  | Some p ->
      (match cell_root fc e with
       | Some (c, l) -> line fc "if (%s->busy) stn_trap(\"shared cell busy\", %s, \"a shared cell was accessed while it was lent out\");" c (loc_args l)
       | None -> ());
      place_deferred ~write fc p
  | None ->
      let s = tmp fc e.ty (own fc (expr fc e) e.ty) in
      fun () -> s

(* a place expression as a place: a variable or a lend call, then fields and elements *)
and to_place fc (e : texpr) : place option =
  match e.e with
  | XVar v -> Some { root = v; via = None; path = []; pty = e.ty }
  | XField (b, i, f) -> Option.map (fun p -> { p with path = p.path @ [ PField (i, f) ]; pty = e.ty }) (to_place fc b)
  | XTupleGet (b, i) -> Option.map (fun p -> { p with path = p.path @ [ PTupleIx i ]; pty = e.ty }) (to_place fc b)
  | XIndex (b, i) -> Option.map (fun p -> { p with path = p.path @ [ PIndex i ]; pty = e.ty }) (to_place fc b)
  | XCall (_, args, _) when lend_sig fc e <> None -> (
      let lent = match List.find_opt (fun a -> a.amode = MMut) args with Some a -> Some a | None -> (match args with a :: _ -> Some a | [] -> None) in
      match Option.bind lent (fun a -> to_place fc a.a) with
      | Some base -> Some { root = base.root; via = Some e; path = []; pty = e.ty }
      | None -> None)
  | _ -> None

and place_lvalue_of_expr fc (e : texpr) : string =
  match to_place fc e with
  | Some p ->
      (match cell_root fc e with
       | Some (c, l) -> line fc "if (%s->busy) stn_trap(\"shared cell busy\", %s, \"a shared cell was accessed while it was lent out\");" c (loc_args l)
       | None -> ());
      place_lvalue fc p
  | None ->
      (* not a place (cannot happen after type checking): pass a temporary *)
      tmp fc e.ty (own fc (expr fc e) e.ty)

(* the cell behind a place expression, with the location of its root *)
and cell_root fc (e : texpr) : (string * Syntax.loc) option =
  match e.e with
  | XVar v -> if is_cell fc v then Some (cell_ptr fc v, e.l) else None
  | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) -> cell_root fc b
  | _ -> None

(* a long access (section 13.3): the cell stays busy until the enclosing frame ends *)
and hold_busy fc (e : texpr) =
  match cell_root fc e with
  | Some (c, _) ->
      line fc "%s->busy = 1;" c;
      (match fc.frames with f :: _ -> f.owned <- (c, TNamed ("__unbusy", [])) :: f.owned | [] -> ())
  | None -> ()

(* ---------- loops ---------- *)

and loop_over fc (src : titer) (p : tpat) ?(before = fun () -> ()) ?count ?pop_array ?indexed_body (body : unit -> unit) =
  (* [before] runs once the source is evaluated and held, and the loop is about to start: it is
     where the arrays the body uses are hoisted, which must see what the source did to them *)
  let st = fc.st in
  match src with
  | IRange (a, b) ->
      let it = ts fc a.ty in
      let lo = tmp fc it (expr fc a).c and hi = tmp fc it (expr fc b).c in
      let i = fresh st "_i" in
      before ();
      Option.iter (fun k -> k (Printf.sprintf "(%s < %s ? (uint64_t)%s - (uint64_t)%s : 0)" lo hi hi lo)) count;
      let range_var = match p, natural_value fc a, natural_value fc b with
        | TPVar v, Some _, Some upper when upper > 0L && not v.vmut && not v.vcell ->
            Some (v.vid, Int64.pred upper)
        | _ -> None
      in
      let below = match p, range_var, b.e with
        | TPVar v, Some _, XVar n when Hashtbl.mem len_names n.vid -> Some (v.vid, Hashtbl.find len_names n.vid)
        | TPVar v, Some _, XCall (CBuiltin ("len@Array", _), [ { a = { e = XVar arr; _ }; _ } ], _) when fixed_array arr -> Some (v.vid, arr.vid)
        | _ -> None in
      let emit_loop ?(advance = "") () =
        let by = if (fc.checked_ranges <> [] && advance = "") || fc.unchecked_pops <> [] then 2 else 1 in
        let by = match indexed_body with Some b when advance = "" -> max by (unroll_by b) | _ -> by in
        if by > 1 then line fc "#pragma GCC unroll %d" by;
        line fc "for (%s %s = %s; %s < %s; %s++%s) {" (ct fc it) i lo i hi i advance;
        fc.ind <- fc.ind + 1;
        push fc FLoop;
        let _, binds = pat_test fc it p i in
        bind_pattern fc binds;
        push fc FScope;
        Option.iter (fun (id, max) -> Hashtbl.replace fc.natural_max id max) range_var;
        Option.iter (fun (id, arr) -> Hashtbl.replace index_below id arr) below;
        body ();
        Option.iter (fun (id, _) -> Hashtbl.remove index_below id) below;
        Option.iter (fun (id, _) -> Hashtbl.remove fc.natural_max id) range_var;
        pop fc;
        pop fc;
        fc.ind <- fc.ind - 1;
        line fc "}"
      in
      let index_guard = match range_var, indexed_body with
        (* a bound no tighter than the most an array can hold gives a guard that never holds *)
        | Some (id, upper), Some code when upper < Int64.pred max_alloc ->
            Hashtbl.replace fc.natural_max id upper;
            let guard = match guarded_indices fc code with [] -> None | guards -> Some guards in
            Hashtbl.remove fc.natural_max id;
            guard
        | _ -> None
      in
      let unique_array = match pop_array, index_guard, indexed_body with
        | None, None, Some code -> local_push_array fc code
        | _ -> None
      in
      let append = match p, indexed_body, repr it with
        | TPVar item, Some code, TInt (IInt | I64) -> affine_array_append fc item code
        | _ -> None
      in
      (* a body that is one unconditional push onto a plain local array: the count is known *)
      (match pop_array, index_guard, append, indexed_body with
       | None, None, None, Some code ->
           let action = match code.e with
             | XBlock ([ { st = SExpr call; _ } ], { e = XLit LUnit; _ }) -> call
             | XBlock ([], call) -> call
             | _ -> code
           in
           (match action.e, single_array_call fc "push@Array" code with
            | XCall (CBuiltin ("push@Array", _), { a = { e = XVar w; _ }; _ } :: _, _), Some v when w.vid = v.vid ->
                let array = var_read fc v in
                line fc "if (%s < %s) stn_array_reserve_hint(&%s, (uint64_t)%s - (uint64_t)%s);" lo hi array hi lo
            | _ -> ())
       | _ -> ());
      (match pop_array, index_guard, unique_array, append with
       | None, None, _, Some (v, base) ->
           let array = var_read fc v in
           let count = fresh st "_count" and done_ = fresh st "_appended" in
           let unique = if List.mem v.vid fc.unique_arrays then "" else Printf.sprintf "stn_unique(%s) && " array in
           line fc "uint8_t %s = 0;" done_;
           line fc "if (%s < %s && %s(uint64_t)%s - (uint64_t)%s <= (uint64_t)STN_MAX_ALLOC) {"
             lo hi unique hi lo;
           fc.ind <- fc.ind + 1;
           let offset = tmp fc it (expr fc base).c in
           let limit = fresh st "_limit" and first = fresh st "_first" in
           line fc "int64_t %s, %s;" first limit;
           line fc "if (!__builtin_add_overflow(%s, %s, &%s) && !__builtin_add_overflow(%s, %s - 1, &%s)) {"
             offset lo first offset hi limit;
           fc.ind <- fc.ind + 1;
           line fc "int64_t %s = (int64_t)((uint64_t)%s - (uint64_t)%s);" count hi lo;
           line fc "if ((uint64_t)%s - (uint64_t)%s > (uint64_t)(%s->cap - %s->len)) stn_array_reserve(&%s, (int64_t)((uint64_t)%s - (uint64_t)%s));" hi lo array array array hi lo;
           let data = fresh st "_data" in
           line fc "int64_t* %s = ((int64_t*)%s->data) + %s->len;" data array array;
           line fc "for (int64_t %s = 0; %s < %s; %s++) %s[%s] = %s + %s;"
             i i count i data i first i;
           line fc "%s->len += %s;" array count;
           line fc "%s = 1;" done_;
           fc.ind <- fc.ind - 1;
           line fc "}";
           fc.ind <- fc.ind - 1;
           line fc "}";
           line fc "if (!%s) {" done_;
           fc.ind <- fc.ind + 1;
           emit_loop ();
           fc.ind <- fc.ind - 1;
           line fc "}"
       | None, None, Some v, _ ->
           line fc "if (stn_unique(%s)) {" (var_read fc v);
           fc.ind <- fc.ind + 1;
           let saved = fc.unique_arrays in
           fc.unique_arrays <- v.vid :: saved;
           emit_loop ();
           fc.unique_arrays <- saved;
           fc.ind <- fc.ind - 1;
           line fc "} else {";
           fc.ind <- fc.ind + 1;
           emit_loop ();
           fc.ind <- fc.ind - 1;
           line fc "}"
       | None, None, None, _ -> emit_loop ()
       | None, Some guards, _, _ ->
           let condition = List.map (fun (_, limit, len, _) ->
               Printf.sprintf "%s > INT64_C(%Ld)" len limit) guards |> String.concat " && " in
           line fc "if (%s) {" condition;
           fc.ind <- fc.ind + 1;
           let saved = fc.checked_ranges and saved_indices = fc.loop_indices in
           fc.checked_ranges <- List.map (fun (id, limit, _, _) -> (id, limit)) guards @ saved;
           let _, _, _, index = List.hd guards in
           let advance =
             match range_var, index.e with
             | Some (id, _),
               XBin (Mod, { e = XBin (Mul, { e = XVar v; _ }, { e = XLit (LInt stride); _ }); _ },
                     { e = XLit (LInt modulus); _ }) when v.vid = id ->
                 (* The range proof bounds the initial product when the loop
                    executes. Adding a reduced stride modulo m needs one
                    subtraction or addition, both of which fit by construction. *)
                 let stride = Values.parse_int_lit stride and modulus = Values.parse_int_lit modulus in
                 let step = Int64.rem stride modulus in
                 let cutoff = Int64.sub modulus step in
                 let residue = fresh st "_index" in
                 line fc "uint64_t %s = ((uint64_t)%s * UINT64_C(%Ld)) %% UINT64_C(%Ld);"
                   residue lo stride modulus;
                 fc.loop_indices <- (index, Printf.sprintf "((int64_t)%s)" residue) :: saved_indices;
                 (* A loop that stores through the index takes the smaller of the two candidates,
                    unsigned: below the cutoff the subtraction wraps to a huge value, so the sum
                    wins. That compiles to a conditional move; a wrap mispredicted while stores
                    are in flight costs far more than the longer chain. A loop that only reads
                    is bound by that chain instead, and keeps the plain selection. *)
                 let stores =
                   match Option.map (fun (b : texpr) -> b.e) indexed_body with
                   | Some (XBlock (stmts, _)) ->
                       List.exists (fun (s : tstmt) ->
                           match s.st with
                           | SAssign ({ path = PIndex _ :: _; _ }, _) -> true
                           | _ -> false) stmts
                   | _ -> false
                 in
                 if stores then
                   Printf.sprintf ", %s = stn_residue_next(%s, UINT64_C(%Ld), UINT64_C(%Ld))"
                     residue residue step cutoff
                 else
                 Printf.sprintf ", %s = %s >= UINT64_C(%Ld) ? %s - UINT64_C(%Ld) : %s + UINT64_C(%Ld)"
                   residue residue cutoff residue cutoff residue step
             | _ -> ""
           in
           emit_loop ~advance ();
           fc.checked_ranges <- saved;
           fc.loop_indices <- saved_indices;
           fc.ind <- fc.ind - 1;
           line fc "} else {";
           fc.ind <- fc.ind + 1;
           emit_loop ();
           fc.ind <- fc.ind - 1;
           line fc "}"
       | Some v, _, _, _ ->
           let array = var_read fc v in
           line fc "if (%s < %s && stn_unique(%s) && (uint64_t)stn_len(%s) >= (uint64_t)%s - (uint64_t)%s) {"
             lo hi array array hi lo;
           fc.ind <- fc.ind + 1;
           (match Option.bind indexed_body (pop_reduction fc v) with
            | Some (sum, loc) ->
                let dst = var_read fc sum in
                line fc "%s = stn_array_sum_popped_i64(%s, (int64_t)((uint64_t)%s - (uint64_t)%s), %s, %s);"
                  dst array hi lo dst (loc_args loc)
            | None ->
                let remaining = fresh st "_remaining" in
                line fc "int64_t %s = stn_len(%s);" remaining array;
                push fc FScope;
                own_in fc (Printf.sprintf "(%s)->len = %s" array remaining) (TNamed ("__array_length", []));
                let saved = fc.unchecked_pops in
                fc.unchecked_pops <- (v.vid, remaining) :: saved;
                emit_loop ();
                fc.unchecked_pops <- saved;
                pop fc);
           fc.ind <- fc.ind - 1;
           line fc "} else {";
           fc.ind <- fc.ind + 1;
           emit_loop ();
           fc.ind <- fc.ind - 1;
           line fc "}")
  | IArray (a, mode) when is_fixed (ts fc a.ty) -> (
      (* a fixed-size array is walked where it is: its length is known, and it has no block *)
      let et, n = fixed_of (ts fc a.ty) in
      match mode, p with
      | MMut, TPVar var ->
          push fc FScope;
          let lv = place_lvalue_of_expr fc a in
          hold_busy fc a;
          let i = fresh st "_i" in
          before ();
          line fc "for (int64_t %s = 0; %s < %d; %s++) {" i i n i;
          fc.ind <- fc.ind + 1;
          push fc FLoop;
          let name = var_name var in
          line fc "%s* %s = &(%s).d[%s];" (cty st et) name lv i;
          Hashtbl.replace fc.vars var.vid (VPtr name);
          push fc FScope;
          body ();
          pop fc;
          pop fc;
          fc.ind <- fc.ind - 1;
          line fc "}";
          pop fc
      | MMut, _ -> unsupported a.l "for ... in mut with a pattern"
      | _ ->
          (* one that cannot change while the loop runs is read in place; any other is copied
             first, so that the body may change the variable it came from *)
          let ar = expr fc a in
          let src =
            if (not ar.owned) && stable_place fc a then begin
              let pn = fresh st "_fx" in
              line fc "%s const* %s = &(%s);" (ct fc a.ty) pn ar.c;
              "(*" ^ pn ^ ")"
            end else begin
              let h = tmp fc a.ty (own fc ar a.ty) in
              if rc fc a.ty then own_in fc h a.ty;
              h
            end in
          let i = fresh st "_i" in
          before ();
          Option.iter (fun k -> k (Printf.sprintf "UINT64_C(%d)" n)) count;
          line fc "for (int64_t %s = 0; %s < %d; %s++) {" i i n i;
          fc.ind <- fc.ind + 1;
          push fc FLoop;
          let x = tmp fc et (Printf.sprintf "%s.d[%s]" src i) in
          let _, binds = pat_test fc et p x in
          bind_pattern fc binds;
          push fc FScope;
          body ();
          pop fc;
          pop fc;
          fc.ind <- fc.ind - 1;
          line fc "}")
  | IArray (a, MMut) -> (
      match p with
      | TPVar var ->
          push fc FScope;
          let lv = place_lvalue_of_expr fc a in
          hold_busy fc a;
          let et = match repr (ts fc a.ty) with TArray et -> et | _ -> assert false in
          let i = fresh st "_i" in
          before ();
          line fc "for (int64_t %s = 0; %s < stn_len(%s); %s++) {" i i lv i;
          fc.ind <- fc.ind + 1;
          push fc FLoop;
          line fc "stn_array_make_unique(&%s);" lv;
          let n = var_name var in
          line fc "%s* %s = &((%s*)(%s)->data)[%s];" (cty st et) n (cty st et) lv i;
          Hashtbl.replace fc.vars var.vid (VPtr n);
          push fc FScope;
          body ();
          pop fc;
          pop fc;
          fc.ind <- fc.ind - 1;
          line fc "}";
          pop fc
      | _ -> unsupported a.l "for ... in mut with a pattern")
  | IArray ({ e = XCall (CBuiltin ("chars@Str", _), [ src ], _); _ }, MBorrow) ->
      (* the characters of a string are read off its bytes one at a time: no array of them is
         made. The loop holds the string, so what the body does to the variable it came from
         does not reach the bytes being read. *)
      let sv = tmp fc TStr (own fc (expr fc src.a) TStr) in
      own_in fc sv TStr;
      let n = fresh st "_n" and bytes = fresh st "_p" and i = fresh st "_i" in
      line fc "int64_t %s;" n;
      line fc "const unsigned char* %s = (const unsigned char*)stn_str_span(&%s, &%s);" bytes sv n;
      before ();
      line fc "for (int64_t %s = 0; %s < %s; ) {" i i n;
      fc.ind <- fc.ind + 1;
      push fc FLoop;
      let x = tmp fc TChar (Printf.sprintf "stn_str_next_char(%s, %s, &%s)" bytes n i) in
      let _, binds = pat_test fc TChar p x in
      bind_pattern fc binds;
      push fc FScope;
      body ();
      pop fc;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}"
  | IArray ({ e = XCall (CBuiltin (("entries@Map" | "items@Set" as source), tys), [ src ], _); _ }, _) ->
      (* a Map or a Set is walked where it is, entry by entry in insertion order, with no array of
         its entries made first. The loop holds a reference of its own, so a write in the body makes
         the variable a table of its own and the walk goes on over the one it started with. *)
      let tys = List.map (ts fc) tys in
      let mt = ts fc src.a.ty in
      let mv = tmp fc mt (own fc (expr fc src.a) mt) in
      own_in fc mv mt;
      let pos = fresh st "_pos" and e = fresh st "_e" in
      before ();
      line fc "int64_t %s = 0;" pos;
      line fc "for (char* %s; (%s = stn_map_next(%s, &%s)); ) {" e e mv pos;
      fc.ind <- fc.ind + 1;
      push fc FLoop;
      let kt = List.hd tys in
      let et, x =
        if source = "entries@Map" then begin
          let vt = List.nth tys 1 in
          let pair = TTuple [ kt; vt ] in
          (pair, tmp fc pair (Printf.sprintf "(%s){ *(%s*)(%s + %s->koff), *(%s*)(%s + %s->voff) }" (ct fc pair) (ct fc kt) e mv (ct fc vt) e mv))
        end
        else (kt, tmp fc kt (Printf.sprintf "*(%s*)(%s + %s->koff)" (ct fc kt) e mv))
      in
      let _, binds = pat_test fc et p x in
      bind_pattern fc binds;
      push fc FScope;
      body ();
      pop fc;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}"
  | IArray ({ e = XCall (CBuiltin ("entries@Pool", tys), [ src ], _); _ }, _) ->
      (* a Pool is walked where it is, slot by slot, with no array of its elements made first. The
         loop holds a reference of its own, so a write in the body makes the variable a pool of its
         own and the walk goes on over the one it started with. *)
      let et = ts fc (List.hd tys) in
      let pt = ts fc src.a.ty in
      let pv = tmp fc pt (own fc (expr fc src.a) pt) in
      own_in fc pv pt;
      let sl = fresh st "_s" in
      before ();
      (* a comprehension over it is told how many elements are coming *)
      Option.iter (fun k -> k (Printf.sprintf "(uint64_t)%s->len" pv)) count;
      line fc "for (uint32_t %s = 0; %s < %s->used; %s++) {" sl sl pv sl;
      fc.ind <- fc.ind + 1;
      line fc "if (!(STN_POOL_GEN_AT(%s, %s, STN_POOL_STRIDE(%s)) & 1)) continue;" pv sl (ct fc et);
      push fc FLoop;
      let pair = TTuple [ TNamed ("Ref", [ et ]); et ] in
      let x = tmp fc pair (Printf.sprintf "(%s){ stn_pool_ref(%s, %s, STN_POOL_STRIDE(%s)), STN_POOL_ITEM(%s, %s, %s) }" (ct fc pair) pv sl (ct fc et) pv (ct fc et) sl) in
      let _, binds = pat_test fc pair p x in
      bind_pattern fc binds;
      push fc FScope;
      body ();
      pop fc;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}"
  | IArray (a, _) ->
      let et = match repr (ts fc a.ty) with TArray et -> et | _ -> assert false in
      (* the loop holds its own reference, so the body may change the variable freely. An array
         that grows on the value stack needs none: a push can only add after the elements the
         loop reads, and what it moves from stays where it is until the scope ends *)
      let grown = match a.e with XVar v -> grows_on_vs v | _ -> false in
      (* nor does an array that cannot change while the loop runs: a binding that is never
         assigned, or a field or element of one, which the loop pins (see note_moves) *)
      let grown = grown || stable_place fc a in
      let av = if grown then tmp fc a.ty (expr fc a).c else tmp fc a.ty (own fc (expr fc a) a.ty) in
      if not grown then own_in fc av a.ty;
      let i = fresh st "_i" in
      let data = fresh st "_data" and len = fresh st "_length" in
      line fc "%s const* %s = (%s const*)%s->data; int64_t %s = stn_len(%s);"
        (ct fc et) data (ct fc et) av len av;
      before ();
      Option.iter (fun k -> k (Printf.sprintf "(uint64_t)%s" len)) count;
      (match indexed_body with
       | Some b when not (needs_rc st et) -> line fc "#pragma GCC unroll %d" (max 2 (unroll_by b))
       | Some b when unroll_by b > 1 -> line fc "#pragma GCC unroll %d" (unroll_by b)
       | _ -> ());
      line fc "for (int64_t %s = 0; %s < %s; %s++) {" i i len i;
      fc.ind <- fc.ind + 1;
      push fc FLoop;
      (* An element that is a struct, a tuple or a ref is named where it is, not copied: the array
         does not move while the loop runs, and a copy of the whole element is carried through
         the loop by the C compiler even where the body reads one field of it. *)
      let in_place = match repr et with
        | TTuple _ | TNamed ("Ref", _) -> true
        | TNamed _ as t -> is_struct st t
        | _ -> false in
      (match p with
       | TPVar v when in_place && not v.vcell && not v.vcaptured && not v.vmut ->
           let n = var_name v in
           line fc "%s const* %s = &%s[%s];" (ct fc et) n data i;
           Hashtbl.replace fc.vars v.vid (VPtr n)
       | _ ->
           let x = tmp fc et (Printf.sprintf "%s[%s]" data i) in
           let _, binds = pat_test fc et p x in
           bind_pattern fc binds);
      push fc FScope;
      body ();
      pop fc;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}"

(* ---------- hoisting arrays out of loops ---------- *)

(* A loop whose body uses an array variable only through element reads, element writes
   and len cannot change that array's identity or length: nothing else can reach a
   local or mut parameter that is not a shared cell. The array is made unshared once
   before the loop (if the body writes it), and its data pointer and length are read
   into locals, so the bounds checks compare against a value the C compiler knows is
   fixed. Every check stays. *)
and with_hoisted fc (body : texpr list) (k : unit -> unit) =
  let plan = hoist_plan fc body in
  let added = emit_hoists fc plan in
  k ();
  List.iter (Hashtbl.remove fc.cached) added

(* The arrays of [body] that can be hoisted, and whether the body writes each. *)
and hoist_plan fc (body : texpr list) : (var * bool) list =
  let cands = Hashtbl.create 4 in
  let candidate (v : var) =
    match (repr (ts fc v.vty), Hashtbl.find_opt fc.vars v.vid) with
    | TArray _, Some (VDirect _ | VPtr _) when not (Hashtbl.mem fc.cached v.vid) -> Hashtbl.replace cands v.vid v
    | _ -> ()
  in
  List.iter (walk_texpr
      (fun e -> match e.e with XVar v -> candidate v | _ -> ())
      (fun (s : tstmt) -> match s.st with SAssign (p, _) when p.via = None -> candidate p.root | _ -> ())) body;
  List.rev (Hashtbl.fold (fun _ (v : var) acc -> match hoistable v body with Some writes -> (v, writes) :: acc | None -> acc) cands [])

(* Make those arrays unshared (if written) and read their data pointer and length. This is
   done where the loop is about to start: a `for` over a value that shares an array (its own
   array, or a struct that holds it) has made it shared by then, and the write must copy. *)
and emit_hoists fc (plan : (var * bool) list) : int list =
  List.map
    (fun ((v : var), writes) ->
      let lv = var_read fc v in
      let et = match repr (ts fc v.vty) with TArray et -> et | _ -> assert false in
      if writes then line fc "stn_array_make_unique(&%s);" lv;
      let d = fresh fc.st "_d" and n = fresh fc.st "_n" in
      line fc "%s* %s = (%s*)(%s)->data; int64_t %s = stn_len(%s);" (ct fc et) d (ct fc et) lv n lv;
      Hashtbl.replace fc.cached v.vid (d, n);
      v.vid)
    plan

and iter_vars (f : var -> unit) (e : texpr) = walk_texpr (fun (x : texpr) -> match x.e with XVar v -> f v | _ -> ()) (fun _ -> ()) e

(* visit every expression and statement *)
and walk_texpr (fe : texpr -> unit) (fs : tstmt -> unit) (e : texpr) =
  let we = walk_texpr fe fs in
  let wit = function IRange (a, b) -> we a; we b | IArray (a, _) -> we a in
  let rec ws (s : tstmt) =
    fs s;
    match s.st with
    | SLet (_, e) | SVar (_, e) | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e -> we e
    | SAssign (p, e) ->
        Option.iter we p.via;
        List.iter (function PIndex i -> we i | _ -> ()) p.path;
        we e
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> we c; we b
    | SFor (_, it, b) -> wit it; we b
    | SLocalFn (_, lam) -> we lam.lbody
    | SLend e | SYield e -> we e
  in
  fe e;
  match e.e with
  | XLit _ | XNone | XVar _ | XFnRef _ -> ()
  | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter we es
  | XCall (cl, args, _) -> (match cl with CClosure f -> we f | _ -> ()); List.iter (fun a -> we a.a) args
  | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> we b
  | XIndex (a, b) | XBin (_, a, b) -> we a; we b
  | XSlice (a, b, c) | XIf (a, b, c) -> we a; we b; we c
  | XBlock (ss, v) -> List.iter ws ss; we v
  | XMatch (s, arms) -> we s; List.iter (fun a -> Option.iter we a.guard; we a.body) arms
  | XLambda lam -> we lam.lbody
  | XComp (b, cs) -> we b; List.iter (fun cp -> wit cp.csrc; Option.iter we cp.ccond) cs

(* A loop `while c and not f` whose body sets f only by a top-level `if e: f = true` leaves at
   once from there, after the few assignments of scalars that follow it in the body: those would
   run, then the test, which then fails. That test is left out, so c may only compare. A C
   compiler otherwise carries f around the loop, and clang pays for it in every round. *)
and flag_exit (c : texpr) (body : texpr) : texpr =
  let rec pure (e : texpr) = match e.e with
    | XLit _ | XVar _ -> true
    | XNot a -> pure a
    | XBin ((Eq | Ne | Lt | Le | Gt | Ge | And | Or), a, b) -> pure a && pure b
    | _ -> false in
  let flag = match c.e with
    | XNot { e = XVar f; _ } -> Some f
    | XBin (And, a, { e = XNot { e = XVar f; _ }; _ }) when pure a -> Some f
    | _ -> None in
  match flag, body.e with
  | Some f, XBlock (ss, ({ e = XLit LUnit; _ } as unit_e)) when f.vmut && not f.vcell && not f.vcaptured ->
      let writes = ref 0 in
      walk_texpr
        (fun e -> match e.e with
           | XCall (_, args, _) -> List.iter (fun a -> if a.amode = MMut then iter_vars (fun x -> if x.vid = f.vid then writes := 2) a.a) args
           | _ -> ())
        (fun s -> match s.st with SAssign (p, _) when p.root.vid = f.vid -> incr writes | _ -> ())
        body;
      let sets_f (s : tstmt) = match s.st with
        | SExpr { e = XIf (_, { e = XBlock ([ { st = SAssign ({ root; via = None; path = []; _ }, { e = XLit (LBool true); _ }); _ } ],
                                             { e = XLit LUnit; _ }); _ },
                           { e = XLit LUnit | XBlock ([], { e = XLit LUnit; _ }); _ }); _ } -> root.vid = f.vid
        | _ -> false in
      let rec scalar (e : texpr) = match e.e with
        | XLit _ | XVar _ -> true
        | XBin (_, a, b) -> scalar a && scalar b
        | XNeg a | XNot a | XConv a -> scalar a
        | _ -> false in
      let simple (s : tstmt) = match s.st with
        | SAssign ({ root; via = None; path = []; _ }, e) ->
            (match repr root.vty with TInt _ | TFloat | TF32 | TBool -> true | _ -> false)
            && not root.vcell && not root.vcaptured && root.vid <> f.vid && scalar e
        | _ -> false in
      let rec split acc = function
        | s :: rest when sets_f s -> Some (List.rev acc, s, rest)
        | s :: rest -> split (s :: acc) rest
        | [] -> None in
      (match split [] ss with
       | Some (before, ({ st = SExpr ({ e = XIf (e, ({ e = XBlock ([ set ], _); _ } as yes), no); _ } as ife); _ } as s), rest)
         when !writes = 1 && List.length rest <= 3 && List.for_all simple rest ->
           let yes = { yes with e = XBlock ((set :: rest) @ [ { st = SBreak; sl = s.sl } ], unit_e) } in
           { body with e = XBlock (before @ ({ s with st = SExpr { ife with e = XIf (e, yes, no) } } :: rest), unit_e) }
       | _ -> body)
  | _ -> body

(* A product of two Float variables that the body of a loop computes before its first assignment
   to either, and again after its last (on the way of every round), is carried to the next round
   in a variable, as gcc finds by itself and clang does not: one product less each round, the
   squares of z in mandelbrot. Returns the statement that starts the variable before the loop. *)
and carry_products fc (test : texpr) (body : texpr) : tstmt list * texpr =
  match body.e with
  | XBlock (_, ({ e = XLit LUnit; _ } as unit_e)) ->
      let bad = ref false in
      walk_texpr (fun e -> match e.e with XLambda _ | XComp _ -> bad := true | _ -> ())
        (fun s -> match s.st with SContinue | SYield _ | SLocalFn _ -> bad := true | _ -> ()) body;
      if !bad then ([], body) else
      let one (s : tstmt) = { body with e = XBlock ([ s ], unit_e) } in
      let assigns (v : var) (s : tstmt) =
        let r = ref false in
        walk_texpr
          (fun e -> match e.e with
             | XCall (_, args, _) -> List.iter (fun a -> if a.amode = MMut then iter_vars (fun x -> if x.vid = v.vid then r := true) a.a) args
             | _ -> ())
          (fun s -> match s.st with SAssign (p, _) when p.root.vid = v.vid -> r := true | _ -> ())
          (one s);
        !r in
      let key (e : texpr) = match e.e, repr e.ty with
        | XBin (Mul, { e = XVar a; _ }, { e = XVar b; _ }), TFloat
          when Hashtbl.mem fc.vars a.vid && Hashtbl.mem fc.vars b.vid
               && not a.vcell && not b.vcell && not a.vcaptured && not b.vcaptured -> Some (a.vid, b.vid)
        | _ -> None in
      let prods = ref [] in
      walk_texpr (fun e -> match key e with
          | Some k when not (List.mem_assoc k !prods) -> prods := (k, e) :: !prods
          | _ -> ()) (fun _ -> ()) body;
      (* put [x] in place of the product: everywhere, or with [uncond] only where it is always evaluated *)
      let subst k (x : texpr) ~uncond (s : tstmt) =
        let n = ref 0 in
        let rec go (e : texpr) = if key e = Some k then (incr n; x) else
          match e.e with
          | XBin ((And | Or) as op, a, b) -> { e with e = XBin (op, go a, if uncond then b else go b) }
          | XBin (op, a, b) -> { e with e = XBin (op, go a, go b) }
          | XNeg a -> { e with e = XNeg (go a) }
          | XNot a -> { e with e = XNot (go a) }
          | XConv a -> { e with e = XConv (go a) }
          | XIf (a, b, c) -> { e with e = XIf (go a, (if uncond then b else go b), if uncond then c else go c) }
          | _ -> e in
        let st = match s.st with
          | SExpr e -> SExpr (go e)
          | SLet (p, e) -> SLet (p, go e)
          | SVar (v, e) -> SVar (v, go e)
          | SAssign (p, e) -> SAssign (p, go e)
          | st -> st in
        ({ s with st }, !n) in
      let carry (pre, ss) (k, (prod : texpr)) =
        let a, b = match prod.e with XBin (_, { e = XVar a; _ }, { e = XVar b; _ }) -> (a, b) | _ -> assert false in
        let writes s = assigns a s || assigns b s in
        if not (List.exists writes ss) || writes { st = SExpr test; sl = test.l } || List.length pre >= 4 then (pre, ss) else
        let arr = Array.of_list ss in
        let n = Array.length arr in
        let first = ref n and last = ref (-1) in
        Array.iteri (fun i s -> if writes s then (if i < !first then first := i; last := i)) arr;
        let v = new_var "sq" prod.ty true VLocal in
        let xv = { prod with e = XVar v } in
        (* where it is computed again, always, after the last assignment *)
        let late = ref None in
        for i = n - 1 downto !last + 1 do
          if snd (subst k xv ~uncond:true arr.(i)) > 0 then late := Some i
        done;
        let early_ok i = i < !first || (i = !first && match arr.(i).st with
            | SAssign ({ via = None; path = []; _ }, e) -> not (writes { (arr.(i)) with st = SExpr e })
            | _ -> false) in
        let early = ref 0 in
        let arr' = Array.mapi (fun i s -> if early_ok i then (let s', c = subst k xv ~uncond:false s in early := !early + c; s') else s) arr in
        match !late with
        | Some l when !early > 0 ->
            let out = ref [] in
            Array.iteri (fun i s ->
                if i = l then begin
                  let s', _ = subst k xv ~uncond:true s in
                  out := s' :: { st = SAssign ({ root = v; via = None; path = []; pty = prod.ty }, prod); sl = s.sl } :: !out
                end else out := s :: !out) arr';
            ({ st = SVar (v, prod); sl = prod.l } :: pre, List.rev !out)
        | _ -> (pre, ss)
      in
      let ss = match body.e with XBlock (ss, _) -> ss | _ -> assert false in
      let pre, ss = List.fold_left carry ([], ss) (List.rev !prods) in
      (List.rev pre, { body with e = XBlock (ss, unit_e) })
  | _ -> ([], body)


(* How many times over the C compiler is asked to write a loop with this body, as Rust's compiler
   does by itself: a loop of a few instructions is otherwise held up by its own test and jump.
   Four times for a body without a test, which then runs out of order across the copies; twice for
   one with a test, whose copies the branch predictor must tell apart; not at all for a body with
   a loop of its own, or one in a function that yields, whose yields jump into it. A yield of a
   function written in place stands for the body of the loop it was written for. *)
and unroll_by ?(ctx = !inl_ctx) (body : texpr) : int =
  let loops = ref false and tests = ref false and yields = ref false in
  walk_texpr (fun (x : texpr) -> match x.e with
      | XIf _ | XMatch _ | XTry _ | XFail _ -> tests := true
      | XComp _ | XLambda _ -> loops := true
      | _ -> ())
    (fun (s : tstmt) -> match s.st with
       | SWhile _ | SFor _ | SLocalFn _ -> loops := true
       | SBreak | SContinue | SReturn _ | SAssert _ | SCheck _ -> tests := true
       | SYield _ -> yields := true
       | _ -> ()) body;
  (* Integer arithmetic that traps on overflow is a way out of the loop too, counted here in the
     body and in the functions it calls by name. Clang unrolls a loop with many such ways out
     badly four times over (each copy waits on the tests of the last), well twice. *)
  let traps = ref 0 in
  let count_traps =
    walk_texpr (fun (x : texpr) -> match x.e, x.ty with
        | XBin ((Add | Sub | Mul), _, _), TInt _ -> incr traps
        | _ -> ())
      (fun _ -> ()) in
  count_traps body;
  walk_texpr (fun (x : texpr) -> match x.e with
      | XCall (CFn (u, _), _, _) ->
          (match Hashtbl.find_opt !unroll_fns u with Some f -> count_traps f.fbody | None -> ())
      | _ -> ())
    (fun _ -> ()) body;
  let many_traps = !traps >= 3 in
  if !loops then 1
  else if !yields then
    (match ctx with
     | Some i -> let k = unroll_by ~ctx:i.iouter i.ibody in if k <= 1 then k else if !tests then 2 else k
     | None -> 1)
  else if !tests || many_traps then 2 else 4

(* The function instances a call runs, in a function compiled with the type arguments [sub]: the
   function it names, or the method of the impl that a trait call is resolved to, as when the call
   is generated, each with its own type arguments. A trait call on a primitive type, which runs no
   function of the program, gives none. *)
and called st (sub : (string * ty) list) (x : texpr) : (string * ty list) list =
  match x.e with
  | XCall (CFn (u, tys), _, _) -> [ (u, List.map (subst sub) tys) ]
  | XCall (CTrait (tr, ta, m, self, own), _, _) -> (
      let self = subst sub self and ta = List.map (subst sub) ta in
      let resolve t = try Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) tr ta m t with _ -> None in
      match resolve self with
      | Some (f, ftys) -> [ (f, ftys @ List.map (subst sub) own) ]
      | None ->
          (* A trait the compiler derives for a tuple, an array, an option or the like (==, hash,
             show, ordering) runs the impls of what the type is made of. *)
          let seen = Hashtbl.create 8 and found = ref [] in
          let rec parts (t : ty) =
            let key = mangle t in
            if not (Hashtbl.mem seen key) then begin
              Hashtbl.replace seen key ();
              (match resolve t with Some (f, ftys) -> found := (f, ftys) :: !found | None -> ());
              match repr t with
              | TArray e -> parts e
              | TTuple ts -> List.iter parts ts
              | TNamed ("FixedArray", [ et; _ ]) -> parts et
              | TNamed (n, args) ->
                  List.iter parts args;
                  (match Hashtbl.find_opt st.prog.decls n with
                   | Some { dbody = DStruct fs; dparams; _ } when List.length dparams = List.length args ->
                       let s = List.combine dparams args in
                       List.iter (fun (f : field_info) -> parts (subst s f.fty)) fs
                   | Some { dbody = DData vs; dparams; _ } when List.length dparams = List.length args ->
                       let s = List.combine dparams args in
                       List.iter (fun (v : variant_info) -> List.iter (fun (f : field_info) -> parts (subst s f.fty)) v.vfields) vs
                   | _ -> ())
              | _ -> ()
            end in
          parts self;
          !found)
  | _ -> []

(* Whether a function instance can call the instance [target], directly or through the instances
   it calls. The walk is over instances, as code generation is: `b[Plain]` calls `Plain.step`,
   whatever other impls of the trait there are, and `a[Other]` calling `a[Plain]` is a call of
   another function. However many instances a program has, and however large the types written
   in it, the walk sees each instance once. Only a program whose instances never stop has no end
   to walk to, and that is told by growth along a path of calls, as when instances are asked for
   (request_instance): a function met sixteen times on one path, each time at larger type
   arguments, is taken to reach the target. Such a program is refused for that growth anyway. *)
and reaches st ((from, from_tys) : string * ty list) (target : string) : bool =
  let seen = Hashtbl.create 16 in
  let rec go (path : (string * int) list) (u, tys) =
    let key = inst_name u tys in
    let size = List.fold_left (fun n t -> n + type_size t) 0 tys in
    (* how often u is on the path at smaller and smaller type arguments, going back *)
    let rec grown count at_most = function
      | [] -> count
      | (v, sz) :: rest -> if v = u && sz < at_most then grown (count + 1) sz rest else grown count at_most rest in
    grown 0 size path >= 16
    || ((not (Hashtbl.mem seen key))
        && begin
          Hashtbl.replace seen key ();
          match Hashtbl.find_opt st.prog.fns u with
          | None -> false
          | Some f ->
              let sub = try List.combine (List.map fst f.fsig.stparams) tys with Invalid_argument _ -> [] in
              let callees = ref [] in
              walk_texpr (fun (x : texpr) -> callees := called st sub x @ !callees) (fun _ -> ()) f.fbody;
              List.exists (fun (g, gtys) -> inst_name g gtys = target || go ((u, size) :: path) (g, gtys)) !callees
        end) in
  go [] (from, from_tys)

(* Whether a function loops, itself or through a function it calls by name. *)
and loops st uname =
  match Hashtbl.find_opt st.loops uname with
  | Some b -> b
  | None ->
      Hashtbl.replace st.loops uname false;   (* a cycle of calls adds nothing *)
      let found = ref false in
      (match Hashtbl.find_opt st.prog.fns uname with
       | Some tf ->
           walk_texpr
             (fun (x : texpr) -> match x.e with
                | XComp _ -> found := true
                | XCall (CFn (u, _), _, _) -> if not !found && loops st u then found := true
                | _ -> ())
             (fun (s : tstmt) -> match s.st with SWhile _ | SFor _ -> found := true | _ -> ())
             tf.fbody
       | None -> ());
      Hashtbl.replace st.loops uname !found;
      !found

(* Check length once for up to two arrays with bounded subscripts. The
   fallback retains the per-access trap and its original source location. *)
and guarded_indices fc body =
  let guards = ref [] and count = ref 0 in
  let inspect v (index : texpr) =
    match index.e, Hashtbl.find_opt fc.cached v.vid, natural_bound fc index with
    | (XBin (Mod, _, _) | XVar _), Some (_, len), Some limit ->
        (match List.find_opt (fun (id, _, _, _) -> id = v.vid) !guards with
         | None when !count < 2 ->
             incr count;
             guards := (v.vid, limit, len, index) :: !guards
         | Some (_, prior, _, _) when limit > prior ->
             guards := List.map (fun ((id, _, _, _) as old) ->
                 if id = v.vid then (id, limit, len, index) else old) !guards
         | _ -> ())
    | _ -> ()
  in
  walk_texpr
    (fun e -> match e.e with XIndex ({ e = XVar v; _ }, index) -> inspect v index | _ -> ())
    (fun (s : tstmt) -> match s.st with
       | SAssign ({ via = None; root; path = PIndex index :: _; _ }, _) -> inspect root index
       | _ -> ())
    body;
  List.rev !guards

(* Push and clear preserve uniqueness on a direct local array of Copy
   scalars. Indexed reads return scalars and cannot create aliases. *)
and local_push_array fc body =
  let candidate = ref None in
  let allowed = ref [] in
  let permit receiver = allowed := receiver :: !allowed in
  walk_texpr (fun e -> match e.e with
    | XCall (CBuiltin (("push@Array" | "clear@Array"), _),
             { a = ({ e = XVar v; _ } as receiver); _ } :: _, _)
      when not v.vcell && not v.vcaptured && v.vkind = VLocal && not (grows_on_vs v)
           && not (List.mem v.vid fc.unique_arrays)
           && (match Hashtbl.find_opt fc.vars v.vid with Some (VDirect _) -> true | _ -> false)
           && (match repr (ts fc v.vty) with TArray (TInt _ | TBool | TFloat | TF32 | TChar) -> true | _ -> false) ->
        permit receiver;
        if !candidate = None then candidate := Some v
    | XIndex (({ e = XVar _; _ } as receiver), _) -> permit receiver
    | _ -> ()) (fun _ -> ()) body;
  match !candidate with
  | None -> None
  | Some v ->
      let safe = ref true in
      walk_texpr (fun e -> match e.e with
        | XVar w when w.vid = v.vid && not (List.exists ((==) e) !allowed) -> safe := false
        | _ -> ())
        (fun (s : tstmt) -> match s.st with
          | SAssign (p, _) when p.root.vid = v.vid -> safe := false
          | _ -> ()) body;
      if !safe then Some v else None

(* A pure sum of popped integers can run entirely over a tight descending
   range, preserving each checked addition and the final array length. *)
and pop_reduction fc array body =
  match repr (ts fc array.vty), body.e with
  | TArray (TInt (IInt | I64)),
    XBlock ([ { st = SAssign (place,
               ({ e = XBin (Add, { e = XVar lhs; _ },
                 { e = XCall (CFn (callee, _),
                     [ { a = { e = XCall (CBuiltin ("pop@Array", _),
                               [ { a = { e = XVar receiver; _ }; _ } ], _); _ }; _ } ], _); _ }); _ } as add)); _ } ],
             { e = XLit LUnit; _ })
    when place.via = None && place.path = [] && lhs.vid = place.root.vid && not lhs.vcell
         && receiver.vid = array.vid
         && (match repr (ts fc lhs.vty) with TInt (IInt | I64) -> true | _ -> false) ->
      let signature = (Hashtbl.find fc.st.prog.fns callee).fsig in
      if signature.smodule = "core" && signature.sdisplay = "unwrap" then Some (lhs, add.l) else None
  | _ -> None

(* Only one syntactic push or pop, on a direct local array, can execute per iteration.
   Reject other uses, nested iteration, and closures so neither the identity nor
   the reference count can change on the specialized path. *)
and single_array_call fc builtin body =
  let candidate = ref None and allowed = ref true in
  walk_texpr (fun e ->
    match e.e with
    | XCall (CBuiltin (name, _), { a = ({ e = XVar v; _ } as receiver); _ } :: _, _)
      when name = builtin && not v.vcell && not v.vcaptured && v.vkind = VLocal && not (grows_on_vs v)
           && (match Hashtbl.find_opt fc.vars v.vid with Some (VDirect _) -> true | _ -> false) ->
        (match !candidate with None -> candidate := Some (v, receiver) | Some _ -> allowed := false)
    | XLambda _ | XComp _ -> allowed := false
    | _ -> ())
    (fun (s : tstmt) -> match s.st with SFor _ | SWhile _ | SLocalFn _ -> allowed := false | _ -> ())
    body;
  match !candidate with
  | Some (v, receiver) when !allowed ->
      walk_texpr (fun e -> match e.e with
          | XVar w when w.vid = v.vid && e != receiver -> allowed := false
          | _ -> ())
        (fun (s : tstmt) -> match s.st with
          | SAssign (p, _) when p.root.vid = v.vid -> allowed := false
          | _ -> ()) body;
      if !allowed then Some v else None
  | _ -> None

(* With a single push of an affine Int value, the range endpoints prove every
   addition fits. The fast path uses existing capacity and commits length once. *)
and affine_array_append fc item body =
  let action = match body.e with
    | XBlock ([ { st = SExpr call; _ } ], { e = XLit LUnit; _ }) -> call
    | XBlock ([], call) -> call
    | _ -> body
  in
  let rec invariant e =
    match e.e with
    | XLit (LInt _) -> true
    | XVar v ->
        v.vid <> item.vid && not v.vcell
        && (match Hashtbl.find_opt fc.vars v.vid with Some (VDirect _) -> true | _ -> false)
    | XBin ((Add | Sub | Mul), a, b) -> invariant a && invariant b
    | _ -> false
  in
  let affine = match action.e with
    | XCall (CBuiltin ("push@Array", _), [ _; { a = { e = XBin (Add, base, { e = XVar index; _ }); _ }; _ } ], _)
      when index.vid = item.vid && invariant base -> Some base
    | XCall (CBuiltin ("push@Array", _), [ _; { a = { e = XBin (Add, { e = XVar index; _ }, base); _ }; _ } ], _)
      when index.vid = item.vid && invariant base -> Some base
    | _ -> None
  in
  match affine with
  | Some base ->
      (match single_array_call fc "push@Array" body with
       | Some v when (match repr (ts fc v.vty) with TArray (TInt (IInt | I64)) -> true | _ -> false) ->
           Some (v, base)
       | _ -> None)
  | _ -> None

(* Some writes when [v] is used only through elements and len in [body] *)
and hoistable (v : var) (body : texpr list) : bool option =
  let writes = ref false in
  let is_v (e : texpr) = match e.e with XVar w -> w.vid = v.vid | _ -> false in
  let rec ok (e : texpr) : bool =
    match e.e with
    | XVar w -> w.vid <> v.vid
    | XIndex (a, i) when is_v a -> ok i
    | XCall (CBuiltin ("len@Array", _), [ a ], _) when is_v a.a -> true
    | XLambda lam -> (not (List.exists (fun (c : var) -> c.vid = v.vid) lam.lcaps)) && ok lam.lbody
    | XCall (cl, args, _) ->
        (* an element passed as mut may be written *)
        List.iter (fun a -> if a.amode = MMut && mentions a.a then writes := true) args;
        (match cl with CClosure f -> ok f | _ -> true) && List.for_all (fun a -> ok a.a) args
    | _ -> children_ok e
  and mentions (e : texpr) = let m = ref false in iter_vars (fun w -> if w.vid = v.vid then m := true) e; !m
  and children_ok (e : texpr) : bool =
    let good = ref true in
    let first = ref true in
    (* check the immediate children only; ok recurses itself *)
    let visit_child (c : texpr) = if not (ok c) then good := false in
    let wit = function IRange (a, b) -> visit_child a; visit_child b | IArray (a, _) -> visit_child a in
    let rec st (s : tstmt) =
      match s.st with
      | SLet (_, e) | SVar (_, e) | SExpr e | SReturn e | SAssert (e, _) | SAssertFails (_, e) | SCheck e -> visit_child e
      | SAssign (p, e) ->
          if p.root.vid = v.vid then
            (match p.via, p.path with None, PIndex _ :: _ -> writes := true | _ -> good := false);
          Option.iter visit_child p.via;
          List.iter (function PIndex i -> visit_child i | _ -> ()) p.path;
          visit_child e
      | SBreak | SContinue -> ()
      | SWhile (c, b) -> visit_child c; visit_child b
      | SFor (_, it, b) -> wit it; visit_child b
      | SLend e | SYield e -> visit_child e
      | SLocalFn (_, lam) ->
          if List.exists (fun (c : var) -> c.vid = v.vid) lam.lcaps then good := false;
          visit_child lam.lbody
    in
    ignore first;
    (match e.e with
     | XLit _ | XNone | XVar _ | XFnRef _ | XLambda _ | XCall _ -> ()
     | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter visit_child es
     | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> visit_child b
     | XIndex (a, b) | XBin (_, a, b) -> visit_child a; visit_child b
     | XSlice (a, b, c) | XIf (a, b, c) -> visit_child a; visit_child b; visit_child c
     | XBlock (ss, x) -> List.iter st ss; visit_child x
     | XMatch (s, arms) -> visit_child s; List.iter (fun a -> Option.iter visit_child a.guard; visit_child a.body) arms
     | XComp (b, cs) -> visit_child b; List.iter (fun cp -> wit cp.csrc; Option.iter visit_child cp.ccond) cs);
    !good
  in
  if v.vcell then None else if List.for_all ok body then Some !writes else None

(* ---------- statements ---------- *)

(* An array literal that stays (section 10.2), built in this frame: a block of the array's size in
   which its elements are written, with a count that is not kept. Its elements hold nothing counted
   (Escape.count_free), so there is nothing to release, and nothing can keep it. A debug build counts
   it all the same and checks, where it ends, that nothing kept it. *)
and stack_array_of fc elt (es : texpr list) : string =
  let st = fc.st in
  let vs = List.map (fun x -> tmp fc elt (own fc (expr fc x) x.ty)) es in
  let n = List.length vs in
  let b = fresh st "_sa" in
  let ec = cty st elt in
  line fc "_Alignas(16) char %s_b[sizeof(StnArray) + %d * sizeof(%s)]; StnArray* %s = (StnArray*)%s_b;" b n ec b b;
  line fc "%s->h = (stn_header){ .rc = 1, .flags = %s }; %s->len = %s->cap = %d; %s->ops = %s;" b
    (if st.debug then "0" else "STN_NOCOUNT") b b n b (elem_ops st elt);
  List.iteri (fun i v -> line fc "((%s*)%s->data)[%d] = %s;" ec b i v) vs;
  b

(* The cell of a variable that closures share (section 13.3): a heap block, or a place in this frame
   when none of those closures can outlive the block (section 10.2). The result is the kind its
   release is registered with. *)
and new_cell fc (v : var) cn n init : string =
  if Escape.cell_stays v && stacks_on () then begin
    line fc "%s %s_s; %s* %s = &%s_s; %s->h = (stn_header){ .rc = 1, .flags = %s }; %s->busy = 0; %s->value = %s;" cn n cn n n n
      (if fc.st.debug then "0" else "STN_NOCOUNT") n n init;
    "__stack_cell"
  end
  else begin
    line fc "%s* %s = (%s*)stn_alloc(sizeof(%s)); %s->busy = 0; %s->value = %s;" cn n cn cn n n init;
    "__cell"
  end

and declare_var ?(owned = true) fc (v : var) (init : string) =
  let st = fc.st in
  let n = var_name v in
  let t = ts fc v.vty in
  if v.vcell then begin
    let cn = cell_type st t in
    let kind = new_cell fc v cn n init in
    Hashtbl.replace fc.vars v.vid (VCell (n, t));
    match fc.frames with
    | f :: _ -> f.owned <- (Printf.sprintf "%s" n, TNamed (kind, [ t ])) :: f.owned
    | [] -> ()
  end else begin
    line fc "%s %s = %s;" (cty st t) n init;
    Hashtbl.replace fc.vars v.vid (VDirect n);
    if owned && needs_rc st t then own_in fc n t
  end

(* The immutable array continues to hold these strings for the entire
   binding's lifetime. Reading the element does not need a second owner. *)
and stable_string_source fc (e : texpr) =
  let immutable v =
    match Hashtbl.find_opt fc.vars v.vid with
    (* VPtr: a let that names an element of an array that does not change *)
    | Some (VDirect _ | VPtr _) -> not v.vmut && v.vkind <> VParam MMut
    | _ -> false
  in
  match e.e with
  | XLit (LStr _) -> true
  | XVar v | XIndex ({ e = XVar v; _ }, _) -> immutable v
  | _ -> false

(* Whether this occurrence of v moves it: it is the last one (note_moves), nothing borrows from v
   to the end of its scope, and v is a plain local that owns a value of a type whose release
   ignores what moved_out leaves behind. *)
and moves fc (e : texpr) (v : var) =
  List.memq e !(fc.st.movable)
  && not (Hashtbl.mem fc.st.pinned v.vid)
  && not v.vcell
  && (match Hashtbl.find_opt fc.vars v.vid with
      | Some (VDirect n) -> List.exists (fun (f : frame) -> List.exists (fun (o, _) -> o = n) f.owned) fc.frames
      | _ -> false)
  && movable_type fc.st (ts fc v.vty)

(* A type whose variable can be left holding something its release ignores: a string, an array, a
   map, a set, a boxed value, or a struct or tuple with something counted in it, all of whose
   counted parts are such. *)
and movable_type st (t : ty) : bool =
  let rec part t =
    match repr t with
    | TStr | TArray _ | TNamed (("Map" | "Set" | "Iter" | "Pool"), _) -> true
    | TTuple ts -> List.for_all part ts
    (* a fixed-size array with something counted in it is never left empty: it is copied, and
       both copies released *)
    | TNamed ("FixedArray", _) as t -> not (needs_rc st t)
    | TNamed _ as t when is_struct st t -> List.for_all (fun (_, ft) -> part ft) (struct_fields st t)
    | TNamed _ as t when is_data st t ->
        (* a value of a data type kept in line is left with a tag that no variant has, which its
           release passes over: see moved_out *)
        layout st t = LBoxed || not (needs_rc st t) || List.length (variants st t) < 255
    | t -> not (needs_rc st t) in
  needs_rc st t && part t

(* ---------- uniqueness (section 6.2) ---------- *)

(* the variable whose value [v] reads into, through the variables bound to parts of it *)
and u_root_var (v : var) : var =
  let rec go (v : var) fuel = match Hashtbl.find_opt u_views v.vid with
    | Some r when fuel > 0 && r.vid <> v.vid -> go r (fuel - 1)
    | _ -> v in
  go v 64

and u_known (v : var) = Hashtbl.mem u_vars (u_root_var v).vid && not (Hashtbl.mem u_views v.vid)

(* the variable a place expression starts at *)
and u_base (e : texpr) : var option =
  match e.e with
  | XVar v -> Some v
  | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) | XSlice (b, _, _) -> u_base b
  | _ -> None

(* [v]'s value, or the value it reads into, may now have another holder *)
and u_lose (l : Syntax.loc) (v : var) =
  let r = u_root_var v in
  if Hashtbl.mem u_vars r.vid then begin
    (* A variable declared outside the loop whose code is being written should have lost its
       uniqueness when the loop was read ahead, before any of that code. If it is lost only now,
       code already written for the loop took it to be unique on every turn. The tests run with
       STN_CHECK_UNIQUE set, and the compiler then stops here. *)
    (match Hashtbl.find_opt u_decl_depth r.vid with
     | Some d when d < !u_depth && Sys.getenv_opt "STN_CHECK_UNIQUE" <> None ->
         failwith (Printf.sprintf "uniqueness: '%s' is lost inside a loop that was read ahead without losing it (%s:%d:%d)" r.vname l.file l.line l.col)
     | _ -> ());
    (match Hashtbl.find_opt u_must r.vid with
     | Some name ->
         raise (Syntax.Error ("E0608", l, Printf.sprintf
           "'%s' is declared 'mut %s: unique', and this may leave its value shared, or the compiler cannot tell that it does not; the parameter must be unique whenever the function returns" name name))
     | None -> ());
    Hashtbl.remove u_vars r.vid
  end

and u_scope fc : frame option = List.find_opt (fun (f : frame) -> f.fk <> FStmt) fc.frames

(* [v] now holds a value with no other holder *)
and u_add fc (v : var) =
  Hashtbl.remove u_views v.vid;
  if boxy fc.st (ts fc v.vty) && not v.vcell && not v.vcaptured
     && (match Hashtbl.find_opt fc.vars v.vid with Some (VDirect _) | Some (VPtr _) -> true | _ -> false)
  then begin
    Hashtbl.replace u_vars v.vid ()
  end else Hashtbl.remove u_vars v.vid

(* [v] is declared here, in the scope that is innermost now *)
and u_declare fc (v : var) =
  Hashtbl.remove u_vars v.vid; Hashtbl.remove u_views v.vid;
  Hashtbl.replace u_decl_depth v.vid !u_depth;
  match u_scope fc with Some f -> Hashtbl.replace u_home v.vid f | None -> Hashtbl.remove u_home v.vid

and u_is_fresh fc (e : texpr) =
  let t = ts fc e.ty in
  repr t = TNever || not (boxy fc.st t) || List.memq e !u_fresh

(* the variables a pattern binds *)
and u_pat_vars (p : tpat) : var list =
  match p with
  | TPVar v -> [ v ]
  | TPVariant (_, _, _, ps) | TPStruct (_, _, ps) | TPTuple ps | TPArray (ps, _) -> List.concat_map u_pat_vars ps
  | TPErrType (_, p) -> u_pat_vars p
  | TPWild | TPLit _ -> []

(* whether [e], statements included, names [r] or assigns into it *)
and u_mentions (r : var) (e : texpr) : bool =
  let hit = ref false in
  walk_texpr (fun (x : texpr) -> match x.e with XVar v when v.vid = r.vid -> hit := true | _ -> ())
    (fun (s : tstmt) -> match s.st with SAssign (p, _) when p.root.vid = r.vid -> hit := true | _ -> ())
    e;
  !hit

(* whether the value of [e] will have no other holder, as far as can be told before its code is written *)
and u_gives fc (e : texpr) : bool =
  not (boxy fc.st (ts fc e.ty))
  || (match e.e with
      | XVar v -> u_known v && Hashtbl.mem u_vars v.vid && (moves fc e v || u_will_move fc e v)
      | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.for_all (u_gives fc) es
      | XCall (CBuiltin ("copy@T", _), _, _) -> true
      | XCall (CFn (u, _), _, _) -> u_ret_unique u (Hashtbl.find fc.st.prog.fns u).fsig
      | _ -> false)

(* For a variable that the body of a loop declares, read before the body's code is written: whether
   this occurrence will move it, as far as that is settled before the variable exists. *)
and u_will_move fc (e : texpr) (v : var) : bool =
  Hashtbl.mem u_ahead v.vid
  && List.memq e !(fc.st.movable)
  && not (Hashtbl.mem fc.st.pinned v.vid)
  && not v.vcell
  && movable_type fc.st (ts fc v.vty)

(* which parameters of a function must be handed a unique value: those declared unique, and the
   take parameters of an inplace function that hold a block (rule 1 of section 9.6). A parameter
   passed as a read-only one (section 9.4) needs nothing. *)
and u_needs fc (uname : string) (sg : fsig) (tys : ty list) : bool list =
  let st = fc.st in
  let s = List.combine (List.map fst sg.stparams) tys in
  List.mapi (fun i (m, _, pt, _) ->
      not (Hashtbl.mem st.demoted (uname, i))
      && boxy st (subst s pt)
      && ((try List.nth sg.suniq i with _ -> false) || (m = MTake && List.mem "inplace" sg.smods)
          || (m = MTake && Hashtbl.mem u_inferred_params (uname, i))))
    sg.sparams

(* the parameters among those that are unique only by inference, as (function, position) *)
and u_soft (uname : string) (sg : fsig) : (string * int) option list =
  List.mapi (fun i (m, _, _, _) ->
      if m = MTake && Hashtbl.mem u_inferred_params (uname, i)
         && not ((try List.nth sg.suniq i with _ -> false) || List.mem "inplace" sg.smods)
      then Some (uname, i) else None)
    sg.sparams

(* Reads a statement or an expression before its code is written, and ends the uniqueness of every
   variable that the code may leave with another holder. A variable keeps it only through uses
   that are known to leave nothing behind: reading a value without a block out of it, lending it
   to a function that cannot keep it, writing into it a value that is itself unique, and its last
   use, which hands the value over. With [deep], statements inside blocks are read too: that is
   for a loop, whose body runs again after anything in it has run. Without it they are left to
   be read when their own code is written, by which time the variables declared before them are
   known. [own] says whether the value of the expression is kept by what uses it. *)
and u_scan fc ~(deep : bool) ?(stmt : tstmt option) ?(own = true) (top : texpr option) : unit =
  let st = fc.st in
  let deep = ref deep in
  let boxy_t t = boxy st (ts fc t) in
  let writes : (var * Syntax.loc) list ref = ref [] and held : var list ref = ref [] in
  (* Blocks with statements that are left to be read when their code is written, each with what
     was held when it was met. Read on its own later, such a block cannot see what the expression
     around it still holds, or will write once the block has run. *)
  let skipped : (texpr * var list * Syntax.loc) list ref = ref [] in
  (* what is held and still alive where the scan is: not what the condition of an if held, once
     the scan is in its branches *)
  let alive : var list ref = ref [] in
  let view_of (r : var) (p : tpat) =
    List.iter (fun (pv : var) -> if boxy_t pv.vty then begin Hashtbl.remove u_vars pv.vid; Hashtbl.replace u_views pv.vid r end) (u_pat_vars p) in
  let in_loop f = let saved = !deep in deep := true; f (); deep := saved in
  let rec go own (e : texpr) =
    match e.e with
    | XVar v ->
        if boxy_t v.vty then begin
          if own then (if not (moves fc e v || u_will_move fc e v) then u_lose e.l v)
          else (held := v :: !held; alive := v :: !alive)
        end
    | XField (b, _, _) | XTupleGet (b, _) -> if boxy_t e.ty then go own b else plain b
    | XIndex (b, i) -> go false i; if boxy_t e.ty then go own b else plain b
    | XSlice (a, lo, hi) ->
        go false lo; go false hi;
        (* a slice of an array holds its elements too *)
        (match repr (ts fc a.ty) with TArray et when boxy st et -> go true a | _ -> plain a)
    | XLit _ | XNone | XFnRef _ -> ()
    | XFStr es -> List.iter (go false) es
    | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter (go true) es
    | XBin (_, a, b) -> go false a; go false b
    | XNeg a | XNot a | XConv a -> go false a
    | XTry a -> go own a
    | XFail a | XPack a -> go true a
    | XIf (c, a, b) ->
        let before = !alive in
        go false c;
        (* the condition is a Bool by the time a branch runs *)
        let with_cond = !alive in
        alive := before;
        go own a; go own b;
        alive := with_cond @ List.filter (fun v -> not (List.memq v before)) !alive
    (* outside a loop, a block with statements is read when its code is written: its value is
       read then, once the variables the statements declare are known *)
    | XBlock (ss, v) ->
        if !deep then (List.iter gs ss; go own v)
        else if ss = [] then go own v
        else skipped := (e, !alive, e.l) :: !skipped
    | XMatch (s, arms) ->
        let handed = match s.e with XVar v -> moves fc s v || u_will_move fc s v | _ -> false in
        if not handed then begin
          go false s;
          match u_base s with
          | Some r when boxy_t s.ty ->
              (* the match holds the value for as long as it runs, and its arms read it in place *)
              if List.exists (fun (a : tarm) -> u_mentions r a.body || (match a.guard with Some g -> u_mentions r g | None -> false)) arms
              then u_lose s.l r;
              List.iter (fun (a : tarm) -> view_of r a.pat) arms
          | _ -> ()
        end;
        List.iter (fun (a : tarm) -> Option.iter (go false) a.guard; go own a.body) arms
    | XLambda lam -> iter_vars (fun v -> u_lose e.l v) lam.lbody
    | XComp (b, cs) ->
        in_loop (fun () ->
            List.iter (fun cp ->
                iter cp.csrc cp.cvar [ b ];
                Option.iter (go false) cp.ccond) cs;
            go true b)
    | XCall (cl, args, _) -> call e cl args
  (* read for a value without a block: nothing of the variable is kept *)
  and plain (b : texpr) =
    match b.e with
    | XVar _ -> ()
    | XField (x, _, _) | XTupleGet (x, _) -> plain x
    | XIndex (x, i) -> go false i; plain x
    | _ -> go false b
  and iter (src : titer) (p : tpat) (bodies : texpr list) =
    match src with
    | IRange (a, b) -> go false a; go false b
    | IArray (a, m) ->
        go false a;
        (match u_base a with
         | Some r ->
             let et = match repr (ts fc a.ty) with TArray et -> et | _ -> TUnit in
             if boxy st et then view_of r p;
             if m = MMut then begin
               writes := (r, a.l) :: !writes;
               if boxy st et then u_lose a.l r
             end;
             (* the loop holds the array for as long as it runs *)
             if List.exists (u_mentions r) bodies then u_lose a.l r
         | None -> ())
  and call (e : texpr) cl (args : targ list) =
    let result_boxy = boxy_t e.ty in
    let code = List.exists (fun (a : targ) -> has_code st (ts fc a.a.ty)) args in
    let boxy_args = List.filter (fun (a : targ) -> boxy_t a.a.ty) args in
    let mut_place (a : targ) keeps =
      (match a.a.e with
       | XVar _ -> ()
       | _ -> let rec idx (x : texpr) = match x.e with
                | XIndex (b, i) -> go false i; idx b
                | XField (b, _, _) | XTupleGet (b, _) -> idx b
                | XCall _ -> go true x
                | _ -> () in
              idx a.a);
      match u_base a.a with
      | Some r -> writes := (r, a.a.l) :: !writes; if not keeps then u_lose a.a.l r
      | None -> () in
    let by_sig (uname : string) (sg : fsig) =
      let mode i m = if Hashtbl.mem st.demoted (uname, i) then MBorrow else m in
      let uniq i = try List.nth sg.suniq i with _ -> false in
      (* a result that holds a closure or an `any` value can hold whatever the function was given *)
      let safe = (not (sig_can_fail sg)) && (not code) && sg.slend = None && ((not result_boxy) || u_ret_unique uname sg)
                 && not (has_code st (ts fc e.ty)) in
      let modes = List.mapi (fun i (m, _, _, _) -> mode i m) sg.sparams in
      let all_mut_unique = List.for_all2 (fun i m -> m <> MMut || uniq i) (List.init (List.length modes) Fun.id) modes in
      let any_mut = List.mem MMut modes in
      if List.length modes <> List.length args then List.iter (fun (a : targ) -> go true a.a) args
      else
        List.iteri (fun i (a : targ) ->
            match List.nth modes i with
            | MTake -> go true a.a
            | MBorrow ->
                if not (boxy_t a.a.ty) then go false a.a
                else if safe && ((not any_mut) || all_mut_unique) then go false a.a
                else go true a.a
            | MMut ->
                let alone = List.for_all (fun (b : targ) -> b == a) boxy_args in
                (* a parameter declared unique is unique whenever its function returns, however it does *)
                mut_place a ((not (boxy_t a.a.ty)) || uniq i || (safe && flat st (ts fc a.a.ty) && alone)))
          args in
    match cl with
    | CClosure f ->
        go false f;
        List.iter (fun (a : targ) -> if a.amode = MMut then mut_place a (not (boxy_t a.a.ty)) else go true a.a) args
    | CFn (u, _) -> by_sig u (Hashtbl.find st.prog.fns u).fsig
    | CTrait (tr, ta, m, self, _) ->
        let self = ts fc self and ta = List.map (ts fc) ta in
        (match repr self with
         | TAny _ -> List.iter (fun (a : targ) -> if a.amode = MMut then mut_place a (not (boxy_t a.a.ty)) else go true a.a) args
         | _ ->
             match Typecheck.impl_method_in (Typecheck.rtab_of_prog st.prog) tr ta m self with
             | Some (f, _) -> by_sig f (Hashtbl.find st.prog.fns f).fsig
             | None ->
                 (* a trait of the prelude on a type without an impl of the program's: it compares,
                    hashes or shows, and keeps nothing *)
                 List.iter (fun (a : targ) -> if a.amode = MMut then mut_place a (not (boxy_t a.a.ty)) else go result_boxy a.a) args)
    | CBuiltin (name, _) ->
        let muts = List.filter (fun (a : targ) -> a.amode = MMut) args in
        if String.length name > 4 && String.sub name 0 4 = "len@" then List.iter (fun (a : targ) -> plain a.a) args
        else if muts = [] then
          (* what a built-in function is lent it can only hand back in its result *)
          List.iter (fun (a : targ) -> go (result_boxy && name <> "copy@T") a.a) args
        else begin
          let others = List.filter (fun (a : targ) -> a.amode <> MMut) args in
          (* what is put into a collection must itself be unique for the collection to stay so *)
          let given = List.for_all (fun (a : targ) -> u_gives fc a.a) others in
          List.iter (fun (a : targ) -> go true a.a) others;
          List.iter (fun (a : targ) -> mut_place a ((not (boxy_t a.a.ty)) || (given && ((not result_boxy) || name = "pop@Array")))) muts
        end
  and gs (s : tstmt) =
    match s.st with
    | SLet (TPVar v, e) | SVar (v, e) ->
        go true e;
        (* read ahead of its code, a variable the loop declares is unique when what it starts as will be *)
        if !deep && not (Hashtbl.mem fc.vars v.vid) then begin
          Hashtbl.remove u_views v.vid;
          if boxy_t v.vty && (not v.vcell) && (not v.vcaptured) && u_gives fc e
             && not (Hashtbl.mem st.self_sliced v.vid)
          then (Hashtbl.replace u_vars v.vid (); Hashtbl.replace u_ahead v.vid ())
          else Hashtbl.remove u_vars v.vid
        end
    | SLet (_, e) | SReturn e | SAssertFails (_, e) | SLend e | SYield e -> go true e
    | SExpr e | SAssert (e, _) | SCheck e -> go false e
    | SAssign (p, e) ->
        Option.iter (go true) p.via;
        List.iter (function PIndex i -> go false i | _ -> ()) p.path;
        go true e;
        if p.path <> [] || p.via <> None then begin
          writes := (p.root, s.sl) :: !writes;
          (* outside a loop this is settled once the value's code is written *)
          if !deep && boxy_t e.ty && not (u_gives fc e) then u_lose s.sl p.root
        end else if !deep && boxy_t p.root.vty && not (u_gives fc e) then u_lose s.sl p.root
    | SBreak | SContinue -> ()
    | SWhile (c, b) -> in_loop (fun () -> go false c; go false b)
    | SFor (p, it, b) -> in_loop (fun () -> iter it p [ b ]; go false b)
    | SLocalFn (_, lam) -> iter_vars (fun v -> u_lose s.sl v) lam.lbody
  in
  (* Read again until nothing more is lost: in a loop, what one statement is taken to give depends
     on variables that a later statement may end the uniqueness of, for the turns after the first. *)
  let forget () =
    Hashtbl.iter (fun vid () -> Hashtbl.remove u_vars vid) u_ahead; Hashtbl.reset u_ahead in
  let rec settle () =
    forget ();
    let before = Hashtbl.length u_vars in
    writes := []; held := []; skipped := []; alive := [];
    Option.iter gs stmt;
    Option.iter (go own) top;
    (* a write, or a mut argument, in the same statement as something that holds the whole value:
       the holder may still be reading it *)
    List.iter (fun ((w : var), l) ->
        let r = u_root_var w in
        if List.exists (fun (h : var) -> (u_root_var h).vid = r.vid) !held then u_lose l w) !writes;
    List.iter (fun ((b : texpr), (before : var list), l) ->
        List.iter (fun (h : var) -> if u_mentions (u_root_var h) b || u_mentions h b then u_lose l h) before;
        List.iter (fun ((w : var), wl) -> if u_mentions (u_root_var w) b || u_mentions w b then u_lose wl w) !writes) !skipped;
    forget ();
    if Hashtbl.length u_vars < before then settle () in
  settle ()

(* what a moved variable is left holding: an empty string, or a pointer that stn_drop ignores *)
and moved_out st t n =
  match repr t with
  | TStr -> Printf.sprintf "%s = (StnStr){ .w0 = 0, .w1 = 0 };" n
  | TTuple ts ->
      String.concat " " (List.mapi (fun i ft -> if needs_rc st ft then moved_out st ft (Printf.sprintf "%s.f%d" n i) else "") ts)
  | TNamed _ as t when is_struct st t ->
      String.concat " " (List.map (fun (f, ft) -> if needs_rc st ft then moved_out st ft (Printf.sprintf "%s.%s" n (fname f)) else "") (struct_fields st t))
  (* a data type kept in line: no variant has this tag, so the switch that releases it does nothing *)
  | TNamed _ as t when is_data st t && layout st t = LInline -> Printf.sprintf "%s.tag = 255;" n
  | _ -> Printf.sprintf "%s = (%s)(void*)1;" n (cty st t)

(* Finds the occurrences that may move a variable (section 9.2). An occurrence qualifies when it
   is the last of its variable in the order of evaluation, the only one in its statement (an
   earlier one in the same statement may still be borrowed when this one is reached), and not in
   a loop or closure that the variable was declared outside of. Occurrences in other branches of
   an if or a match do not count against it: they are on paths this one is not on, so the last
   occurrence in each branch moves. Variables that a slice, an alias,
   a match or a loop borrows from are pinned: they keep their value to the end of their scope. *)
and note_moves st (owned_params : var list) (body : texpr) =
  let next = ref 0 in
  let fresh () = incr next; !next in
  let occs : (int, (texpr option * int * int * (int * int) list) list) Hashtbl.t = Hashtbl.create 32 in
  (* the branches the code being walked is inside: each an if or a match, and which arm of it *)
  let path : (int * int) list ref = ref [] in
  let in_arm id arm f = let saved = !path in path := (id, arm) :: saved; f (); path := saved in
  let apart p q = List.exists (fun (id, a) -> List.exists (fun (id', a') -> id = id' && a <> a') q) p in
  let decl : (int, int) Hashtbl.t = Hashtbl.create 32 in
  (* statements that assign a whole variable, `x = e`, with no break or continue inside e *)
  let kills : (int * int, int) Hashtbl.t = Hashtbl.create 16 in
  (* return statements: nothing that follows one in the text runs after it *)
  let returns : (int, int) Hashtbl.t = Hashtbl.create 8 in
  let jumps = ref 0 in
  let use (v : var) node stmt ctx =
    Hashtbl.replace occs v.vid ((node, stmt, ctx, !path) :: (try Hashtbl.find occs v.vid with Not_found -> [])) in
  let rec root (e : texpr) =
    match e.e with
    | XVar v -> Some v
    | XField (b, _, _) | XTupleGet (b, _) | XIndex (b, _) | XSlice (b, _, _) -> root b
    | _ -> None in
  let pin e = match root e with Some v -> Hashtbl.replace st.pinned v.vid () | None -> () in
  let rec we stmt ctx (e : texpr) =
    let w = we stmt ctx in
    match e.e with
    | XVar v -> use v (Some e) stmt ctx
    | XLit _ | XNone | XFnRef _ -> ()
    | XFStr es | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter w es
    | XCall (cl, args, _) -> (match cl with CClosure f -> w f | _ -> ()); List.iter (fun a -> w a.a) args
    | XField (b, _, _) | XTupleGet (b, _) | XNeg b | XNot b | XTry b | XConv b | XFail b | XPack b -> w b
    | XIndex (a, b) | XBin (_, a, b) -> w a; w b
    | XSlice (a, b, c) -> pin a; w a; w b; w c
    | XIf (a, b, c) -> w a; let id = fresh () in in_arm id 0 (fun () -> w b); in_arm id 1 (fun () -> w c)
    | XBlock (ss, v) -> List.iter (ws ctx) ss; we (fresh ()) ctx v
    | XMatch (s, arms) ->
        (* the match holds a reference of its own, so its arms borrow from that, not from s;
           the variables an arm takes a value apart into may be owned (see match_) *)
        w s;
        let rec bound = function
          | TPVar v -> Hashtbl.replace decl v.vid ctx
          | TPVariant (_, _, _, ps) | TPStruct (_, _, ps) | TPTuple ps | TPArray (ps, _) -> List.iter bound ps
          | TPErrType (_, p) -> bound p
          | TPWild | TPLit _ -> () in
        let id = fresh () in
        (* a guard runs on the way to the arms after it too *)
        List.iteri (fun i a -> bound a.pat; Option.iter w a.guard; in_arm id i (fun () -> w a.body)) arms
    | XLambda lam -> we stmt (fresh ()) lam.lbody
    | XComp (b, cs) ->
        let inner = fresh () in
        List.iter (fun cp ->
            (match cp.csrc with IRange (a, b) -> we stmt inner a; we stmt inner b | IArray (a, _) -> pin a; we stmt inner a);
            Option.iter (we stmt inner) cp.ccond) cs;
        we stmt inner b
  and ws ctx (s : tstmt) =
    let stmt = fresh () in
    let w = we stmt ctx in
    match s.st with
    | SLet (p, e) ->
        (* a let can only borrow from a binding that cannot change *)
        (match root e with Some r when not r.vmut -> pin e | _ -> ());
        w e;
        (match p with TPVar v -> Hashtbl.replace decl v.vid ctx | _ -> ())
    | SVar (v, e) ->
        (* only a variable kept as a view borrows from what it starts as *)
        if Hashtbl.mem st.self_sliced v.vid then pin e;
        w e;
        Hashtbl.replace decl v.vid ctx
    | SReturn e -> Hashtbl.replace returns stmt ctx; w e
    | SExpr e | SAssert (e, _) | SAssertFails (_, e) | SCheck e -> w e
    | SLend e -> pin e; w e
    | SYield e -> w e
    | SAssign (p, e) ->
        Option.iter w p.via;
        List.iter (function PIndex i -> w i | _ -> ()) p.path;
        let before = !jumps in
        w e;
        (* a write into the variable uses it; a write of the whole variable does not *)
        if p.path <> [] || p.via <> None then use p.root None stmt ctx
        else if !jumps = before then Hashtbl.replace kills (p.root.vid, stmt) ctx
    | SBreak | SContinue -> incr jumps
    | SWhile (c, b) -> let inner = fresh () in we stmt inner c; we stmt inner b
    | SFor (_, it, b) ->
        (match it with IRange (a, b) -> w a; w b | IArray (a, _) -> pin a; w a);
        we stmt (fresh ()) b
    | SLocalFn (_, lam) -> we stmt (fresh ()) lam.lbody
  in
  List.iter (fun (v : var) -> Hashtbl.replace decl v.vid 0) owned_params;
  we (fresh ()) 0 body;
  Hashtbl.iter (fun vid ctx ->
      let all = try Hashtbl.find occs vid with Not_found -> [] in
      (* latest first: an occurrence moves when every later one, and every other one of its
         statement, is in another branch *)
      let rec go later = function
        | [] -> ()
        | ((node, stmt, c, p) as o) :: earlier ->
            (match node with
             | Some node when c = ctx
                              && List.for_all (fun (_, _, _, q) -> apart p q) later
                              && List.for_all (fun (_, s, _, q) -> s <> stmt || apart p q) earlier ->
                 st.movable := node :: !(st.movable)
             (* in what a return statement returns: the function ends there, in a loop too, so only
                the statement's own other occurrences count against it. The occurrence must run
                once when the statement does: not in a comprehension or a closure inside it. *)
             | Some node when Hashtbl.find_opt returns stmt = Some c
                              && List.for_all (fun (_, s, _, q) -> s <> stmt || apart p q) later
                              && List.for_all (fun (_, s, _, q) -> s <> stmt || apart p q) earlier ->
                 st.movable := node :: !(st.movable)
             | _ -> ());
            go (o :: later) earlier in
      go [] all) decl;
  (* `x = f(take x)`: the one occurrence of x in a statement that then assigns x. Nothing can read
     x between the two, so it moves wherever the statement is, in a loop too, and whatever follows. *)
  Hashtbl.iter (fun (vid, stmt) ctx ->
      match List.filter (fun (_, s, _, _) -> s = stmt) (try Hashtbl.find occs vid with Not_found -> []) with
      | [ (Some node, _, c, _) ] when c = ctx && not (List.memq node !(st.movable)) -> st.movable := node :: !(st.movable)
      | _ -> ()) kills

(* The variables of a body whose every assignment is a slice of themselves, `v = v[a..b]` with
   bounds that write nothing, and which are never passed as mut: candidates to be kept as views. *)
and note_self_sliced st (body : texpr) =
  let sliced = Hashtbl.create 8 and spoiled = Hashtbl.create 8 in
  walk_texpr
    (fun (x : texpr) -> match x.e with
       | XCall (_, args, _) ->
           List.iter (fun a -> if a.amode = MMut then iter_vars (fun v -> Hashtbl.replace spoiled v.vid ()) a.a) args
       | _ -> ())
    (fun (s : tstmt) -> match s.st with
       | SAssign ({ via = None; path = []; root; _ }, { e = XSlice ({ e = XVar src; _ }, lo, hi); _ })
         when src.vid = root.vid && writes_nothing lo && writes_nothing hi -> Hashtbl.replace sliced root.vid ()
       | SAssign (p, _) -> Hashtbl.replace spoiled p.root.vid ()
       | SFor (_, IArray (a, MMut), _) -> iter_vars (fun v -> Hashtbl.replace spoiled v.vid ()) a
       | _ -> ())
    body;
  Hashtbl.iter (fun vid () -> if not (Hashtbl.mem spoiled vid) then Hashtbl.replace st.self_sliced vid ()) sliced

(* A string that a view may point into: a binding that cannot change and lives to the end of its
   scope, or a variable that is itself kept as a view of one. *)
and view_source fc (e : texpr) =
  stable_string_source fc e
  || (match e.e with
      | XVar v -> Hashtbl.mem fc.st.view_vars v.vid
      | _ -> false)

(* A let or var of a slice of such a string keeps the view. *)
and binds_view fc (v : var) (e : texpr) =
  match repr (ts fc e.ty), e.e with
  (* bounds that may assign make the slice a copy of a held string, not a view (see XSlice) *)
  | TStr, XSlice (a, lo, hi) when not v.vcell -> view_source fc a && writes_nothing lo && writes_nothing hi
  | _ -> false

(* A let that only names a binding that cannot change, or a field or element of one, borrows it
   (section 9.1): the binding it names is pinned, so it keeps the value alive to the end of a
   scope that encloses this one, and the let neither counts nor releases it. A use that consumes
   the let duplicates it then, as for any borrowed variable. *)
and borrows_stable fc (v : var) (e : texpr) =
  not v.vcell && not v.vcaptured && rc fc e.ty && stable_place fc e

(* a binding that cannot change, or a field or element of one: what it names stays where it is,
   alive, to the end of the binding's scope *)
and stable_place fc (e : texpr) =
  let immutable (w : var) =
    match Hashtbl.find_opt fc.vars w.vid with
    | Some (VDirect _ | VPtr _) -> not w.vmut && w.vkind <> VParam MMut && not w.vcell
    | _ -> false in
  let rec stable (x : texpr) =
    match x.e with
    | XVar w -> immutable w
    | XField (b, _, _) | XTupleGet (b, _) -> stable b
    | XIndex (a, i) -> stable a && writes_nothing i
    | _ -> false in
  stable e

and borrows_array_string fc (v : var) (e : texpr) =
  match repr (ts fc e.ty), e.e with
  | TStr, XIndex _ when not v.vmut && not v.vcell -> stable_string_source fc e
  | _ -> false

(* A pure Boolean count is monotone. Its per-element additions can be
   replaced by one checked add, with the original overflow location. *)
and array_reduction fc p src body =
  let target lhs place =
    place.via = None && place.path = [] && lhs.vid = place.root.vid && not lhs.vcell
    && (match repr (ts fc lhs.vty) with TInt (IInt | I64) -> true | _ -> false)
  in
  match p, src, body.e with
  | TPVar bit, IArray (array, MBorrow),
    XBlock ([ { st = SExpr { e = XIf ({ e = XVar tested; _ }, yes, { e = XLit LUnit; _ }); _ }; _ } ],
             { e = XLit LUnit; _ }) when bit.vid = tested.vid ->
      (match repr (ts fc array.ty), yes.e with
       | TArray TBool,
         XBlock ([ { st = SAssign (place, ({ e = XBin (Add, { e = XVar lhs; _ }, { e = XLit (LInt "1"); _ }); _ } as add)); _ } ],
                  { e = XLit LUnit; _ })
         when target lhs place -> Some (`Count, lhs, array, add.l)
       | _ -> None)
  | TPVar item, IArray (array, MBorrow),
    XBlock ([ { st = SAssign (place,
               ({ e = XBin (Add, { e = XVar lhs; _ }, { e = XVar element; _ }); _ } as add)); _ } ],
             { e = XLit LUnit; _ })
    when item.vid = element.vid && target lhs place
         && (match repr (ts fc array.ty) with TArray (TInt (IInt | I64)) -> true | _ -> false) ->
      Some (`Sum, lhs, array, add.l)
  | _ -> None

(* a yielding function that can be run through as a plain one: no mut parameter, not a cell *)
and each_callee st (u : string) : bool =
  match Hashtbl.find_opt st.prog.fns u with
  | Some tf -> List.mem "yield" tf.fsig.smods && List.for_all (fun (m, _, _, _) -> m <> MMut) tf.fsig.sparams
               && List.for_all (fun (v : var) -> not v.vcell) tf.fparams
  | None -> false

(* the copy of a builder that makes its result in the caller's region *)
and region_instance st (u : string) : string =
  let cname = inst_name u [] ^ "__in" in
  if not (Hashtbl.mem st.instances cname) then begin
    Hashtbl.replace st.instances cname ();
    Hashtbl.replace region_names cname ();
    Queue.add (cname, u, []) st.queue
  end;
  cname

(* the instance of a yielding function that is run through as a plain function *)
and each_instance st (u : string) (tys : ty list) : string =
  let cname = inst_name u tys ^ "__each" in
  if not (Hashtbl.mem st.instances cname) then begin
    Hashtbl.replace st.instances cname ();
    Hashtbl.replace each_names cname ();
    Queue.add (cname, u, tys) st.queue
  end;
  cname

(* Whether the loop over a call of [u] is written as a call that runs [u] through, its body a
   function of its own. This is for a function that yields from itself, which is neither written
   in place nor cheap as an iterator: every value of an iterator comes up through as many
   functions as the value is deep. The body must be one that can be a function: it does not
   yield, and it returns from the function around it only where that is a plain return. *)
and each_wanted fc (u : string) (tys : ty list) (wb : texpr) : bool =
  let st = fc.st in
  (not (env_on "STN_NO_EACH")) && !inl_ctx = None && each_callee st u
  && (let tys = List.map (ts fc) tys in reaches st (u, tys) (inst_name u tys))
  && (match for_parts wb with
      | Some (_, body) ->
          let yields = ref false and returns = ref false in
          walk_texpr (fun _ -> ()) (fun (s : tstmt) -> match s.st with SYield _ -> yields := true | SReturn _ -> returns := true | _ -> ()) body;
          let plain = !(st.dps) = None && (match !gen_mode with Some g -> g.gbuf != fc.b | None -> true)
                      && (match !each_fn with Some b -> b != fc.b | None -> true) && not (List.exists (fun (b, _) -> b == fc.b) !each_bodies) in
          (not !yields) && ((not !returns) || plain) && fc.lend = None
      | None -> false)

(* the variables of this function that the body of a loop written as a function of its own names,
   each reached through its address: those it reads, those it only assigns to, whole or in part,
   and those its closures capture, in the order first named *)
and each_caught fc (body : texpr) : var list =
  let seen = Hashtbl.create 16 in
  let caught = ref [] in
  let catch (v : var) =
    if Hashtbl.mem fc.vars v.vid && not (Hashtbl.mem seen v.vid) then (Hashtbl.replace seen v.vid (); caught := v :: !caught) in
  walk_texpr (fun (x : texpr) -> match x.e with
      | XVar v -> catch v
      | XLambda lam -> List.iter catch lam.lcaps
      | _ -> ())
    (fun (s : tstmt) -> match s.st with
       | SAssign (p, _) -> catch p.root
       | SLocalFn (_, lam) -> List.iter catch lam.lcaps
       | _ -> ()) body;
  List.rev !caught

and each_loop fc (u : string) (tys : ty list) (args : targ list) (convs : conv list) (p : tpat) (body : texpr) =
  let st = fc.st in
  let tf = Hashtbl.find st.prog.fns u in
  let sub = List.combine (List.map fst tf.fsig.stparams) tys in
  let item_ty = match repr (subst sub tf.fsig.sret) with TNamed ("Iter", t :: _) -> t | _ -> assert false in
  let caught = each_caught fc body in
  let id = fresh st "_each" in
  let rt = ts fc fc.ret in
  let returns = ref false in
  walk_texpr (fun _ -> ()) (fun (s : tstmt) -> match s.st with SReturn _ -> returns := true | _ -> ()) body;
  (* where the body leaves the value of a return from the function around it *)
  let has_ret = !returns && (match repr rt with TUnit | TNever -> false | _ -> true) in
  let fields = List.mapi (fun i (v : var) ->
      let f = Printf.sprintf "f%d" i in
      let t = ts fc v.vty in
      match Hashtbl.find fc.vars v.vid with
      | VDirect n -> (Printf.sprintf "%s* %s;" (cty st t) f, "&" ^ n, VPtr ("_e->" ^ f), v)
      | VPtr n -> (Printf.sprintf "%s* %s;" (cty st t) f, n, VPtr ("_e->" ^ f), v)
      | VCap n -> (Printf.sprintf "%s* %s;" (cty st t) f, "&(" ^ n ^ ")", VPtr ("_e->" ^ f), v)
      | VCell (n, ct_) | VCapCell (n, ct_) -> (Printf.sprintf "%s** %s;" (cell_type st ct_) f, "&(" ^ n ^ ")", VCell ("(*_e->" ^ f ^ ")", ct_), v))
      caught in
  (* among the types, since in a function that yields it may be kept in the frame *)
  pr st.typedefs "struct env%s { %s %s int _unused; };\n" id
    (String.concat " " (List.map (fun (d, _, _, _) -> d) fields)) (if has_ret then cty st rt ^ "* ret;" else "");
  pr st.protos "static uint8_t body%s(void* _envv, void* _itemv, StnError* _err);\n" id;
  (* the body, as a function *)
  let b = Buffer.create 1024 in
  let fb = { fc with b; ind = 1; frames = []; can_fail = true; vars = Hashtbl.create 16; self_struct = None; cached = Hashtbl.create 4;
             natural_max = Hashtbl.create 4; unique_arrays = []; loop_indices = []; checked_ranges = []; unchecked_pops = []; lend = None } in
  List.iter (fun (_, _, bind, (v : var)) -> Hashtbl.replace fb.vars v.vid bind) fields;
  pr b "static uint8_t body%s(void* _envv, void* _itemv, StnError* _err) {\n" id;
  pr b "  struct env%s* _e = (struct env%s*)_envv; (void)_e; (void)_err;\n" id id;
  let saved_ctx = !inl_ctx and saved_skip = !try_skip and saved_bodies = !each_bodies in
  inl_ctx := None; try_skip := []; each_bodies := (b, fc.ret) :: saved_bodies;
  push fb FEach;
  let item = fresh st "_item" in
  line fb "%s %s = *(%s*)_itemv;" (cty st item_ty) item (cty st item_ty);
  if needs_rc st item_ty then own_in fb item item_ty;
  let _, binds = pat_test fb item_ty p item in
  bind_pattern fb binds;
  push fb FScope;
  discard fb body;
  pop fb;
  pop fb;
  line fb "return 0;";
  pr b "}\n\n";
  inl_ctx := saved_ctx; try_skip := saved_skip; each_bodies := saved_bodies;
  Buffer.add_buffer st.funcs b;
  (* the call *)
  let ps = List.mapi (fun i (m, _, t, _) -> ((if Hashtbl.mem st.demoted (u, i) then MBorrow else m), subst sub t)) tf.fsig.sparams in
  let avs = args_c fc ps args in
  let env = fresh st "_env" and ev = fresh st "_ee" and r = fresh st "_er" and rv = fresh st "_rv" in
  if has_ret then line fc "%s %s;" (cty st rt) rv;
  line fc "struct env%s %s = { %s%s 0 };" id env
    (String.concat "" (List.map (fun (_, init, _, _) -> init ^ ", ") fields)) (if has_ret then "&" ^ rv ^ "," else "");
  line fc "StnError %s;" ev;
  line fc "uint8_t %s = %s(%sbody%s, &%s, &%s);" r (each_instance st u tys) (String.concat "" (List.map (fun a -> a ^ ", ") avs)) id env ev;
  line fc "if (__builtin_expect(%s == 1, 0)) {" r;
  fc.ind <- fc.ind + 1;
  apply_convs fc convs ev;
  propagate fc ev;
  fc.ind <- fc.ind - 1;
  line fc "}";
  if !returns then begin
    line fc "if (%s == 3) {" r;
    fc.ind <- fc.ind + 1;
    drop_until fc (fun _ -> false);
    (if fc.can_fail then (if has_ret then line fc "*_out = %s;" rv; line fc "return 0;")
     else if has_ret then line fc "return %s;" rv
     else line fc "return (StnUnit){0};");
    fc.ind <- fc.ind - 1;
    line fc "}"
  end

(* `for x in e: yield x`, which is what `yield from e` stands for: the loop variable, if the loop
   over an Iter that [wb] is the body of does nothing but yield it *)
and hands_on_var (wb : texpr) : var option =
  let rec strip (e : texpr) =
    match e.e with
    | XBlock ([ { st = SExpr x; _ } ], { e = XLit LUnit; _ }) -> strip x
    | XBlock ([], x) -> strip x
    | _ -> e in
  match for_parts wb with
  | Some (TPVar pv, body) -> (
      match (strip body).e with
      | XBlock ([ { st = SYield { e = XVar v; _ }; _ } ], _) when v.vid = pv.vid -> Some pv
      | _ -> None)
  | _ -> None

(* whether a function hands on the values of another iterator anywhere: its resume can then
   answer that it has, which only stn_iter_next understands *)
and hands_on (body : texpr) : bool =
  let found = ref false in
  walk_texpr (fun _ -> ()) (fun (s : tstmt) -> match s.st with
      | SExpr { e = XBlock ([ { st = SVar (iv, _); _ }; { st = SWhile (_, wb); _ } ], _); _ }
        when String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && hands_on_var wb <> None -> found := true
      | _ -> ()) body;
  !found

(* the pattern and the body of the loop that `for p in e: body` over an Iter stands for *)
and for_convs (wb : texpr) : conv list =
  let rec strip (e : texpr) =
    match e.e with
    | XBlock ([ { st = SExpr x; _ } ], { e = XLit LUnit; _ }) -> strip x
    | XBlock ([], x) -> strip x
    | _ -> e in
  match (strip wb).e with
  | XMatch ({ e = XCall (CBuiltin ("next@Iter", _), _, convs); _ }, _) -> convs
  | _ -> []

and for_parts (wb : texpr) : (tpat * texpr) option =
  let rec strip (e : texpr) =
    match e.e with
    | XBlock ([ { st = SExpr x; _ } ], { e = XLit LUnit; _ }) -> strip x
    | XBlock ([], x) -> strip x
    | _ -> e in
  match (strip wb).e with
  | XMatch ({ e = XCall (CBuiltin ("next@Iter", _), _, _); _ }, [ { pat = TPVariant (_, _, 1, [ p ]); guard = None; body }; _ ]) -> Some (p, body)
  | _ -> None

(* What a loop over [src] can be written from: a call of a yielding function with up to three yields
   that is not being written into itself, or a parameter that stands for such a call. None when an
   iterator has to be made. *)
and fuse_plan fc (src : texpr) : [ `Call of string * ty list * targ list | `Lazy of lazy_gen ] option =
  if env_on "STN_NO_FUSE" then None
  else
    match src.e with
    | XVar v -> Option.map (fun g -> `Lazy g) (Hashtbl.find_opt inl_lazy v.vid)
    | XCall (CFn (u, tys), args, []) when fusable_fn fc.st u && not (List.mem u !inl_open) && List.length !inl_open < 8 ->
        Some (`Call (u, List.map (ts fc) tys, args))
    | _ -> None

and fusable_fn st (u : string) : bool =
  match Hashtbl.find_opt st.prog.fns u with
  | Some tf when List.mem "yield" tf.fsig.smods ->
      let yields = ref 0 in
      walk_texpr (fun _ -> ()) (fun (s : tstmt) -> match s.st with SYield _ -> incr yields | _ -> ()) tf.fbody;
      (* the body of the loop is written once at each yield: a few, so that code does not multiply *)
      !yields >= 1 && !yields <= 3 && List.for_all (fun (m, _, _, _) -> m <> MMut) tf.fsig.sparams
  | _ -> false

(* The arguments of a call that will be written in place, evaluated here, in their order: a
   value, a closure with the name of its code, or, for an Iter parameter that the function loops
   over once, as a statement of its body, and names nowhere else, a call to be written in place
   in its turn. *)
and fuse_args fc (u : string) (args : targ list) : lazy_arg list =
  let tf = Hashtbl.find fc.st.prog.fns u in
  List.map2 (fun (pv : var) (a : targ) ->
      let only_looped_over () =
        let uses = ref 0 in
        walk_texpr (fun (x : texpr) -> match x.e with XVar v when v.vid = pv.vid -> incr uses | _ -> ()) (fun _ -> ()) tf.fbody;
        let is_loop (s : tstmt) = match s.st with
          | SExpr { e = XBlock ([ { st = SVar (iv, { e = XVar v; _ }); _ }; { st = SWhile (_, wb); _ } ], _); _ } ->
              v.vid = pv.vid && String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && for_parts wb <> None
          | _ -> false in
        let rec top (e : texpr) = match e.e with
          | XBlock (ss, v) -> List.exists is_loop ss || top v
          | _ -> false in
        !uses = 1 && top tf.fbody in
      let t = ts fc a.a.ty in
      match a.a.e with
      | XCall (CFn (u2, tys2), args2, []) when not (env_on "STN_NO_FUSE") && fusable_fn fc.st u2 && not (List.mem u2 (u :: !inl_open @ !fuse_pending)) && only_looped_over () ->
          fuse_pending := u2 :: !fuse_pending;
          LGen { lu = u2; ltys = List.map (ts fc) tys2; largs = fuse_args fc u2 args2 }
      (* each value is kept by this statement as soon as it is made: an argument after it that
         fails leaves it to be released as any other. The loop takes it over below. *)
      | XLambda _ ->
          let c = tmp fc a.a.ty (own fc (expr fc a.a) a.a.ty) in
          let code = !last_closure in
          if rc fc a.a.ty then own_in fc c a.a.ty;
          LCode (c, code, t)
      | _ ->
          let c = tmp fc a.a.ty (own fc (expr fc a.a) a.a.ty) in
          if rc fc a.a.ty then own_in fc c a.a.ty;
          LVal (c, t))
    tf.fparams args

(* [held]: the values of the arguments are owned by the loop this one is written inside of, which
   releases them whether or not this point is reached; this function takes over those that can be
   moved and counts the others once more *)
and fuse_loop ?(held = false) ?(convs = []) fc (g : lazy_gen) (p : tpat) (body : texpr) =
  let st = fc.st in
  let tf = Hashtbl.find st.prog.fns g.lu in
  let id = fresh st "_brk" in
  let saved_ctx = !inl_ctx and saved_stack = !inl_stack in
  line fc "{";
  fc.ind <- fc.ind + 1;
  push fc (FGen id);
  (* the function's own types are read with its own type arguments *)
  let fg = { fc with sub = List.combine (List.map fst tf.fsig.stparams) g.ltys } in
  let pass (a : fc) (b : fc) =
    b.frames <- a.frames; b.ind <- a.ind; b.unique_arrays <- a.unique_arrays; b.loop_indices <- a.loop_indices;
    b.checked_ranges <- a.checked_ranges; b.unchecked_pops <- a.unchecked_pops in
  let owned = ref [] in
  (* what the statement kept while the arguments were evaluated is now the parameter's *)
  let bind (pv : var) c t =
    if not held then (disown fc c; declare_var fg pv c)
    else if movable_type st t then (declare_var fg pv c; line fg "%s" (moved_out st t c))
    else declare_var fg pv (if needs_rc st t then dup_expr st t c else c);
    owned := pv :: !owned in
  (* what the calls inside this one were given stays the statement's, which releases it when the
     loop is over, whether or not the call it was for was reached *)
  List.iter2 (fun (pv : var) (a : lazy_arg) ->
      match a with
      | LGen lg -> Hashtbl.replace inl_lazy pv.vid lg
      | LVal (c, t) -> bind pv c t
      | LCode (c, code, t) -> bind pv c t; if not pv.vcell then Hashtbl.replace known_code pv.vid code)
    tf.fparams g.largs;
  note_moves st !owned tf.fbody;
  let item_ty = match repr tf.fsig.sret with TNamed ("Iter", t :: _) -> t | _ -> assert false in
  let catch = ref None in
  inl_stack := g.lu :: saved_stack;
  let saved_open = !inl_open in
  Ranges.ensure st.prog tf;
  inl_open := g.lu :: saved_open;
  inl_ctx := Some { ibrk = id; ibody = body; iouter = saved_ctx; iyield = (fun (e : texpr) ->
      (* at the yield: the value, bound as the loop binds it, and the body of the loop *)
      let cur = fg in
      let x = expr cur e in
      let item = tmp cur item_ty (own cur x e.ty) in
      let cont = fresh st "_cont" in
      line cur "{";
      cur.ind <- cur.ind + 1;
      push cur (FInl (id, cont));
      if rc cur item_ty then own_in cur item item_ty;
      pass cur fc;
      let _, binds = pat_test fc (ts cur item_ty) p item in
      bind_pattern fc binds;
      let here_ctx = !inl_ctx and here_stack = !inl_stack and here_skip = !try_skip in
      inl_ctx := saved_ctx; inl_stack := saved_stack;
      (match !catch with Some l -> try_skip := l :: here_skip | None -> ());
      push fc FScope;
      discard fc body;
      pop fc;
      inl_ctx := here_ctx; inl_stack := here_stack; try_skip := here_skip;
      line fc "%s:;" cont;
      pop fc;
      fc.ind <- fc.ind - 1;
      line fc "}";
      pass fc cur) };
  pass fc fg;
  (* What the function fails with is the failure of asking it for a value: it is caught here,
     turned into what the loop's function can fail with as the call of next would have turned
     it, and passed on from where the loop stands. *)
  let may_fail = tf.fsig.seff.errs <> [] || List.exists (fun (_, _, t, _) -> is_poly_param t) tf.fsig.sparams in
  let fail_lbl = fresh st "_fail" and fail_ev = fresh st "_fe" in
  if may_fail then begin
    line fg "StnError %s;" fail_ev;
    push fg (FTry (fail_lbl, fail_ev))
  end;
  catch := (if may_fail then Some fail_lbl else None);
  push fg FScope;
  discard fg tf.fbody;
  pop fg;
  if may_fail then pop fg;
  pass fg fc;
  inl_ctx := saved_ctx; inl_stack := saved_stack; inl_open := saved_open;
  if may_fail then begin
    line fc "if (0) {";
    fc.ind <- fc.ind + 1;
    line fc "%s:;" fail_lbl;
    apply_convs fc convs fail_ev;
    propagate fc fail_ev;
    fc.ind <- fc.ind - 1;
    line fc "}"
  end;
  List.iter2 (fun (pv : var) (a : lazy_arg) -> match a with LGen _ -> Hashtbl.remove inl_lazy pv.vid | LCode _ -> Hashtbl.remove known_code pv.vid | LVal _ -> ()) tf.fparams g.largs;
  line fc "%s:;" id;
  pop fc;
  fc.ind <- fc.ind - 1;
  line fc "}"

and stmt fc (s : tstmt) =
  stmt_loc := Some s.sl;
  (match s.st with
   | SVar (v, { e = XCall (CFn (u, tys), _, _); _ })
     when String.length v.vname > 7 && String.sub v.vname 0 7 = "__iter_"
          && (match Hashtbl.find_opt fc.st.prog.fns u with Some f -> List.mem "yield" f.fsig.smods && not (hands_on f.fbody) | None -> false) ->
       Hashtbl.replace gen_known v.vid (inst_name u (List.map (ts fc) tys) ^ "_step")
   | SVar (v, { e = XVar p; _ }) when Hashtbl.mem known_producer p.vid ->
       Hashtbl.replace known_producer v.vid (Hashtbl.find known_producer p.vid)
   (* a name that is never assigned again keeps the bound of what it was given *)
   | SLet (TPVar v, init) when not v.vmut && not v.vcell ->
       Option.iter (Hashtbl.replace fc.natural_max v.vid) (natural_value fc init);
       (match init.e with
        | XCall (CBuiltin ("len@Array", _), [ { a = { e = XVar arr; _ }; _ } ], _) when fixed_array arr ->
            Hashtbl.replace len_names v.vid arr.vid
        | _ -> ())
   | _ -> ());
  last_instance := "";
  let saved = !(fc.st.cur) in
  (match s.st with
   | SLet (p, _) -> List.iter (fun (v : var) -> Hashtbl.remove u_vars v.vid; Hashtbl.remove u_views v.vid) (u_pat_vars p)
   | SVar (v, _) | SLocalFn (v, _) -> Hashtbl.remove u_vars v.vid; Hashtbl.remove u_views v.vid
   | _ -> ());
  u_scan fc ~deep:false ~stmt:s None;
  let looping = (match s.st with SWhile _ | SFor _ -> true | _ -> false) in
  if looping then incr u_depth;
  stmt_at fc s;
  if looping then decr u_depth;
  (* the iterator may be of an instance written for the closures it was given (see spec_instance) *)
  (match s.st with
   | SVar (v, { e = XCall (CFn _, _, _); _ }) when Hashtbl.mem gen_known v.vid && !last_instance <> "" ->
       Hashtbl.replace gen_known v.vid (!last_instance ^ "_step")
   | _ -> ());
  (* what follows the statement is not the statement's: releases at the end of a block, say *)
  note fc saved

and stmt_at fc (s : tstmt) =
  (* a value given to a name that holds data built here: what of it is built on the value stack *)
  let spine = match s.st with
    | (SLet (TPVar v, e) | SVar (v, e)) when Escape.built_here v && vs_on () -> Some e
    | SAssign (p, e) when p.path = [] && p.via = None && Escape.built_here p.root && vs_on () -> Some e
    | _ -> None in
  match spine with
  | None ->
      (* a statement inside such a value, in a block of it, is not part of what is built there *)
      if not !spine_ok then stmt_body fc s
      else begin
        spine_ok := false;
        Fun.protect ~finally:(fun () -> spine_ok := true) (fun () -> stmt_body fc s)
      end
  | Some e ->
      let nodes = !spine_nodes and ok = !spine_ok in
      spine_nodes := Escape.spine_nodes e; spine_ok := true;
      Fun.protect ~finally:(fun () -> spine_nodes := nodes; spine_ok := ok) (fun () -> stmt_body fc s)

and stmt_body fc (s : tstmt) =
  let st = fc.st in
  note fc (s.sl, "this statement");
  push fc FStmt;
  (match s.st with SVar (v, _) -> Hashtbl.remove vs_grown v.vid | _ -> ());
  (match s.st with
   | SVar (v, ({ e = XArray []; _ } as e)) when Escape.array_grows v && vs_on () ->
       (* an array that grows on the value stack: the end of its scope takes it back whole, and
          a debug build checks there that nothing kept it *)
       let elt = match repr (ts fc e.ty) with TArray et -> et | _ -> assert false in
       let m = fresh st "_vm" in
       line fc "stn_vmark %s = stn_vs_mark();" m;
       own_around fc m (TNamed ("__vs_mark", []));
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var ~owned:false fc v (Printf.sprintf "stn_vs_array_new(%s, 8)" (elem_ops st elt));
       Hashtbl.replace vs_grown v.vid ();
       (* named apart from the variable, so that no use of it is taken for a move *)
       own_in fc (Printf.sprintf "(%s)" (var_name v)) (TNamed ("__grown_array", [ elt ]));
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, ({ e = XArray es; _ } as e)) when Escape.array_stays v && stacks_on () ->
       (* an array that stays is built in the frame of its block (section 10.2) *)
       let elt = match repr (ts fc e.ty) with TArray et -> et | _ -> assert false in
       let a = stack_array_of fc elt es in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       own_in fc a (TNamed ("__stack_array", [ elt ]));
       declare_var ~owned:false fc v a;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, ({ e = XComp (body, comps); _ } as e)) when Escape.array_stays v && vs_on () ->
       (* a comprehension that stays is built on the value stack, which the end of the scope
          takes back to the mark *)
       let elt = match repr (ts fc e.ty) with TArray et -> et | _ -> assert false in
       let m = fresh st "_vm" in
       line fc "stn_vmark %s = stn_vs_mark();" m;
       own_around fc m (TNamed ("__vs_mark", []));
       let a = comprehension fc (ts fc e.ty) body comps ~region:true in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       own_in fc a (TNamed ("__stack_array", [ elt ]));
       declare_var ~owned:false fc v a;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, ({ e = XCall _; _ } as e)) when Escape.region_let v && vs_on () ->
       (* the result of a builder that stays is made in a region of the value stack, by the copy
          of the builder that allocates there; the end of the scope takes the region back *)
       let m = fresh st "_vm" in
       line fc "stn_vmark %s = stn_vs_mark();" m;
       own_around fc m (TNamed ("__vs_mark", []));
       region_next := Some e; region_taken := false;
       let x = Fun.protect ~finally:(fun () -> region_next := None) (fun () -> expr fc e) in
       let taken = !region_taken in
       let c = tmp fc e.ty (if taken then x.c else own fc x e.ty) in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       (* a call written some other way made its result on the heap, and it is owned as usual *)
       if taken then declare_var ~owned:false fc v c else declare_var fc v c;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | (SLet (TPVar v, e) | SVar (v, e)) when Escape.built_here v && vs_on () ->
       (* data the function builds itself, bound to a name that stays: every cell of it, and of
          each value a var is given after, is made on the value stack above this mark, which the
          end of the scope takes back whole (section 10.4) *)
       let m = fresh st "_vm" in
       line fc "stn_vmark %s = stn_vs_mark();" m;
       own_around fc m (TNamed ("__vs_mark", []));
       let x = expr fc e in
       let c = tmp fc e.ty (own fc x e.ty) in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var ~owned:false fc v c;
       u_declare fc v;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, ({ e = (XFStr _ | XBin (Add, _, _)) as x; _ } as e)) when Escape.string_stays v && vs_on () ->
       (* a string that stays is joined on the value stack, as a view: the end of the scope takes
          the space back, and a copy that is kept owns its own bytes *)
       let ps = match x with XFStr ps -> ps | XBin (_, a, b) -> [ a; b ] | _ -> assert false in
       let m = fresh st "_vm" in
       line fc "stn_vmark %s = stn_vs_mark();" m;
       own_around fc m (TNamed ("__vs_mark", []));
       let parts = fstr_parts fc ps in
       let c = tmp fc e.ty (Printf.sprintf "stn_vs_str_concat_n(%d, (StnStr[]){ %s })" (List.length parts) (String.concat ", " parts)) in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var ~owned:false fc v c;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, e) when borrows_array_string fc v e ->
       let c = (expr fc e).c in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       (* the element of an array that does not change is named where it is, not copied: a Str is
          read by address, and a copy would be stored to the stack only to be read back *)
       (match sref fc c with
        | addr when addr = "&" ^ c ->
            let n = var_name v in
            line fc "StnStr const* %s = %s;" n addr;
            Hashtbl.replace fc.vars v.vid (VPtr n)
        | _ -> declare_var ~owned:false fc v (tmp fc e.ty c));
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, e) when borrows_stable fc v e && not (borrows_array_string fc v e) ->
       let x = expr fc e in
       let init = tmp fc e.ty (if x.owned then x.c else x.c) in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var ~owned:x.owned fc v init;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, e) when binds_view fc v e ->
       (* the view is the variable: it is not counted, and it cannot outlive what it views *)
       let c = (expr fc e).c in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var ~owned:false fc v c;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SVar (v, e) when Hashtbl.mem st.self_sliced v.vid && not v.vcell && repr (ts fc v.vty) = TStr ->
       (* a variable whose only assignments are slices of itself (`rest = rest[k..]`) is kept as a
          view, which each of them moves along. It views a string that outlives it: the binding it
          starts from when that cannot change, otherwise a value held here, beside it, to the end
          of its scope. *)
       let x = expr fc e in
       let borrowed = (not x.owned) && (view_source fc e || binds_view fc v e || (match e.e with XLit _ -> true | _ -> false)) in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       let from =
         if borrowed then tmp fc e.ty x.c
         else begin
           let held = tmp fc e.ty (own fc x e.ty) in
           own_in fc held e.ty;   (* in the enclosing scope, where the variable is *)
           held
         end in
       emit_drops fc f;
       declare_var ~owned:false fc v (Printf.sprintf "stn_str_as_view(%s)" from);
       Hashtbl.replace st.view_vars v.vid ();
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (TPVar v, { e = XLambda lam; _ }) when Escape.named_stays v && not v.vcell && stacks_on () ->
       named_closure fc v lam;
       u_declare fc v
   | SLet (TPVar v, e) | SVar (v, e) ->
       let x = expr fc e in
       (* evaluate fully before the statement's temporaries are released *)
       let x = if not x.owned && rc fc e.ty then { x with c = tmp fc e.ty x.c } else x in
       let init = tmp fc e.ty (own fc x e.ty) in
       (* declared in the enclosing scope, not the statement frame *)
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       emit_drops fc f;
       declare_var fc v init;
       u_declare fc v;
       if u_is_fresh fc e then u_add fc v;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SLet (p, e) ->
       let x = expr fc e in
       let init = own fc x e.ty in
       let f = List.hd fc.frames in
       fc.frames <- List.tl fc.frames;
       let n = tmp fc e.ty init in
       emit_drops fc f;
       (* a value with nothing counted in it has no drop function to call *)
       if rc fc e.ty then own_in fc n e.ty;
       let _, binds = pat_test fc e.ty p n in
       bind_pattern fc binds;
       fc.frames <- { fk = FStmt; owned = [] } :: fc.frames
   | SAssign ({ via = None; path = []; root; _ },
              ({ e = XBin (Add, { e = XVar lhs; _ }, rhs); ty = TInt (IInt | I64); _ } as e))
     when lhs.vid = root.vid && not root.vcell
          && (match Hashtbl.find_opt fc.vars root.vid with Some (VDirect _) -> true | _ -> false)
          && natural_bound fc e = None && not (Ranges.proven Ranges.Overflow e)
          && (let rec quiet (x : texpr) =
                match x.e with
                | XLit _ | XVar _ -> true
                | XBin ((Add | Sub | Mul), a, b) -> quiet a && quiet b
                | XField (b, _, _) | XTupleGet (b, _) -> quiet b
                | XIndex (a, i) -> quiet a && quiet i
                | _ -> false
              in
              quiet rhs) ->
       (* `v = v + e` on a plain local, where e writes nothing: the checked add stores straight
          into v, which compiles to an add and a jump on overflow. e is evaluated first, and it
          cannot change v, so the value and the trap are the ones the general form gives. *)
       let x = expr fc rhs in
       let rv = tmp fc (TInt IInt) (borrow fc x rhs.ty) in
       let dst = var_read fc root in
       Ranges.keep Ranges.Overflow e;
       line fc "if (__builtin_add_overflow(%s, %s, &%s)) stn_overflow(%s);" dst rv dst (loc_args e.l)
   | SAssign ({ via = None; path = []; root; _ }, { e = XSlice ({ e = XVar src; _ }, lo, hi); l; _ })
     when src.vid = root.vid && not root.vcell && repr (ts fc root.vty) = TStr
          && (match Hashtbl.find_opt fc.vars root.vid with Some (VDirect _) -> true | _ -> false)
          && writes_nothing lo && writes_nothing hi ->
       (* `v = v[a..b]`: a view moves, a buffer of v's own is cut down in place *)
       let lov = tmp fc (TInt IInt) (expr fc lo).c in
       let hiv = tmp fc (TInt IInt) (expr fc hi).c in
       line fc "stn_str_slice_self(&%s, %s, %s, %s);" (var_read fc root) lov hiv (loc_args l)
   | SAssign ({ via = None; path = []; root; _ }, { e = XBin (Add, { e = XVar lhs; _ }, rhs); _ })
     when lhs.vid = root.vid && not root.vcell && repr (ts fc root.vty) = TStr
          && (match Hashtbl.find_opt fc.vars root.vid with Some (VPtr _) -> true | _ -> false)
          && (let rec apart (x : texpr) =
                match x.e with
                | XLit _ -> true
                | XVar v -> v.vid <> root.vid
                | XField (y, _, _) | XTupleGet (y, _) | XNeg y | XNot y | XConv y -> apart y
                | XIndex (a, i) -> apart a && apart i
                | XSlice (a, lo, hi) -> apart a && apart lo && apart hi
                | XBin (_, a, b) -> apart a && apart b
                | XTuple xs | XArray xs | XStruct (_, _, xs) | XVariant (_, _, _, xs) | XFStr xs -> List.for_all apart xs
                | XCall (_, args, _) -> List.for_all (fun a -> apart a.a) args
                | _ -> false
              in
              apart rhs) ->
       (* `v = v + e` (and `v += e`) on a `mut` Str parameter, where e does not name v: e is
          appended to the caller's string where it is, when nothing else holds its buffer
          (section 9.3). A parameter cannot be moved out of as a local can, so without this every
          append in a function that builds a string for its caller would copy all of it. e is
          evaluated first; the append then takes the string out of the place and puts the result
          back with nothing in between that can fail. *)
       let x = expr fc rhs in
       let bv = sref fc (borrow fc x rhs.ty) in
       let dst = var_read fc root in
       line fc "%s = stn_str_append(%s, %s);" dst dst bv
   | SAssign (p, e) ->
       let saved = !lent_once in
       (match p.via with Some call -> lent_once := (call.l, ref None) :: saved | None -> ());
       Fun.protect ~finally:(fun () -> lent_once := saved) @@ fun () ->
       let x = expr fc e in
       let nv = tmp fc p.pty (own fc x e.ty) in
       if is_cell fc p.root then begin
         let c = cell_ptr fc p.root in
         line fc "if (%s->busy) stn_trap(\"shared cell busy\", %s, \"a shared cell was assigned while it was lent out\");" c (loc_args s.sl)
       end;
       (* owned while the place is found, whose index may fail; the place then takes it over *)
       let home = List.hd fc.frames in
       let counted = rc fc p.pty in
       if counted then home.owned <- (nv, ts fc p.pty) :: home.owned;
       let lv = place_lvalue fc p in
       if counted then home.owned <- List.filter (fun (n, _) -> n <> nv) home.owned;
       if counted then line fc "%s" (drop_stmt st (ts fc p.pty) lv);
       line fc "%s = %s;" lv nv;
       if boxy st (ts fc e.ty) then begin
         let fresh = u_is_fresh fc e in
         if p.path <> [] || p.via <> None then (if not fresh then u_lose s.sl p.root)
         else if not fresh then u_lose s.sl p.root
         else if not (Hashtbl.mem u_vars p.root.vid) then begin
           (* made unique again only where the variable was declared: anywhere else the assignment is
              on some paths and not on others *)
           match u_scope fc, Hashtbl.find_opt u_home p.root.vid with
           | Some here, Some home when here == home -> u_add fc p.root
           | _ -> ()
         end
       end
   | SExpr { e = XBlock ([ { st = SVar (iv, { e = XCall (CFn (u, tys), args, []); _ }); _ }; { st = SWhile (_, wb); _ } ], _); _ }
     when String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && hands_on_var wb <> None
          && (match !each_fn with Some b -> b == fc.b | None -> false) && !inl_ctx = None && each_callee st u ->
       (* in a function run through as a plain one: the function it hands on to is run through
          the same way, with the same body *)
       let tf = Hashtbl.find st.prog.fns u in
       let tys = List.map (ts fc) tys in
       let sub = List.combine (List.map fst tf.fsig.stparams) tys in
       let ps = List.mapi (fun i (m, _, t, _) -> ((if Hashtbl.mem st.demoted (u, i) then MBorrow else m), subst sub t)) tf.fsig.sparams in
       let avs = args_c fc ps args in
       let r = fresh st "_er" in
       line fc "uint8_t %s = %s(%s_body, _env, _err);" r (each_instance st u tys) (String.concat "" (List.map (fun a -> a ^ ", ") avs));
       line fc "if (__builtin_expect(%s, 0)) {" r;
       fc.ind <- fc.ind + 1;
       (if for_convs wb <> [] then (line fc "if (%s == 1) {" r; apply_convs fc (for_convs wb) "(*_err)"; line fc "}"));
       drop_until fc (fun _ -> false);
       line fc "return %s;" r;
       fc.ind <- fc.ind - 1;
       line fc "}"
   | SExpr { e = XBlock ([ { st = SVar (iv, { e = XCall (CFn (u, tys), args, []); _ }); _ }; ({ st = SWhile (_, wb); _ } as loop) ], _); _ }
     when String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && for_parts wb <> None && each_wanted fc u tys wb ->
       let p, body = Option.get (for_parts wb) in
       (* The body is written as a function of its own, which reaches the variables of this one
          through their addresses, and moves none of them (see moves). Read ahead here, where they
          are this function's own, an occurrence that would move one could leave it unique for the
          code of the loop, which then makes it shared: so they are read ahead as they will be
          written, pinned, and none of them is taken to move. *)
       let reached = List.filter (fun (v : var) -> not (Hashtbl.mem st.pinned v.vid)) (each_caught fc body) in
       List.iter (fun (v : var) -> Hashtbl.replace st.pinned v.vid ()) reached;
       Fun.protect ~finally:(fun () -> List.iter (fun (v : var) -> Hashtbl.remove st.pinned v.vid) reached)
         (fun () -> u_scan fc ~deep:false ~stmt:loop None);
       incr u_depth;
       each_loop fc u (List.map (ts fc) tys) args (for_convs wb) p body;
       decr u_depth
   | SExpr { e = XBlock ([ { st = SVar (iv, src); _ }; ({ st = SWhile (_, wb); _ } as loop) ], _); _ }
     when String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && fuse_plan fc src <> None && for_parts wb <> None ->
       let p, body = Option.get (for_parts wb) in
       let plan = match Option.get (fuse_plan fc src) with
         | `Call (u, tys, args) -> fuse_pending := [ u ]; let largs = fuse_args fc u args in fuse_pending := []; (false, { lu = u; ltys = tys; largs })
         | `Lazy g -> (true, g) in
       (* the body is the body of a loop, as it was when the loop was the while it stands for *)
       u_scan fc ~deep:false ~stmt:loop None;
       incr u_depth;
       fuse_loop ~held:(fst plan) ~convs:(for_convs wb) fc (snd plan) p body;
       decr u_depth
   | SExpr { e = XBlock ([ ({ st = SVar (iv, _); _ } as make); { st = SWhile (_, wb); _ } ], _); _ }
     when String.length iv.vname > 7 && String.sub iv.vname 0 7 = "__iter_" && hands_on_var wb <> None
          && !inl_ctx = None && (match !gen_mode with Some g -> g.gbuf == fc.b | None -> false) ->
       (* in a function that is itself an iterator: the other iterator is handed to whoever asks
          this one for values, and this function runs on when that one has ended *)
       let g = Option.get !gen_mode in
       line fc "{";
       fc.ind <- fc.ind + 1;
       push fc FScope;
       stmt fc make;
       g.gstates <- g.gstates + 1;
       let k = g.gstates in
       let before = Buffer.length fc.b in
       drop_until fc (fun _ -> false);
       g.grel <- (k, Buffer.sub fc.b before (Buffer.length fc.b - before)) :: g.grel;
       Buffer.truncate fc.b before;
       line fc "_f->h.delegate = %s; _f->h.state = %d; return 2; _y%d:;" (var_read fc iv) k k;
       pop fc;
       fc.ind <- fc.ind - 1;
       line fc "}"
   | SExpr ({ e = XBlock ((_ :: _ as ss), _); _ } as e)
     when (match List.rev ss with
           | { st = SExpr { e = XCall (CBuiltin ("put@Map", _), mp :: _, _); _ }; _ } :: _ :: _ ->
               (match to_place fc mp.a with Some { via = Some _; _ } -> true | _ -> false)
           | _ -> false) ->
       (* m[k] op= v on a Map a lend mut call lends: the call is made once, for the read and the put *)
       let call = match List.rev ss with
         | { st = SExpr { e = XCall (_, mp :: _, _); _ }; _ } :: _ ->
             (match to_place fc mp.a with Some { via = Some c; _ } -> c | _ -> assert false)
         | _ -> assert false in
       let saved = !lent_once in
       lent_once := (call.l, ref None) :: saved;
       Fun.protect ~finally:(fun () -> lent_once := saved) (fun () -> discard_value fc e)
   | SExpr e -> discard_value fc e
   | SReturn e when (match !(st.dps) with Some (_, b, _) -> b == fc.b | None -> false) ->
       (* in a function that runs as a loop (section 9.5), what is returned is in tail position *)
       (match !(st.dps) with Some (_, _, tail) -> tail e | None -> ())
   | SReturn e when (match !each_fn with Some b -> b == fc.b | None -> false) && !inl_ctx = None ->
       discard fc e;
       drop_until fc (fun _ -> false);
       line fc "return 0;"
   | SYield e when (match !each_fn with Some b -> b == fc.b | None -> false) && !inl_ctx = None ->
       (* the value is handed to the body of the loop; what the body answers ends this function too *)
       let x = expr fc e in
       let item = tmp fc e.ty (own fc x e.ty) in
       let r = fresh st "_er" in
       line fc "uint8_t %s = _body(_env, &%s, _err);" r item;
       line fc "if (__builtin_expect(%s, 0)) {" r;
       fc.ind <- fc.ind + 1;
       drop_until fc (fun _ -> false);
       line fc "return %s;" r;
       fc.ind <- fc.ind - 1;
       line fc "}"
   | SReturn e when List.exists (fun (b, _) -> b == fc.b) !each_bodies && !inl_ctx = None ->
       (* a return from the function the loop is in: its value is left for that function, which
          returns it when the yielding function has come back *)
       let rt = List.assq fc.b !each_bodies in
       let x = expr fc e in
       (match repr (ts fc rt) with
        | TUnit | TNever -> ignore x
        | _ -> line fc "*_e->ret = %s;" (own fc x e.ty));
       drop_until fc (fun _ -> false);
       line fc "return 3;"
   | SReturn e when !inl_ctx <> None ->
       let ctx = Option.get !inl_ctx in
       discard fc e;
       drop_until fc (fun f -> f.fk = FGen ctx.ibrk);
       line fc "goto %s;" ctx.ibrk
   | SYield e when !inl_ctx <> None -> (Option.get !inl_ctx).iyield e
   | SReturn e when (match !gen_mode with Some g -> g.gbuf == fc.b | None -> false) ->
       (* a function that yields ends here: what it holds is released, and it has no more values *)
       discard fc e;
       drop_until fc (fun _ -> false);
       line fc "goto _gen_done;"
   | SYield e ->
       let g = match !gen_mode with Some g when g.gbuf == fc.b -> g | _ -> failwith "cgen: yield outside a yielding function" in
       let x = expr fc e in
       let v = own fc x e.ty in
       line fc "*_out = %s;" v;
       g.gstates <- g.gstates + 1;
       let k = g.gstates in
       (* released while it waits here, the function drops what a return at this point would *)
       let before = Buffer.length fc.b in
       drop_until fc (fun _ -> false);
       g.grel <- (k, Buffer.sub fc.b before (Buffer.length fc.b - before)) :: g.grel;
       Buffer.truncate fc.b before;
       line fc "_f->h.state = %d; return 1; _y%d:;" k k
   | SReturn e ->
       let x = expr fc e in
       u_result fc e;
       let v = if repr (ts fc e.ty) = TNever then "0" else own fc x e.ty in
       let rv = tmp fc fc.ret v in
       drop_until fc (fun _ -> false);
       if fc.can_fail then (line fc "*_out = %s;" rv; line fc "return 0;") else line fc "return %s;" rv
   | SBreak -> (
       match List.find_opt (fun (f : frame) -> match f.fk with FLoop | FInl _ | FEach -> true | _ -> false) fc.frames with
       | Some { fk = FEach; _ } ->
           drop_until fc (fun _ -> false);
           line fc "return 2;"
       | Some { fk = FInl (brk, _); _ } ->
           (* the loop is the yielding function written in its place: leave all of it *)
           drop_until fc (fun f -> f.fk = FGen brk);
           line fc "goto %s;" brk
       | _ ->
           drop_until fc (fun f -> f.fk = FLoop);
           line fc "break;")
   | SContinue -> (
       match List.find_opt (fun (f : frame) -> match f.fk with FLoop | FInl _ | FEach -> true | _ -> false) fc.frames with
       | Some { fk = FEach; _ } ->
           drop_until fc (fun _ -> false);
           line fc "return 0;"
       | Some { fk = FInl (_, cont) as k; _ } ->
           (* on to what follows the yield *)
           drop_until fc (fun f -> f.fk = k);
           line fc "goto %s;" cont
       | _ ->
           drop_until fc (fun f -> f.fk = FLoop);
           line fc "continue;")
   | SWhile (c, body) ->
       let body = flag_exit c body in
       let pre, body = if Sys.getenv_opt "STN_NO_CARRY" = None then carry_products fc c body else ([], body) in
       List.iter (stmt fc) pre;
       with_hoisted fc [ c; body ] @@ fun () ->
       let start = Buffer.length fc.b in
       line fc "for (;;) {";
       let head = Buffer.length fc.b in
       fc.ind <- fc.ind + 1;
       push fc FLoop;
       let cv = cond fc c in
       (* a test that is one C expression is written as the loop's own, which the loop may then be
          unrolled by (see unroll_by) *)
       let by = unroll_by body in
       if Buffer.length fc.b = head && by > 1 then begin
         Buffer.truncate fc.b start;
         fc.ind <- fc.ind - 1;
         line fc "#pragma GCC unroll %d" by;
         line fc "while (%s) {" cv;
         fc.ind <- fc.ind + 1
       end else
       line fc "if (!%s) break;" cv;
       push fc FScope;
       discard fc body;
       pop fc;
       pop fc;
       fc.ind <- fc.ind - 1;
       line fc "}"
   | SFor (p, src, body) ->
       (match array_reduction fc p src body with
        | Some (`Count, lhs, array, loc) ->
            let av = borrow fc (expr fc array) array.ty in
            let count = tmp fc (TInt IInt) (Printf.sprintf "stn_array_count_true(%s)" av) in
            let dst = var_read fc lhs in
            line fc "%s = stn_add_i64(%s, %s, %s);" dst dst count (loc_args loc)
        | Some (`Sum, lhs, array, loc) ->
            let av = tmp fc array.ty (borrow fc (expr fc array) array.ty) in
            let dst = var_read fc lhs in
            line fc "%s = stn_array_sum_i64(%s, %s, %s);" dst av dst (loc_args loc)
        | None ->
            let plan = hoist_plan fc [ body ] in
            let added = ref [] in
            let pop_array = match src with IRange _ -> single_array_call fc "pop@Array" body | _ -> None in
            loop_over fc src p ~before:(fun () -> added := emit_hoists fc plan) ?pop_array ~indexed_body:body
              (fun () -> discard fc body);
            List.iter (Hashtbl.remove fc.cached) !added)
   | SAssert (e, _) ->
       let cv = cond fc e in
       line fc "if (!%s) stn_trap(\"assertion failed\", %s, \"assert\");" cv (loc_args s.sl)
   | SAssertFails _ -> unsupported s.sl "assert_fails outside starnite test"
   | SCheck e ->
       let cv = cond fc e in
       line fc "if (!%s) stn_trap(\"check failed\", %s, \"the checked condition is false\");" cv (loc_args s.sl)
   | SLend e ->
       (* for lend mut, any copy section 4.5 needs happens before the pointer is taken *)
       let write = fc.lend = Some true in
       let lv = match to_place fc e with Some p -> place_lvalue ~write fc p | None -> (expr fc e).c in
       let pv = fresh st "_lp" in
       line fc "%s* %s = &(%s);" (ct fc e.ty) pv lv;
       drop_until fc (fun _ -> false);
       line fc "return %s;" pv
   | SLocalFn (v, lam) ->
       named_closure fc v lam);
  pop fc

(* A closure with a name: a local function, or a let of a closure that stays. One that stays is
   built in the frame of the block (section 10.2), released where the block ends, and the name
   holds no count of its own. *)
and named_closure fc (v : var) (lam : lambda) =
  let stays = Escape.named_stays v && not v.vcell && stacks_on () in
  let c = closure ~on_stack:stays ~register:false fc lam in
  (* a call of the name calls the closure's code, which is known here *)
  if not v.vcell then Hashtbl.replace known_code v.vid !last_closure;
  let f = List.hd fc.frames in
  fc.frames <- List.tl fc.frames;
  emit_drops fc f;
  if stays then begin
    let o, t = !last_stack_closure in
    own_in fc o t;
    declare_var ~owned:false fc v c
  end
  else declare_var fc v c;
  fc.frames <- { fk = FStmt; owned = [] } :: fc.frames

(* ---------- built-in functions ---------- *)

and builtin fc (e : texpr) name tys (targs : targ list) convs : r =
  let st = fc.st in
  let t = ts fc e.ty in
  let la = loc_args e.l in
  let arg i = List.nth targs i in
  let b i = borrow fc (expr fc (arg i).a) (arg i).a.ty in
  (* the first two arguments as Str, the first held against the code of the second *)
  let b2 () =
    let x = hold_str fc (b 0) (arg 1).a in
    (x, b 1) in
  let o i = tmp fc (arg i).a.ty (own fc (expr fc (arg i).a) (arg i).a.ty) in
  let m i = place_lvalue_of_expr fc (arg i).a in
  (* a receiver whose address is taken after the other arguments have run, as for any mut place *)
  let md i = place_deferred_of_expr fc (arg i).a in
  let unit_ () = { c = "0"; owned = false } in
  let value c = { c; owned = false } in
  let owned c = { c = tmp fc t c; owned = true } in
  let elt () = match tys with [ x ] -> x | _ -> TUnit in
  match name with
  | "print@Str" -> line fc "stn_print(%s);" (sref fc (b 0)); unit_ ()
  | "write@Str" -> line fc "stn_write(%s);" (sref fc (b 0)); unit_ ()
  | "read_line@" ->
      let s = fresh st "_s" in
      line fc "StnStr %s;" s;
      let ok = tmp fc TBool (Printf.sprintf "stn_read_line(&%s)" s) in
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "if (%s) {" ok;
      let sv = construct fc t 1 [ s ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "next@Iter" ->
      let lv = m 0 in
      let x = fresh st "_x" in
      line fc "%s %s;" (cty st (elt ())) x;
      let it = tmp fc (arg 0).a.ty lv in
      let ok =
        match (arg 0).a.e with
        | XVar v when Hashtbl.mem gen_known v.vid -> tmp fc TBool (Printf.sprintf "%s(%s, &%s)" (Hashtbl.find gen_known v.vid) it x)
        | XVar v when Hashtbl.mem known_producer v.vid ->
            let p = Hashtbl.find known_producer v.vid in
            tmp fc TBool (Printf.sprintf "stn_iter_next_as(%s, &%s, %s_resume, %s_step)" it x p p)
        | _ -> tmp fc TBool (Printf.sprintf "stn_iter_next(%s, &%s)" it x) in
      (* an iterator that can fail: the failure is this call's *)
      (match repr (ts fc (arg 0).a.ty) with
       | TNamed ("Iter", [ _; e ]) when (match repr e with TErr [] -> false | _ -> true) ->
           line fc "if (__builtin_expect(%s == 3, 0)) {" ok;
           fc.ind <- fc.ind + 1;
           let ev = tmp fc (TErr []) "stn_iter_err" in
           apply_convs fc convs ev;
           propagate fc ev;
           fc.ind <- fc.ind - 1;
           line fc "}"
       | _ -> ());
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "if (%s) {" ok;
      let sv = construct fc t 1 [ x ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "read_all@" -> owned (Printf.sprintf "stn_read_all(%s)" (loc_args e.l))
  | "clock_ns@" -> value "stn_clock_ns()"
  | "sys_read_file@Str" | "sys_write_file@Str" | "sys_remove@Str" | "sys_make_dir@Str" | "sys_rename@Str" | "sys_list_dir@Str" ->
      (* a nonzero status: the runtime keeps what failed, which becomes a SysError *)
      let failing rc =
        let pe = TNamed ("SysError", []) in
        ignore (err_id st pe);
        line fc "if (__builtin_expect(%s != 0, 0)) {" rc;
        fc.ind <- fc.ind + 1;
        let msg = tmp fc TStr "stn_io_message()" in
        let v = construct fc pe 0 [ "stn_io_kind()"; "stn_io_code()"; msg ] in
        let ev = fresh st "_e" in
        line fc "StnError %s = errmake_%s(%s);" ev (mangle pe) v.c;
        apply_convs fc convs ev;
        propagate fc ev;
        fc.ind <- fc.ind - 1;
        line fc "}" in
      (match name with
       | "sys_read_file@Str" ->
           let p = sref fc (b 0) in
           let out = fresh st "_s" in
           line fc "StnStr %s;" out;
           failing (tmp fc TBool (Printf.sprintf "stn_sys_read_file(%s, &%s)" p out));
           { c = out; owned = true }
       | "sys_list_dir@Str" ->
           let p = sref fc (b 0) in
           let out = fresh st "_a" in
           line fc "StnArray* %s;" out;
           failing (tmp fc TBool (Printf.sprintf "stn_sys_list_dir(%s, %s, &%s)" p (elem_ops st TStr) out));
           { c = out; owned = true }
       | "sys_write_file@Str" ->
           let p, text = b2 () in
           let p = sref fc p and text = sref fc text in
           let app = b 2 in
           failing (tmp fc TBool (Printf.sprintf "stn_sys_write_file(%s, %s, %s)" p text app));
           unit_ ()
       | "sys_rename@Str" ->
           let a, c = b2 () in
           failing (tmp fc TBool (Printf.sprintf "stn_sys_rename(%s, %s)" (sref fc a) (sref fc c)));
           unit_ ()
       | "sys_remove@Str" ->
           let p = sref fc (b 0) in
           let dir = b 1 in
           failing (tmp fc TBool (Printf.sprintf "stn_sys_remove(%s, %s)" p dir));
           unit_ ()
       | _ ->
           failing (tmp fc TBool (Printf.sprintf "stn_sys_make_dir(%s)" (sref fc (b 0))));
           unit_ ())
  | "sys_kind_of@Str" -> value (tmp fc (TInt IInt) (Printf.sprintf "stn_sys_kind_of(%s)" (sref fc (b 0))))
  | "args@" -> owned (Printf.sprintf "stn_args(%s)" (elem_ops st TStr))
  | "env_var@Str" ->
      let n = sref fc (b 0) in
      let s = fresh st "_s" in
      line fc "StnStr %s;" s;
      let ok = tmp fc TBool (Printf.sprintf "stn_env_var(%s, &%s)" n s) in
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "if (%s) {" ok;
      let sv = construct fc t 1 [ s ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "wall_ns@" -> value (tmp fc (TInt IInt) "stn_wall_ns()")
  | "sleep_ns@Int" -> line fc "stn_sleep_ns(%s);" (b 0); unit_ ()
  | "eprint@Str" -> line fc "stn_eprint(%s);" (sref fc (b 0)); unit_ ()
  | "exit@Int" -> line fc "stn_exit(%s);" (b 0); unit_ ()
  | "random_seed@" -> value (tmp fc (TInt IInt) "stn_os_random()")
  | "rng_advance@Int" -> value (Printf.sprintf "stn_rng_advance(%s)" (b 0))
  | "rng_output@Int" -> value (Printf.sprintf "stn_rng_output(%s)" (b 0))
  | "bench_running@" -> value "stn_bench_running()"
  | "bench_end@Str" -> line fc "stn_bench_end(%s);" (sref fc (b 0)); unit_ ()
  | "bench_begin@Str" ->
      (* its arguments are literals and variables: nothing is left to release once it has started
         the counters *)
      let name = sref fc (b 0) and label = sref fc (b 1) in
      let n = b 2 in
      let spec = sref fc (b 3) in
      let a4 = b 4 in let a5 = b 5 in let a6 = b 6 in let a7 = b 7 in
      line fc "stn_bench_begin(%s, %s, %s, %s, %s, %s, %s, %s);" name label n spec a4 a5 a6 a7;
      unit_ ()
  | "len@Array" -> (
      match (arg 0).a.e with
      | XVar v when Hashtbl.mem fc.cached v.vid -> value (snd (Hashtbl.find fc.cached v.vid))
      | _ -> value (Printf.sprintf "stn_len(%s)" (b 0)))
  | "len@Str" -> value (Printf.sprintf "stn_str_len(%s)" (b 0))
  | "push@Array" ->
      let fin = md 0 in
      let x = o 1 in
      let lv = fin () in
      (match (arg 0).a.e with
       | XVar v when grows_on_vs v ->
           line fc "STN_VS_PUSH(&%s, %s, %s);" lv (cty st (elt ())) x
       | XVar v when List.mem v.vid fc.unique_arrays ->
           line fc "STN_PUSH_UNIQUE(&%s, %s, %s);" lv (cty st (elt ())) x
       | _ -> line fc "STN_PUSH(&%s, %s, %s);" lv (cty st (elt ())) x);
      unit_ ()
  | "pop@Array" ->
      let lv = m 0 in
      let x = fresh st "_x" in
      line fc "%s %s;" (cty st (elt ())) x;
      let ok = fresh st "_ok" in
      (match (arg 0).a.e with
       | XVar v when List.mem_assoc v.vid fc.unchecked_pops ->
           line fc "uint8_t %s = 1; %s = ((%s*)(%s)->data)[--%s];"
             ok x (cty st (elt ())) lv (List.assoc v.vid fc.unchecked_pops)
       | _ -> line fc "uint8_t %s; STN_POP(&%s, %s, %s, %s);" ok lv (cty st (elt ())) x ok);
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "if (%s) {" ok;
      let sv = construct fc t 1 [ x ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "insert@Array" ->
      let fin = md 0 in
      let i = tmp fc (TInt IInt) (expr fc (arg 1).a).c in
      let x = o 2 in
      let lv = fin () in
      line fc "stn_array_insert(&%s, %s, &%s, %s);" lv i x la;
      unit_ ()
  | "remove@Array" ->
      let fin = md 0 in
      let i = tmp fc (TInt IInt) (expr fc (arg 1).a).c in
      let lv = fin () in
      let x = fresh st "_x" in
      line fc "%s %s;" (cty st t) x;
      line fc "stn_array_remove(&%s, %s, &%s, %s);" lv i x la;
      { c = x; owned = true }
  | "clear@Array" ->
      let slot = fresh st "_slot" in
      line fc "StnArray** %s = &%s;" slot (m 0);
      (match (arg 0).a.e with
       | XVar v when List.mem v.vid fc.unique_arrays -> line fc "(*%s)->len = 0;" slot
       | _ when not (needs_rc st (elt ())) ->
           line fc "if (stn_unique(*%s)) (*%s)->len = 0; else stn_array_clear(%s);" slot slot slot
       | _ -> line fc "stn_array_clear(%s);" slot);
      unit_ ()
  | "hand_over@Array" ->
      let f0 = md 0 in
      let f1 = md 1 in
      let cut = tmp fc (TInt IInt) (b 2) in
      let l0 = f0 () in
      let l1 = f1 () in
      line fc "stn_array_hand_over(&%s, &%s, %s);" l0 l1 cut;
      unit_ ()
  | "apply_order@Array" ->
      let fin = md 0 in
      let ord = o 1 in
      let lv = fin () in
      line fc "stn_array_apply_order(&%s, %s, sizeof(%s));" lv ord (cty st (elt ()));
      unit_ ()
  | "extend@Array" ->
      no_iter_copies st (elt ()) "extend, which copies the elements of its second array,";
      let fin = md 0 in
      let ys = b 1 in
      let lv = fin () in
      line fc "stn_array_extend(&%s, %s);" lv ys;
      unit_ ()
  | "filled@Int" ->
      no_iter_copies st (elt ()) "filled, which makes an array of one value many times over,";
      let n = tmp fc (TInt IInt) (expr fc (arg 0).a).c in
      let x = b 1 in
      let xt = tmp fc (elt ()) x in
      (match repr (elt ()) with
       | TInt (IInt | I64) -> owned (Printf.sprintf "stn_array_filled_i64(%s, %s, %s, %s)" (elem_ops st (elt ())) n xt la)
       | _ -> owned (Printf.sprintf "stn_array_filled(%s, %s, &%s, %s)" (elem_ops st (elt ())) n xt la))
  | "repeat@Array" when is_fixed t ->
      (* [x; N] for a fixed-size array (section 3.6): N copies side by side, in no block. The count
         is the number in the type, which the type checker compared with the one written. *)
      let et, n = fixed_of t in
      no_iter_copies st et "[x; N], which makes an array of one value many times over,";
      let xt = o 0 in
      if rc fc et then own_in fc xt et;
      let r = fresh st "_fx" in
      line fc "%s %s;" (ct fc t) r;
      let k = fresh st "_k" in
      line fc "for (int %s = 0; %s < %d; %s++) %s.d[%s] = %s;" k k n k r k (dup_expr st et xt);
      if n = 0 then line fc "memset(&%s, 0, sizeof %s);" r r;
      { c = r; owned = true }
  | "len@FixedArray" ->
      (* the length is the number in the type; the argument still runs *)
      let _, n = fixed_of (ts fc (arg 0).a.ty) in
      ignore (b 0);
      value (Printf.sprintf "INT64_C(%d)" n)
  | "to_array@FixedArray" ->
      let et, n = fixed_of (ts fc (arg 0).a.ty) in
      let av = tmp fc (arg 0).a.ty (b 0) in
      let a = tmp fc t (Printf.sprintf "stn_array_new(%s, %d)" (elem_ops st et) (max 1 n)) in
      let k = fresh st "_k" in
      line fc "for (int %s = 0; %s < %d; %s++) ((%s*)%s->data)[%s] = %s;" k k n k (cty st et) a k (dup_expr st et (Printf.sprintf "%s.d[%s]" av k));
      line fc "%s->len = %d;" a n;
      { c = a; owned = true }
  | "repeat@Array" ->
      (* [x; n]: the element is evaluated first and owned while the count runs, which may
         replace the variable it was read from; the scope drops it once the copies are made *)
      no_iter_copies st (elt ()) "[x; n], which makes an array of one value many times over,";
      let xt = o 0 in
      if rc fc (elt ()) then own_in fc xt (elt ());
      let n = tmp fc (TInt IInt) (expr fc (arg 1).a).c in
      (match repr (elt ()) with
       | TInt (IInt | I64) -> owned (Printf.sprintf "stn_array_filled_i64(%s, %s, %s, %s)" (elem_ops st (elt ())) n xt la)
       | _ -> owned (Printf.sprintf "stn_array_filled(%s, %s, &%s, %s)" (elem_ops st (elt ())) n xt la))
  (* ---- maps and sets (section 3.6) ---- *)
  | "lit@Map" | "lit@Set" ->
      let is_map = name = "lit@Map" in
      let mt = TNamed ((if is_map then "Map" else "Set"), tys) in
      let step = if is_map then 2 else 1 in
      let n = List.length targs / step in
      let m = tmp fc mt (Printf.sprintf "stn_map_with_capacity(%s, %d)" (map_ops fc mt) n) in
      (* owned by the frame while its entries are made, so that one that fails releases it and
         those already in it; a key is held until its value is made and the table takes it *)
      let home = List.hd fc.frames in
      home.owned <- (m, ts fc mt) :: home.owned;
      for i = 0 to n - 1 do
        let k = o (i * step) in
        if is_map then begin
          let kt = (arg (i * step)).a.ty in
          let held = rc fc kt in
          if held then home.owned <- (k, ts fc kt) :: home.owned;
          let v = o (i * step + 1) in
          if held then home.owned <- List.filter (fun (x, _) -> x <> k) home.owned;
          line fc "stn_map_put(&%s, &%s, &%s);" m k v
        end else line fc "stn_map_put(&%s, &%s, NULL);" m k
      done;
      home.owned <- List.filter (fun (x, _) -> x <> m) home.owned;
      { c = m; owned = true }
  | ("from_pairs@Map" | "from_items@Set")
    when (match (arg 0).a.e with XComp (body, _) -> (name = "from_items@Set" || (match body.e with XTuple [ _; _ ] -> true | _ -> false)) | _ -> false) ->
      (* a comprehension into a Map or a Set puts each element as it is made, with no array first *)
      let is_map = name = "from_pairs@Map" in
      let mt = TNamed ((if is_map then "Map" else "Set"), tys) in
      let body, comps = match (arg 0).a.e with XComp (b, cs) -> (b, cs) | _ -> assert false in
      let m = fresh st "_t" in
      line fc "StnMap* %s = stn_map_new(%s);" m (map_ops fc mt);
      (* owned by the frame from here until it is whole: a source, a condition, a key or a value
         that fails releases it and what is in it; a key is held until its value is made *)
      let home = List.hd fc.frames in
      home.owned <- (m, ts fc mt) :: home.owned;
      comp_loops fc comps (fun () ->
          match body.e with
          | XTuple [ ke; ve ] when is_map ->
              let k = tmp fc ke.ty (own fc (expr fc ke) ke.ty) in
              let inner = List.hd fc.frames in
              let held = rc fc ke.ty in
              if held then inner.owned <- (k, ts fc ke.ty) :: inner.owned;
              let v = tmp fc ve.ty (own fc (expr fc ve) ve.ty) in
              if held then inner.owned <- List.filter (fun (x, _) -> x <> k) inner.owned;
              line fc "stn_map_put(&%s, &%s, &%s);" m k v
          | _ ->
              let k = tmp fc body.ty (own fc (expr fc body) body.ty) in
              line fc "stn_map_put(&%s, &%s, NULL);" m k);
      home.owned <- List.filter (fun (x, _) -> x <> m) home.owned;
      { c = m; owned = true }
  | "from_pairs@Map" | "from_items@Set" ->
      (* the array of the comprehension is owned here: its elements move into the table, and it is
         freed without dropping them *)
      let is_map = name = "from_pairs@Map" in
      let mt = TNamed ((if is_map then "Map" else "Set"), tys) in
      let et = if is_map then TTuple tys else List.hd tys in
      let a = o 0 in
      let m = tmp fc mt (Printf.sprintf "stn_map_with_capacity(%s, %s->len)" (map_ops fc mt) a) in
      let i = fresh st "_i" in
      line fc "for (int64_t %s = 0; %s < %s->len; %s++) {" i i a i;
      line fc "  %s _x = ((%s*)%s->data)[%s];" (cty st et) (cty st et) a i;
      if is_map then line fc "  stn_map_put(&%s, &_x.f0, &_x.f1);" m else line fc "  stn_map_put(&%s, &_x, NULL);" m;
      line fc "}";
      line fc "if (stn_unique(%s)) stn_free(%s); else { for (int64_t %s = 0; %s < %s->len; %s++) { %s } stn_drop(%s, stn_array_release); }" a a i i a i
        (if needs_rc st et then dup_stmt st et (Printf.sprintf "((%s*)%s->data)[%s]" (cty st et) a i) else "") a;
      { c = m; owned = true }
  | "entries@Map" ->
      let kt, vt = (List.nth tys 0, List.nth tys 1) in
      let pair = TTuple [ kt; vt ] in
      let m = tmp fc (TNamed ("Map", tys)) (b 0) in
      let a = tmp fc (TArray pair) (Printf.sprintf "stn_array_new(%s, (%s)->len > 0 ? (%s)->len : 1)" (elem_ops st pair) m m) in
      let pos = fresh st "_pos" and e = fresh st "_e" in
      line fc "{ int64_t %s = 0; for (char* %s; (%s = stn_map_next(%s, &%s)); ) {" pos e e m pos;
      line fc "  %s _k = *(%s*)(%s + (%s)->koff); %s _v = *(%s*)(%s + (%s)->voff);" (cty st kt) (cty st kt) e m (cty st vt) (cty st vt) e m;
      line fc "  ((%s*)%s->data)[%s->len++] = (%s){ %s, %s };" (cty st pair) a a (cty st pair) (dup_expr st kt "_k") (dup_expr st vt "_v");
      line fc "} }";
      { c = a; owned = true }
  | "items@Set" ->
      let kt = List.hd tys in
      let m = tmp fc (TNamed ("Set", tys)) (b 0) in
      let a = tmp fc (TArray kt) (Printf.sprintf "stn_array_new(%s, (%s)->len > 0 ? (%s)->len : 1)" (elem_ops st kt) m m) in
      let pos = fresh st "_pos" and e = fresh st "_e" in
      line fc "{ int64_t %s = 0; for (char* %s; (%s = stn_map_next(%s, &%s)); ) {" pos e e m pos;
      line fc "  %s _k = *(%s*)(%s + (%s)->koff);" (cty st kt) (cty st kt) e m;
      line fc "  ((%s*)%s->data)[%s->len++] = %s;" (cty st kt) a a (dup_expr st kt "_k");
      line fc "} }";
      { c = a; owned = true }
  | "len@Map" | "len@Set" -> value (Printf.sprintf "((%s)->len)" (b 0))
  | "index@Map" | "index_or@Map" | "get@Map" ->
      let kt, vt = (List.nth tys 0, List.nth tys 1) in
      let m = tmp fc (TNamed ("Map", tys)) (b 0) in
      let k = tmp fc kt (b 1) in
      let start = if name = "index_or@Map" then Some (o 2) else None in
      let p = fresh st "_p" in
      line fc "%s* %s = (%s*)%s;" (cty st vt) p (cty st vt) (map_find_call (List.hd tys) m k);
      (match name, start with
       | "index@Map", _ ->
           line fc "if (!%s) stn_trap(\"missing key\", %s, \"the Map has no entry for this key\");" p la;
           { c = tmp fc vt (dup_expr st vt ("*" ^ p)); owned = true }
       | "index_or@Map", Some start ->
           let res = fresh st "_r" in
           line fc "%s %s;" (cty st vt) res;
           line fc "if (%s) { %s = %s; %s } else %s = %s;" p res (dup_expr st vt ("*" ^ p))
             (if needs_rc st vt then drop_stmt st vt start else "") res start;
           { c = res; owned = true }
       | _ ->
           let res = fresh st "_r" in
           line fc "%s %s;" (ct fc t) res;
           line fc "if (%s) {" p;
           let held = tmp fc vt (dup_expr st vt ("*" ^ p)) in
           let sv = construct fc t 1 [ held ] in
           line fc "  %s = %s;" res sv.c;
           line fc "} else {";
           let nv = construct fc t 0 [] in
           line fc "  %s = %s;" res nv.c;
           line fc "}";
           { c = res; owned = true })
  | "contains@Map" | "contains@Set" ->
      let mt = TNamed ((if name = "contains@Map" then "Map" else "Set"), tys) in
      let m = tmp fc mt (b 0) in
      let k = tmp fc (List.hd tys) (b 1) in
      value (tmp fc TBool (Printf.sprintf "(%s != NULL)" (map_find_call (List.hd tys) m k)))
  | "put@Map"
    when (match (arg 0).a.e, (arg 1).a.e, (arg 2).a.e with
          | XVar root, XVar key, XBin ((Add | Sub | Mul | Div | Mod), { e = XCall (CBuiltin ("index_or@Map", _), [ { a = { e = XVar root'; _ }; _ }; { a = { e = XVar key'; _ }; _ }; _ ], _); _ }, rhs) ->
              (* m[k] op= e where e is a literal or another variable: nothing in it can reach the Map *)
              root.vid = root'.vid && key.vid = key'.vid
              && (match rhs.e with XLit _ -> true | XVar w -> w.vid <> root.vid && not w.vcell | _ -> false)
          | _ -> false) ->
      (* the entry is found once, or made with the default of its type, and updated where it is *)
      let vt = ts fc (List.nth tys 1) in
      let op, start, rhs =
        match (arg 2).a.e with
        | XBin (op, { e = XCall (_, [ _; _; start ], _); _ }, rhs) -> (op, start.a, rhs)
        | _ -> assert false
      in
      let fin = md 0 in
      (* the key is borrowed: it is counted again only if a new entry keeps it *)
      let k = tmp fc (ts fc (List.hd tys)) (b 1) in
      let lv = fin () in
      let fresh_ = fresh st "_fresh" and p = fresh st "_p" in
      (match repr (ts fc (List.hd tys)) with
       | TInt (IInt | I64 | U64) | TDur | TBytes | TStr ->
           (* a key of 64 bits or a Str that is there already is found inline, in a table nothing else holds *)
           line fc "int %s = 0; %s* %s = stn_unique(%s) ? (%s*)%s : NULL;" fresh_ (ct fc vt) p lv (ct fc vt) (map_find_call (ts fc (List.hd tys)) lv k);
           line fc "if (__builtin_expect(!%s, 0)) %s = (%s*)stn_map_slot_ref(&%s, &%s, &%s);" p p (ct fc vt) lv k fresh_
       | _ -> line fc "int %s; %s* %s = (%s*)stn_map_slot_ref(&%s, &%s, &%s);" fresh_ (ct fc vt) p (ct fc vt) lv k fresh_);
      line fc "if (%s) {" fresh_;
      fc.ind <- fc.ind + 1;
      let sv = expr fc start in
      line fc "*%s = %s;" p (own fc sv start.ty);
      fc.ind <- fc.ind - 1;
      line fc "}";
      (* the value in the entry stands in for a variable of the operation *)
      let cur = new_var "$entry" vt false VLocal in
      Hashtbl.replace fc.vars cur.vid (VDirect (Printf.sprintf "(*%s)" p));
      let next = expr fc { e = XBin (op, { e = XVar cur; ty = vt; l = e.l }, rhs); ty = vt; l = (arg 2).a.l } in
      let nv = tmp fc vt (own fc next vt) in
      Hashtbl.remove fc.vars cur.vid;
      if needs_rc st vt then line fc "%s" (drop_stmt st vt (Printf.sprintf "(*%s)" p));
      line fc "*%s = %s;" p nv;
      unit_ ()
  | "put@Map" ->
      let fin = md 0 in
      let kt = ts fc (List.hd tys) and vt = ts fc (List.nth tys 1) in
      let k = o 1 in
      let v = o 2 in
      let lv = fin () in
      (match repr kt with
       | TInt (IInt | I64 | U64) | TDur | TBytes | TStr ->
           (* an entry that is there already, in a table nothing else holds, is found inline and its
              value replaced in place; the key given is let go, as stn_map_put would *)
           let p = fresh st "_p" in
           line fc "%s* %s = stn_unique(%s) ? (%s*)%s : NULL;" (ct fc vt) p lv (ct fc vt) (map_find_call kt lv k);
           line fc "if (%s) { %s %s *%s = %s; } else stn_map_put(&%s, &%s, &%s);" p
             (if needs_rc st kt then drop_stmt st kt k else "")
             (if needs_rc st vt then drop_stmt st vt ("*" ^ p) else "") p v lv k v
       | _ -> line fc "stn_map_put(&%s, &%s, &%s);" lv k v);
      unit_ ()
  | "entry@Map" ->
      (* the place of the value of a key that is there, in a table made unshared first; a key that
         is missing traps, as m[k] does *)
      let kt = ts fc (List.hd tys) and vt = ts fc (List.nth tys 1) in
      let fin = md 0 in
      let k = tmp fc kt (b 1) in
      let lv = fin () in
      let p = fresh st "_entry" in
      line fc "stn_map_make_unique_for_write(&%s);" lv;
      line fc "%s* %s = (%s*)%s;" (ct fc vt) p (ct fc vt) (map_find_call kt lv k);
      line fc "if (!%s) stn_trap(\"missing key\", %s, \"the Map has no entry for this key\");" p la;
      value (Printf.sprintf "(*%s)" p)
  | "add@Set" ->
      let fin = md 0 in
      let k = o 1 in
      let lv = fin () in
      line fc "stn_map_put(&%s, &%s, NULL);" lv k;
      unit_ ()
  (* ---- pools (section 12) ---- *)
  | "lit@Pool" ->
      let et = ts fc (elt ()) in
      owned (Printf.sprintf "stn_pool_new(%s, STN_POOL_STRIDE(%s), STN_POOL_OFF(%s))" (elem_ops st et) (cty st et) (cty st et))
  | "len@Pool" -> value (Printf.sprintf "((int64_t)(%s)->len)" (b 0))
  | "slots@Pool" -> value (Printf.sprintf "((int64_t)(%s)->used)" (b 0))
  | "slot@Ref" -> value (Printf.sprintf "((int64_t)(%s).slot)" (b 0))
  | "generation@Ref" -> value (Printf.sprintf "((int64_t)(%s).gen)" (b 0))
  | "add@Pool" ->
      let fin = md 0 in
      let x = o 1 in
      let lv = fin () in
      let r = fresh st "_ref" in
      line fc "stn_ref %s;" r;
      line fc "STN_POOL_ADD(&%s, %s, %s, %s);" lv (cty st (ts fc (elt ()))) x r;
      value r
  | "contains@Pool" ->
      let pv = tmp fc (arg 0).a.ty (b 0) in
      let rv = tmp fc (arg 1).a.ty (b 1) in
      value (tmp fc TBool (Printf.sprintf "((uint8_t)stn_pool_has(%s, %s, STN_POOL_STRIDE(%s), %s))" pv rv (cty st (ts fc (elt ()))) la))
  | "get@Pool" ->
      let et = ts fc (elt ()) in
      let pv = tmp fc (arg 0).a.ty (b 0) in
      let rv = tmp fc (arg 1).a.ty (b 1) in
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "if (stn_pool_has(%s, %s, STN_POOL_STRIDE(%s), %s)) {" pv rv (cty st et) la;
      let held = tmp fc et (dup_expr st et (Printf.sprintf "STN_POOL_ITEM(%s, %s, (%s).slot)" pv (cty st et) rv)) in
      let sv = construct fc t 1 [ held ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "remove@Pool" ->
      let et = ts fc (elt ()) in
      let fin = md 0 in
      let rv = tmp fc (arg 1).a.ty (b 1) in
      let lv = fin () in
      let out = fresh st "_x" and res = fresh st "_r" in
      line fc "%s %s; %s %s;" (cty st et) out (ct fc t) res;
      line fc "if (stn_pool_remove(&%s, %s, &%s, %s)) {" lv rv out la;
      let sv = construct fc t 1 [ out ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "entries@Pool" ->
      (* the (ref, element) pairs of the occupied slots as an array, for a comprehension; a for
         loop walks the pool where it is (loop_over) *)
      let et = ts fc (elt ()) in
      let pair = TTuple [ TNamed ("Ref", [ et ]); et ] in
      let pv = tmp fc (arg 0).a.ty (b 0) in
      let a = tmp fc (TArray pair) (Printf.sprintf "stn_array_new(%s, (%s)->len > 0 ? (int64_t)(%s)->len : 1)" (elem_ops st pair) pv pv) in
      let sl = fresh st "_s" in
      line fc "for (uint32_t %s = 0; %s < (%s)->used; %s++) if (STN_POOL_GEN(%s, %s) & 1) {" sl sl pv sl pv sl;
      line fc "  %s _v = STN_POOL_ITEM(%s, %s, %s);" (cty st et) pv (cty st et) sl;
      line fc "  ((%s*)%s->data)[%s->len++] = (%s){ stn_pool_ref(%s, %s, STN_POOL_STRIDE(%s)), %s };" (cty st pair) a a (cty st pair) pv sl (cty st et) (dup_expr st et "_v");
      line fc "}";
      { c = a; owned = true }
  | "remove@Map" ->
      let vt = List.nth tys 1 in
      let fin = md 0 in
      let k = tmp fc (List.hd tys) (b 1) in
      let lv = fin () in
      let out = fresh st "_x" and res = fresh st "_r" in
      line fc "%s %s; %s %s;" (cty st vt) out (ct fc t) res;
      line fc "if (stn_map_remove(&%s, &%s, &%s)) {" lv k out;
      let sv = construct fc t 1 [ out ] in
      line fc "  %s = %s;" res sv.c;
      line fc "} else {";
      let nv = construct fc t 0 [] in
      line fc "  %s = %s;" res nv.c;
      line fc "}";
      { c = res; owned = true }
  | "remove@Set" ->
      let fin = md 0 in
      let k = tmp fc (List.hd tys) (b 1) in
      let lv = fin () in
      value (tmp fc TBool (Printf.sprintf "((uint8_t)stn_map_remove(&%s, &%s, NULL))" lv k))
  | "clear@Map" | "clear@Set" ->
      let lv = m 0 in
      line fc "stn_map_clear(&%s);" lv;
      unit_ ()
  | "union@Set" | "intersection@Set" | "difference@Set" ->
      let st_ = TNamed ("Set", tys) in
      ignore (map_ops fc st_);
      let a = tmp fc st_ (b 0) in
      let bb = tmp fc st_ (b 1) in
      let f = match name with "union@Set" -> "stn_set_union" | "intersection@Set" -> "stn_set_intersection" | _ -> "stn_set_difference" in
      owned (Printf.sprintf "%s(%s, %s)" f a bb)
  | "copy@T" ->
      (* a copy that shares no block with what it was made from (section 6.2) *)
      let x = expr fc (arg 0).a in
      if boxy st t then { c = tmp fc t (deep_copy st t (borrow fc x t)); owned = true }
      else { c = tmp fc t (own fc x t); owned = true }
  | "unreachable@Str" ->
      line fc "stn_trap_str(\"unreachable\", %s, %s);" la (b 0);
      let res = fresh st "_r" in
      line fc "%s %s;" (ct fc t) res;
      line fc "memset(&%s, 0, sizeof %s);" res res;
      { c = res; owned = false }
  | "byte_at_or_end@Str" ->
      let s = hold_str fc (b 0) (arg 1).a in
      let i = tmp fc (TInt IInt) (b 1) in
      value (Printf.sprintf "stn_str_byte_at_or_end(%s, %s)" (sref fc s) i)
  | "chars@Str" -> owned (Printf.sprintf "stn_str_chars(%s, %s)" (sref fc (b 0)) (elem_ops st TChar))
  | "split@Str" -> let s, sep = b2 () in let s = sref fc s and sep = sref fc sep in owned (Printf.sprintf "stn_str_split(%s, %s, %s, %s)" s sep (elem_ops st TStr) la)
  | "join@Array" -> (
      match (arg 0).a.e with
      | XArray parts ->
          let parts = List.map (fun part ->
              let value = expr fc part in
              if not value.owned && stable_string_source fc part then tmp fc TStr value.c
              else begin
                let x = tmp fc TStr (own fc value TStr) in
                own_in fc x TStr;
                x
              end) parts in
          let sep = b 1 in
          let args = if parts = [] then "NULL" else "(StnStr[]){ " ^ String.concat ", " parts ^ " }" in
          owned (Printf.sprintf "stn_str_join_parts(%s, %d, %s)" args (List.length parts) sep)
      | _ ->
          let xs = b 0 in
          let sep = b 1 in
          owned (Printf.sprintf "stn_str_join(%s, %s)" xs sep))
  | "trim@Str" -> owned (Printf.sprintf "stn_str_trim(%s)" (sref fc (b 0)))
  | "count_in@Str" -> let s, x = b2 () in let s = sref fc s and x = sref fc x in value (Printf.sprintf "stn_str_count(%s, %s)" s x)
  | "replace_in@Str" ->
      let s = hold_str fc (b 0) { (arg 1).a with e = XTuple [ (arg 1).a; (arg 2).a ] } in
      let x = hold_str fc (b 1) (arg 2).a in
      let y = b 2 in
      owned (Printf.sprintf "stn_str_replace(%s, %s, %s)" (sref fc s) (sref fc x) (sref fc y))
  | "to_upper@Str" -> owned (Printf.sprintf "stn_str_case(%s, 1)" (sref fc (b 0)))
  | "to_lower@Str" -> owned (Printf.sprintf "stn_str_case(%s, 0)" (sref fc (b 0)))
  | "find_or_end@Str" ->
      (* both strings are held against the code of what follows them *)
      let s = hold_str fc (b 0) { (arg 1).a with e = XTuple [ (arg 1).a; (arg 2).a ] } in
      let x = hold_str fc (b 1) (arg 2).a in
      let from = tmp fc (TInt IInt) (b 2) in
      value (Printf.sprintf "stn_str_find(%s, %s, %s)" (sref fc s) (sref fc x) from)
  | "contains@Str" -> let s, x = b2 () in let s = sref fc s and x = sref fc x in value (Printf.sprintf "stn_str_contains(%s, %s)" s x)
  | ("starts_with@Str" | "ends_with@Str") ->
      let prefix = name = "starts_with@Str" in
      (match (arg 1).a.e with
       | XLit (LStr literal) ->
           let s = sref fc (b 0) in
           let n = String.length literal in
           let offset = if prefix then "" else Printf.sprintf " + (stn_str_len(*%s) - %d)" s n in
           let data = Printf.sprintf "(stn_str_ptr(%s)%s)" s offset in
           let cmp at width =
             let bytes = c_string (String.sub literal at width) in
             if width = 2 || width = 4 || width = 8 then
               let bits = width * 8 in
               Printf.sprintf "(stn_load_u%d(%s + %d) == stn_load_u%d(%s))" bits data at bits bytes
             else Printf.sprintf "(memcmp(%s + %d, %s, %d) == 0)" data at bytes width
           in
           (* Two fixed-width, overlapping comparisons avoid a libc call
              for short literals between the native comparison widths. *)
           let same =
             if n <= 1 || n > 16 then cmp 0 n
             else
               let width = if n < 4 then 2 else if n < 8 then 4 else 8 in
               if n = width then cmp 0 width
               else Printf.sprintf "(%s & %s)" (cmp 0 width) (cmp (n - width) width)
           in
           if n >= 1 && n <= 8 then begin
             (* a literal of up to eight bytes is compared as one word: the first or last eight
                bytes of the string, read from its words when it is inline *)
             let w = ref 0L in
             for i = n - 1 downto 0 do w := Int64.logor (Int64.shift_left !w 8) (Int64.of_int (Char.code literal.[i])) done;
             if prefix then
               let mask = if n = 8 then "UINT64_MAX" else Printf.sprintf "UINT64_C(0x%Lx)" (Int64.sub (Int64.shift_left 1L (8 * n)) 1L) in
               value (Printf.sprintf "stn_str_starts8(%s, %d, %s, UINT64_C(0x%Lx))" s n mask !w)
             else value (Printf.sprintf "stn_str_ends8(%s, %d, UINT64_C(0x%Lx))" s n !w)
           end else
           value (Printf.sprintf "(stn_str_len(*%s) >= %d && %s)" s n same)
       | _ ->
           let s, p = b2 () in
           let s = sref fc s and p = sref fc p in
           value (Printf.sprintf "stn_str_%s(%s, %s)" (if prefix then "starts_with" else "ends_with") s p))
  | "repeat@Str" ->
      (* the string is settled before the count is evaluated, which may assign it *)
      let held = hold_str fc (b 0) (arg 1).a in
      let n = tmp fc (TInt IInt) (expr fc (arg 1).a).c in
      let s = sref fc held in owned (Printf.sprintf "stn_str_repeat(%s, %s, %s)" s n la)
  | "to_radix_in@Int" -> let x = b 0 in let r = b 1 in owned (Printf.sprintf "stn_int_to_radix(%s, %s)" x r)
  | "fixed_text@Int" -> let x = b 0 in let d = b 1 in let ng = b 2 in owned (Printf.sprintf "stn_fixed_text(%s, %s, %s)" x d ng)
  | "parse_int@Str" | "parse_float@Str" | "parse_radix_in@Str" ->
      let s = sref fc (b 0) in
      let is_int = name <> "parse_float@Str" in
      let call = match name with
        | "parse_int@Str" -> Printf.sprintf "stn_parse_int(%s, &" s
        | "parse_radix_in@Str" -> Printf.sprintf "stn_parse_radix(%s, %s, &" s (b 1)
        | _ -> Printf.sprintf "stn_parse_float(%s, &" s in
      let out = fresh st "_v" in
      line fc "%s %s;" (if is_int then "int64_t" else "double") out;
      let rcv = tmp fc (TInt IInt) (Printf.sprintf "%s%s)" call out) in
      let pe = TNamed ("ParseError", []) in
      ignore (err_id st pe);
      line fc "if (%s) {" rcv;
      fc.ind <- fc.ind + 1;
      let sd = tmp fc TStr (dup_expr st TStr ("(*" ^ s ^ ")")) in
      let inv = construct fc pe 0 [ sd ] in
      let oor = construct fc pe 1 [ sd ] in
      let ev = fresh st "_e" in
      line fc "StnError %s = errmake_%s(%s == 1 ? %s : %s);" ev (mangle pe) rcv inv.c oor.c;
      apply_convs fc convs ev;
      propagate fc ev;
      fc.ind <- fc.ind - 1;
      line fc "}";
      value out
  | "sqrt@Float" | "sin@Float" | "cos@Float" | "tan@Float" | "exp@Float" | "log@Float" | "floor@Float" | "ceil@Float" ->
      let f = String.sub name 0 (String.index name '@') in
      value (Printf.sprintf "%s(%s)" f (b 0))
  | "abs@Float" -> value (Printf.sprintf "fabs(%s)" (b 0))
  | "pow@Float" -> let x = b 0 in let y = b 1 in value (Printf.sprintf "pow(%s, %s)" x y)
  | "abs@Int" ->
      let x = tmp fc (TInt IInt) (b 0) in
      line fc "if (%s == INT64_MIN) stn_overflow(%s);" x la;
      value (Printf.sprintf "(%s < 0 ? -%s : %s)" x x x)
  | _ -> unsupported e.l "built-in %s is not implemented in the C backend" name

(* ---------- function instances ---------- *)
let rec compile_instance st cname uname tys =
  match Hashtbl.find_opt spec_bounds cname with
  | Some bounded ->
      let tf = Hashtbl.find st.prog.fns uname in
      instance_bounds := List.map (fun (i, b) -> ((List.nth tf.fparams i).vid, b)) bounded;
      Fun.protect ~finally:(fun () -> instance_bounds := [])
        (fun () -> compile_producers st cname uname tys)
  | None -> compile_producers st cname uname tys

and compile_producers st cname uname tys =
  match Hashtbl.find_opt spec_producers cname with
  | Some fed ->
      let tf = Hashtbl.find st.prog.fns uname in
      let vids = List.map (fun (i, p) -> let v = (List.nth tf.fparams i).vid in Hashtbl.replace known_producer v p; v) fed in
      Fun.protect ~finally:(fun () -> List.iter (Hashtbl.remove known_producer) vids)
        (fun () -> compile_codes st cname uname tys)
  | None -> compile_codes st cname uname tys

and compile_codes st cname uname tys =
  match Hashtbl.find_opt spec_codes cname with
  | Some known ->
      (* the parameters given a closure with known code call that code by name *)
      let tf = Hashtbl.find st.prog.fns uname in
      let vids = List.map (fun (i, c) -> let v = (List.nth tf.fparams i).vid in Hashtbl.replace known_code v c; v) known in
      Fun.protect ~finally:(fun () -> List.iter (Hashtbl.remove known_code) vids)
        (fun () -> compile_instance_of st cname uname tys)
  | None -> compile_instance_of st cname uname tys

and compile_instance_of st cname uname tys =
  st.compiling := cname;
  region_entry := Hashtbl.mem region_names cname;
  Fun.protect ~finally:(fun () -> region_entry := false) (fun () -> compile_instance_body st cname uname tys)

and compile_instance_body st cname uname tys =
  let tf = Hashtbl.find st.prog.fns uname in
  Ranges.ensure st.prog tf;
  let sg = tf.fsig in
  let sub = List.combine (List.map fst sg.stparams) tys in
  (* a yielding function run through as a plain one: it gives nothing back but how it ended *)
  let each = Hashtbl.mem each_names cname in
  let ret = if each then TUnit else subst sub sg.sret in
  let can_fail = each || sig_can_fail sg in
  let params = List.mapi (fun i ((v : var), (m, _, t, _)) -> (v, (if Hashtbl.mem st.demoted (uname, i) then MBorrow else m), subst sub t))
      (List.combine tf.fparams sg.sparams) in
  let plist = List.map (fun (v, m, t) -> param_decl st m t (var_name v)) params in
  let lend = sg.slend <> None in
  (* a lend function takes its borrowed parameters by address too, and returns a pointer *)
  let plist =
    if lend then List.map (fun (v, m, t) -> match m with MBorrow -> Printf.sprintf "%s* %s" (cty st t) (var_name v) | _ -> param_decl st m t (var_name v)) params
    else plist
  in
  let header =
    if each then Printf.sprintf "static uint8_t %s(%sStnEach _body, void* _env, StnError* _err)" cname (String.concat "" (List.map (fun p -> p ^ ", ") plist))
    else if lend then Printf.sprintf "static inline %s* %s(%s)" (cty st ret) cname (if plist = [] then "void" else String.concat ", " plist)
    else if can_fail then
      Printf.sprintf "static inline uint8_t %s(%s* _out, StnError* _err%s)" cname (cty st ret) (String.concat "" (List.map (fun p -> ", " ^ p) plist))
    (* inline is a hint: the C compiler weighs a body full of overflow checks as large,
       and small Starnite functions would otherwise stay calls in hot loops *)
    else Printf.sprintf "static inline %s %s(%s)" (cty st ret) cname (if plist = [] then "void" else String.concat ", " plist)
  in
  pr st.protos "%s;\n" header;
  let b = Buffer.create 4096 in
  let fc = { st; b; ind = 1; sub; frames = []; can_fail; ret; vars = Hashtbl.create 32; self_struct = None; cached = Hashtbl.create 4; natural_max = Hashtbl.create 4; unique_arrays = []; loop_indices = []; checked_ranges = []; unchecked_pops = []; lend = sg.slend } in
  List.iter (fun (v, b) -> Hashtbl.replace fc.natural_max v b) !instance_bounds;
  (* A C compiler guesses how often each block runs, and treats the late arms of a long chain of
     tests as cold: a loop inlined there is then compiled for size, without the conditional moves
     it would get anywhere else. Every Starnite function is compiled for speed instead. *)
  (* main is left out: it runs once, and made hot it has the whole program inlined into it, where
     the C compiler loses what the restrict parameters of the functions it inlines said (the
     spectral-norm benchmark ran 2.1 times as long) *)
  let is_main = match st.prog.main with Some m -> m = uname | None -> false in
  st.marking := sg.smods <> [] || st.explain || st.profile;
  st.marks := []; st.excused := []; Hashtbl.reset st.from_take; st.trusted := [];
  st.cur := (sg.sloc, "this function");
  stmt_loc := None;
  (* a function is not written in place inside its own code: its variables are named once *)
  inl_open := [ uname ]; inl_stack := []; inl_ctx := None; each_fn := None; each_bodies := []; try_skip := [];
  (* what verify.ml reads of a noalloc or inplace function, once its code is written *)
  let looped = ref false in   (* the function was generated as a destination-passing loop *)
  let record () =
    if (sg.smods <> [] || st.explain) && not !region_entry then begin
      let mine l = List.filter_map (fun (b', a, x, y, z) -> if b' == b then Some (a, x, y, z) else None) l in
      (* a function with type parameters is checked in each form the program uses, and named so *)
      let plain = if sg.sdisplay = "" then sg.sname else sg.sdisplay in
      let display = if tys = [] then plain else Printf.sprintf "%s[%s]" plain (String.concat ", " (List.map show_ty tys)) in
      st.records := { Verify.cname; display; mods = sg.smods; floc = sg.sloc; text = Buffer.contents b;
                      marks = List.rev (mine !(st.marks));
                      excused = List.filter_map (fun (b', lo, hi) -> if b' == b then Some (lo, hi) else None) !(st.excused);
                      stray = Option.map (fun (x : texpr) -> x.l) (stray_self_call (fun (g, gtys) -> inst_name g gtys = cname) (called st sub) (fun g -> reaches st g cname)
                                                                       (fun x -> !looped && dps_field fc cname params x <> None) tf.fbody walk_texpr) } :: !(st.records)
    end;
    st.names := (cname, (if sg.sdisplay = "" then sg.sname else sg.sdisplay)) :: !(st.names);
    st.marking := false in
  u_reset ();
  u_returns := u_ret_unique uname sg && boxy st ret;
  u_cur_fn := uname; u_declared := sg.sruniq;
  note_self_sliced st tf.fbody;
  st.movable := [];
  note_moves st (List.filter_map (fun (v, m, _) -> if m = MTake then Some v else None) params) tf.fbody;
  let yields = List.mem "yield" sg.smods && not each in
  if yields then gen_mode := Some { gbuf = b; gfields = []; gstates = 0; grel = [] }
  else pr b "%s%s%s {\n" (if is_main then "" else "STN_HOT ")
      (* a small function that is handed a closure is written into its callers (see Escape) *)
      (if (not st.debug) && (not is_main) && (not lend) && Escape.inline_hint uname && stacks_on () then "__attribute__((always_inline)) " else "")
      header;
  let body_start = Buffer.length b in
  (* the entry main calls this through, if it loops: the same parameters, hot, never inlined *)
  if not (is_main || lend || yields || each || !region_entry) then begin
    let entry = entry_name cname in
    let names = List.map (fun (v, _, _) -> var_name v) params in
    let args = String.concat ", " ((if can_fail then [ "_out"; "_err" ] else []) @ names) in
    let eheader =
      if can_fail then Printf.sprintf "static uint8_t %s(%s* _out, StnError* _err%s)" entry (cty st ret) (String.concat "" (List.map (fun p -> ", " ^ p) plist))
      else Printf.sprintf "static %s %s(%s)" (cty st ret) entry (if plist = [] then "void" else String.concat ", " plist) in
    Hashtbl.replace st.entry_defs cname
      (Printf.sprintf "STN_NOINLINE %s;\n" eheader,
       Printf.sprintf "STN_HOT STN_NOINLINE %s { return %s(%s); }\n" eheader cname args)
  end;
  st.in_main := is_main;
  push fc FFun;
  Hashtbl.reset code_locals;
  List.iter
    (fun (v, m, t) ->
      let n = var_name v in
      match m with
      | MMut -> Hashtbl.replace fc.vars v.vid (VPtr n)
      | MTake ->
          if v.vcell then begin
            let cn = cell_type st t in
            let c = n ^ "_cell" in
            let kind = new_cell fc v cn c n in
            Hashtbl.replace fc.vars v.vid (VCell (c, t));
            (List.hd fc.frames).owned <- (c, TNamed (kind, [ t ])) :: (List.hd fc.frames).owned
          end else begin
            Hashtbl.replace fc.vars v.vid (VDirect n);
            if needs_rc st t then own_in fc n t
          end
      | MBorrow ->
          if v.vcell then begin
            let cn = cell_type st t in
            let c = n ^ "_cell" in
            let kind = new_cell fc v cn c (dup_expr st t n) in
            Hashtbl.replace fc.vars v.vid (VCell (c, t));
            (List.hd fc.frames).owned <- (c, TNamed (kind, [ t ])) :: (List.hd fc.frames).owned
          end else begin
            Hashtbl.replace fc.vars v.vid (if lend then VPtr n else VDirect n);
            match repr t with
            | TFn _ when not (lend || yields || each) ->
                line fc "void* %s_code = %s->code;" n n;
                Hashtbl.replace code_locals n ()
            | _ -> ()
          end)
    params;
  (* the parameters that are handed a value with no other holder (section 6.2) *)
  if not lend then
    List.iteri (fun i (((v : var), m, _), need) ->
        u_declare fc v;
        if need then begin
          u_add fc v;
          (match List.nth (u_soft uname sg) i with Some key -> Hashtbl.replace u_dps_soft v.vid key | None -> ());
          if Hashtbl.mem u_vars v.vid then begin
            if m = MMut then Hashtbl.replace u_must v.vid v.vname else Hashtbl.replace u_dps_needs v.vid ()
          end else if m = MMut then
            (* callers go by the signature, so what cannot be followed cannot be promised *)
            raise (Syntax.Error ("E0608", sg.sloc, Printf.sprintf
              "'%s' is declared 'mut %s: unique', and a function inside this one captures it, so the compiler cannot tell that it stays unique" v.vname v.vname))
        end)
      (List.combine params (u_needs fc uname sg tys));
  if yields then begin
    let g = match !gen_mode with Some g -> g | None -> assert false in
    let item = match repr ret with TNamed ("Iter", t :: _) -> t | _ -> assert false in
    (* released before it was ever asked for a value, the function drops the parameters it owns *)
    let before = Buffer.length b in
    drop_until fc (fun _ -> false);
    g.grel <- (0, Buffer.sub b before (Buffer.length b - before)) :: g.grel;
    Buffer.truncate b before;
    push fc FStmt;
    u_scan fc ~deep:true (Some tf.fbody);
    discard fc tf.fbody;
    pop fc;
    pop fc;
    gen_mode := None;
    let pnames = List.map (fun (v, _, _) -> var_name v) params in
    let body, fields = gen_settle g (Buffer.sub b body_start (Buffer.length b - body_start)) pnames in
    Buffer.truncate b 0;
    (* a name that stands for a field must not also be the name of a member of something else *)
    List.iter (fun (_, nme) ->
        let hit pre = let pat = pre ^ nme in
          let ln = String.length pat and bl = String.length body in
          let rec at i = i + ln <= bl && ((String.sub body i ln = pat && (i + ln = bl || not (let c = body.[i + ln] in c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')))) || at (i + 1)) in
          at 0 in
        if hit "." || hit "->" then failwith ("cgen: a local of a yielding function is named as a member: " ^ nme)) fields;
    let frame = "genframe_" ^ cname in
    pr st.typedefs "struct %s { StnIter h; %s %s };\n" frame
      (String.concat " " (List.map (fun (v, _, t) -> Printf.sprintf "%s %s;" (cty st t) (var_name v)) params))
      (String.concat " " (List.filter_map (fun (t, nme) -> if List.mem nme pnames then None else Some (Printf.sprintf "%s %s;" t nme)) fields));
    let names = pnames @ List.filter (fun nme -> not (List.mem nme pnames)) (List.map snd fields) in
    (* the code is in _step, which a loop that knows the function calls by name, so that the C
       compiler can write it into the loop; _resume is the same behind a pointer *)
    pr st.protos "static inline uint8_t %s_step(StnIter* _it, void* _outv);\nstatic uint8_t %s_resume(StnIter* _it, void* _outv);\nstatic void %s_release(void* _p);\n" cname cname cname;
    List.iter (fun nme -> pr b "#define %s (_f->%s)\n" nme nme) names;
    (* a small body is written into each loop that calls it by name, whatever clang judges *)
    pr b "STN_HOT %sstatic inline uint8_t %s_step(StnIter* _it, void* _outv) {\n"
      (if String.length body <= 4000 then "STN_STEP_INLINE " else "") cname;
    pr b "  struct %s* _f = (struct %s*)_it; %s* _out = (%s*)_outv; (void)_out;\n" frame frame (cty st item) (cty st item);
    pr b "  switch (_f->h.state) { case 0: break;%s default: return 0; }\n"
      (String.concat "" (List.init g.gstates (fun i -> Printf.sprintf " case %d: goto _y%d;" (i + 1) (i + 1))));
    Buffer.add_string b body;
    pr b "  _gen_done:;\n  _f->h.state = -1;\n  return 0;\n}\n";
    pr b "STN_HOT static uint8_t %s_resume(StnIter* _it, void* _outv) { return %s_step(_it, _outv); }\n" cname cname;
    (* the parameters it only reads were counted once more for it when it was made *)
    let lent = String.concat " " (List.filter_map (fun (v, m, t) -> if m = MBorrow && needs_rc st t then Some (drop_stmt st t (var_name v)) else None) params) in
    pr b "static void %s_release(void* _p) {\n  struct %s* _f = (struct %s*)_p;\n  switch (_f->h.state) {\n%s  default: break;\n  }\n  %s\n  stn_free(_p);\n}\n"
      cname frame frame
      (String.concat "" (List.map (fun (k, drops) -> Printf.sprintf "  case %d: {\n%s  } break;\n" k drops) (List.rev g.grel)))
      lent;
    List.iter (fun nme -> pr b "#undef %s\n" nme) names;
    (* the function the program calls only makes the frame *)
    pr b "%s {\n  struct %s* _f = (struct %s*)stn_alloc(sizeof(struct %s));\n  _f->h.resume = %s_resume; _f->h.release = %s_release; _f->h.state = 0;\n  _f->h.active = NULL; _f->h.parent = NULL; _f->h.delegate = NULL;\n" header frame frame frame cname cname;
    List.iter (fun (v, m, t) ->
        let nme = var_name v in
        pr b "  _f->%s = %s;\n" nme (if m = MBorrow then dup_expr st t nme else nme)) params;
    pr b "  return &_f->h;\n}\n\n";
    fc.frames <- [];
    st.in_main := false;
    record ();
    Buffer.add_buffer st.funcs b
  end else
  if each then begin
    each_fn := Some b;
    push fc FStmt;
    u_scan fc ~deep:true (Some tf.fbody);
    discard fc tf.fbody;
    pop fc;
    pop fc;
    each_fn := None;
    line fc "return 0;";
    pr b "}\n\n";
    fc.frames <- [];
    st.in_main := false;
    record ();
    Buffer.add_buffer st.funcs b
  end else
  if lend then begin
    (* every path ends in a lend statement, which returns; the checker proved it *)
    discard fc tf.fbody;
    pop fc;
    line fc "stn_trap(\"unreachable\", __FILE__, __LINE__, 0, \"a lend function ended without lend\");";
    pr b "}\n\n";
    record ();
    Buffer.add_buffer st.funcs b
  end else if sg.smodule = "core" && sg.sdisplay = "sort_by" && List.length params = 2 && List.length tys = 1
              && Hashtbl.mem code_locals (var_name (let (v, _, _) = List.nth params 1 in v)) then begin
    (* The prelude's sort_by, as a merge sort in C for the element type: the elements are moved as
       they are, bytes and all, since every one stays in the array and nothing is held twice when it
       ends; the counts are left alone. See sortby_helper. *)
    let elt = List.hd tys in
    let helper = sortby_helper st elt in
    let xs = let (v, _, _) = List.nth params 0 in var_name v in
    let before = let (v, _, _) = List.nth params 1 in var_name v in
    let c = cty st elt in
    line fc "size_t _n = (size_t)(*%s)->len;" xs;
    line fc "if (_n > 1) {";
    line fc "  stn_array_make_unique(%s);" xs;
    line fc "  %s* _buf = (%s*)stn_sort_buffer(_n, sizeof(%s));" c c c;
    line fc "  StnError _e;";
    line fc "  uint8_t _failed = %s((%s*)(*%s)->data, _n, _buf, %s, %s_code, &_e);" helper c xs before before;
    line fc "  stn_sort_buffer_free(_buf);";
    if can_fail then line fc "  if (_failed) { *_err = _e; return 1; }"
    else line fc "  if (_failed) stn_trap(\"unhandled failure\", __FILE__, __LINE__, 0, \"a failure reached a function that cannot fail\");";
    line fc "}";
    if can_fail then line fc "*_out = 0;\n  return 0;" else line fc "return 0;";
    fc.frames <- [];
    pr b "}\n\n";
    st.in_main := false;
    record ();
    Buffer.add_buffer st.funcs b
  end else if (not can_fail) && (not !region_entry) && List.for_all (fun ((v : var), m, _) -> m <> MMut && not v.vcell) params
            && dps_body fc cname params tf.fbody then begin
    looped := true;
    (* the body runs again on each turn, with the parameters the turn before gave it *)
    u_scan fc ~deep:true (Some tf.fbody);
    u_depth := 1;
    (* a function that returns a constructor holding a call of itself runs as a loop (section 9.5) *)
    line fc "%s _res;" (cty st ret);
    line fc "%s* _dst = &_res;" (cty st ret);
    st.dps := Some ("_dst", fc.b, dps_tail fc cname params "_dst");
    (* a turn is a jump to this label, not a continue: a call that becomes a turn may be inside a
       loop of the program, whose next turn a continue would start *)
    line fc "stn_dps_turn: {";
    fc.ind <- fc.ind + 1;
    dps_tail fc cname params "_dst" tf.fbody;
    fc.ind <- fc.ind - 1;
    line fc "}";
    line fc "stn_trap(\"unreachable\", __FILE__, __LINE__, 0, \"a function ended without a value\");";
    st.dps := None;
    fc.frames <- [];
    pr b "}\n\n";
    st.in_main := false;
    record ();
    Buffer.add_buffer st.funcs b
  end else begin
  push fc FStmt;
  u_scan fc ~deep:false (Some tf.fbody);
  let x = expr fc tf.fbody in
  u_result fc tf.fbody;
  let never = repr (ts fc tf.fbody.ty) = TNever in
  let rv = if never then "0" else own fc x tf.fbody.ty in
  let f = List.hd fc.frames in
  fc.frames <- List.tl fc.frames;
  let r = tmp fc ret rv in
  emit_drops fc f;
  pop fc;
  if can_fail then (line fc "*_out = %s;" r; line fc "return 0;") else line fc "return %s;" r;
  pr b "}\n\n";
  st.in_main := false;
  record ();
  Buffer.add_buffer st.funcs b;
  if not (is_main || st.debug) then self_copies st cname header (Buffer.contents b)
  end

(* A small function that calls itself, other than as its last act, is written out four times, each
   calling the next and the last the first. GCC writes such a function into itself a few levels
   deep, which saves most of the calls; Clang never writes a function into itself, but it does
   write in the next of the copies, which comes to the same. GCC is given the one function, which
   it runs a little faster than the copies. *)
and self_copies st cname header text =
  let n = String.length text and k = String.length cname in
  let ident c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' in
  (* where the name is a call: not part of a longer name, and followed by its arguments *)
  let calls =
    let rec go i acc =
      if i + k + 1 > n then List.rev acc
      else if String.sub text i k = cname && text.[i + k] = '(' && (i = 0 || not (ident text.[i - 1])) then go (i + k) (i :: acc)
      else go (i + 1) acc in
    go 0 [] in
  let has s = let m = String.length s in
    let rec go i = i + m <= n && (String.sub text i m = s || go (i + 1)) in go 0 in
  match calls with
  | _ :: (_ :: _ as inner) when n <= 1600 && List.length inner <= 2 && not (has "\n  static ") ->
      let copies = 4 in
      let name j = if j = 0 then cname else Printf.sprintf "%s_r%d" cname j in
      let rename_in s with_ = (* the header's name only *)
        let i = (let rec go i = if String.sub s i k = cname && s.[i + k] = '(' then i else go (i + 1) in go 0) in
        String.sub s 0 i ^ with_ ^ String.sub s (i + k) (String.length s - i - k) in
      pr st.protos "#if defined(__clang__)\n";
      for j = 1 to copies - 1 do pr st.protos "%s;\n" (rename_in header (name j)) done;
      pr st.protos "#endif\n";
      let copy j =
        (* the header keeps its own name, every call names the next copy *)
        let b = Buffer.create n in
        let header_at = List.hd calls in
        let last = List.fold_left (fun pos i ->
            Buffer.add_string b (String.sub text pos (i - pos));
            Buffer.add_string b (if i = header_at then name j else name ((j + 1) mod copies));
            i + k) 0 calls in
        Buffer.add_string b (String.sub text last (n - last));
        let c = Buffer.contents b in
        (* the copies after the first are written into the one that calls them: Clang otherwise
           leaves a copy as a call when the function calls itself twice, as a walk of a tree does *)
        if j = 0 then c else
          let at = (let m = String.length c in let pre = "static inline " in let q = String.length pre in
                    let rec go i = if i + q > m then -1 else if String.sub c i q = pre then i else go (i + 1) in go 0) in
          if at < 0 then c else
            String.sub c 0 at ^ "static inline __attribute__((always_inline)) " ^ String.sub c (at + 14) (String.length c - at - 14) in
      (* the function written already calls itself: it is replaced by the first copy *)
      Buffer.truncate st.funcs (Buffer.length st.funcs - n);
      Buffer.add_string st.funcs "#if defined(__clang__)\n";
      for j = 0 to copies - 1 do Buffer.add_string st.funcs (copy j) done;
      Buffer.add_string st.funcs "#else\n";
      Buffer.add_string st.funcs text;
      Buffer.add_string st.funcs "#endif\n"
  | _ -> ()

let () =
  request_instance :=
    fun st uname tys ->
      let cname = inst_name uname tys in
      if not (Hashtbl.mem st.instances cname) then begin
        Hashtbl.replace st.instances cname ();
        (* A function that calls itself at a larger type, which calls itself at a larger one
           still, has no last instance: `grow[T]` calling `grow[Array[T]]`. It is refused when the
           instances that led to this one include the same function sixteen times over, each at
           smaller type arguments than the next. A chain of asking is what is counted: any number
           of instances, and types of any size, written in the program are not growth. *)
        let size = List.fold_left (fun n t -> n + type_size t) 0 tys in
        let rec grown from count at_most =
          match Hashtbl.find_opt st.asked_by from with
          | Some (u, sz, parent) ->
              if u = uname && sz < at_most then grown parent (count + 1) sz else grown parent count at_most
          | None -> count in
        if grown !(st.compiling) 0 size >= 16 then begin
          let sg = (Hashtbl.find st.prog.fns uname).fsig in
          raise (Syntax.Error ("E0231", sg.sloc,
                               Printf.sprintf "'%s' is used at a type that it reaches from itself at a smaller one, again and again: it would need forms without end (the last asked for is %s[%s])"
                                 sg.sdisplay sg.sdisplay (String.concat ", " (List.map show_ty tys))))
        end;
        Hashtbl.replace st.asked_by cname (uname, size, !(st.compiling));
        Queue.add (cname, uname, tys) st.queue
      end;
      cname

(* stn_show_error: the text of any error value, for main (section 5.4) *)
let emit_show_error st =
  let b = Buffer.create 1024 in
  pr b "static StnStr stn_show_error(StnError e) {\n  switch (e.type_id) {\n";
  let seen = Hashtbl.create 8 in
  let rec loop () =
    let pending = Hashtbl.fold (fun k (id, t) acc -> if Hashtbl.mem seen k then acc else (k, id, t) :: acc) st.errtypes [] in
    if pending <> [] then begin
      List.iter
        (fun (k, id, t) ->
          Hashtbl.replace seen k ();
          let fc = { st; b = Buffer.create 64; ind = 0; sub = []; frames = []; can_fail = false; ret = TStr; vars = Hashtbl.create 1; self_struct = None; cached = Hashtbl.create 4; natural_max = Hashtbl.create 4; unique_arrays = []; loop_indices = []; checked_ranges = []; unchecked_pops = []; lend = None } in
          pr b "    case %d: return %s;\n" id (show_call fc t (err_val st t "e")))
        pending;
      loop ()
    end
  in
  loop ();
  pr b "    default: return stn_str_new(\"error\", 5);\n  }\n}\n";
  b

(* Demoting take to borrow (section 9.4). A take parameter that its function only reads is passed
   as a read-only one: the caller keeps its reference, and no count is updated for the call. It
   applies to a private function called only by name: not exported, not main, not a method of an
   impl, not used as a value, since each of those has callers that go by the signature as written.
   A parameter is only read when every occurrence of it, and of the variables a match on it binds,
   is a field or element read, an operand, the subject of a match or of a for, or an argument to a
   read-only parameter or to a take parameter that is itself demoted. Whatever stores it, returns
   it, binds it or captures it needs the reference a take parameter brings. The sets are found
   together, starting from every candidate and removing those that fail, until none does.

   Left alone: a function with a mut parameter, through which the caller's variable could change
   under the borrow; and a function that returns a constructor holding a call of itself, which
   runs as a loop (section 9.5) whose turns pass new values to take parameters, something a
   read-only parameter cannot be given. *)
let note_demotions st =
  let prog = st.prog in
  let methods = Hashtbl.create 32 and valued = Hashtbl.create 32 in
  List.iter (fun (im : impl_info) -> List.iter (fun (_, g) -> Hashtbl.replace methods g ()) im.imethods_) prog.impls;
  let bodies =
    Hashtbl.fold (fun _ (f : tfn) acc -> f.fbody :: acc) prog.fns []
    @ List.map (fun (_, b, _, _, _) -> b) prog.tests @ List.map (fun (l : lambda) -> l.lbody) prog.lambdas in
  List.iter (walk_texpr (fun (x : texpr) -> match x.e with XFnRef (u, _) -> Hashtbl.replace valued u () | _ -> ()) (fun _ -> ())) bodies;
  let loop_shaped u (body : texpr) =
    let is_self (x : texpr) = match x.e with XCall (CFn (g, _), _, _) -> g = u | _ -> false in
    let found = ref false in
    let rec tail (x : texpr) = match x.e with
      | XIf (_, a, b) -> tail a; tail b
      | XMatch (_, arms) -> List.iter (fun a -> tail a.body) arms
      | XBlock (_, v) -> tail v
      | XVariant (_, _, _, fs) -> if List.exists is_self fs then found := true
      | _ -> () in
    tail body;
    walk_texpr (fun _ -> ()) (fun s -> match s.st with SReturn x -> tail x | _ -> ()) body;
    !found in
  let candidates = ref [] in
  Hashtbl.iter (fun u (f : tfn) ->
      let sg = f.fsig in
      if not sg.sexport && prog.main <> Some u && sg.slend = None && not (List.mem "yield" sg.smods) && not (Hashtbl.mem methods u) && not (Hashtbl.mem valued u)
         && not (List.exists (fun (m, _, _, _) -> m = MMut) sg.sparams) && not (loop_shaped u f.fbody) then
        List.iteri (fun i ((v : var), (m, _, _, _)) ->
            if m = MTake && not v.vcell && not v.vcaptured && not (try List.nth sg.suniq i with _ -> false) then candidates := (u, i, v, f.fbody) :: !candidates)
          (List.combine f.fparams sg.sparams)) prog.fns;
  List.iter (fun (u, i, _, _) -> Hashtbl.replace st.demoted (u, i) ()) !candidates;
  let only_read (v : var) (body : texpr) =
    let derived = Hashtbl.create 8 in
    Hashtbl.replace derived v.vid ();
    let ok = ref true in
    let rec root (x : texpr) = match x.e with
      | XVar w -> Hashtbl.mem derived w.vid
      | XField (b, _, _) | XTupleGet (b, _) -> root b
      | _ -> false in
    let rec bound = function
      | TPVar w -> Hashtbl.replace derived w.vid ()
      | TPVariant (_, _, _, ps) | TPStruct (_, _, ps) | TPTuple ps | TPArray (ps, _) -> List.iter bound ps
      | TPErrType (_, p) -> bound p
      | TPWild | TPLit _ -> () in
    let captures (lam : lambda) = if List.exists (fun (w : var) -> Hashtbl.mem derived w.vid) lam.lcaps then ok := false in
    (* read: the value of x is looked at where it stands, and not kept *)
    let rec go read (x : texpr) =
      match x.e with
      | XVar w -> if Hashtbl.mem derived w.vid && not read then ok := false
      | XLit _ | XNone | XFnRef _ -> ()
      | XField (b, _, _) | XTupleGet (b, _) -> go true b
      | XIndex (a, i) -> go true a; go true i
      | XSlice (a, lo, hi) -> go true a; go true lo; go true hi
      | XBin (_, a, b) -> go true a; go true b
      | XNeg a | XNot a | XConv a -> go true a
      | XFStr parts -> List.iter (go true) parts
      | XCall (cl, args, _) ->
          (match cl with CClosure f -> go true f | _ -> ());
          List.iteri (fun i a ->
              match a.amode, cl with
              | MBorrow, _ -> go true a.a
              | MTake, CFn (g, _) when Hashtbl.mem st.demoted (g, i) -> go true a.a
              | _ -> go false a.a) args
      | XIf (c, a, b) -> go true c; go read a; go read b
      | XBlock (ss, value) -> List.iter stmt ss; go read value
      | XMatch (s, arms) ->
          go true s;
          if root s then List.iter (fun a -> bound a.pat) arms;
          List.iter (fun a -> Option.iter (go true) a.guard; go read a.body) arms
      | XLambda lam -> captures lam; go false lam.lbody
      | XTuple es | XArray es | XStruct (_, _, es) | XVariant (_, _, _, es) -> List.iter (go false) es
      | XTry a | XFail a | XPack a -> go false a
      | XComp (b, cs) ->
          go false b;
          List.iter (fun cp ->
              (match cp.csrc with IRange (a, b) -> go true a; go true b | IArray (a, _) -> go true a);
              Option.iter (go true) cp.ccond) cs
    and stmt (s : tstmt) =
      match s.st with
      | SLet (_, e) | SVar (_, e) | SReturn e | SLend e | SYield e | SCheck e -> go false e
      | SExpr e | SAssert (e, _) | SAssertFails (_, e) -> go true e
      | SAssign (p, e) ->
          if Hashtbl.mem derived p.root.vid then ok := false;
          Option.iter (go false) p.via;
          List.iter (function PIndex i -> go true i | _ -> ()) p.path;
          go false e
      | SBreak | SContinue -> ()
      | SWhile (c, b) -> go true c; go true b
      | SFor (_, it, b) ->
          (match it with IRange (a, b) -> go true a; go true b | IArray (a, _) -> go true a);
          go true b
      | SLocalFn (_, lam) -> captures lam; go false lam.lbody
    in
    go false body;
    !ok in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun (u, i, v, body) ->
        if Hashtbl.mem st.demoted (u, i) && not (only_read v body) then (Hashtbl.remove st.demoted (u, i); changed := true)) !candidates
  done

(* the generated functions that verify.ml reads: helpers, functions, and the entries main calls *)
let verify_text st =
  Buffer.contents st.helpers ^ Buffer.contents st.funcs
  ^ String.concat "" (Hashtbl.fold (fun name _ acc -> match Hashtbl.find_opt st.entry_defs name with Some (_, def) -> def :: acc | None -> acc) st.entries [])

let rec emit ?(check_only = false) ?explain ?(profile = false) (prog : tprog) ~debug : string =
  Escape.compute prog;
  Escape.compute_locals prog;
  Escape.compute_inlined prog;
  Escape.compute_builders prog;
  Escape.compute_arrays prog;
  if not !u_inferring then begin
    (* pass 10a: which checks each function can go without (ranges.ml) *)
    Ranges.reset ();
    (* the program's own functions now; one of the prelude when its code is first written *)
    Hashtbl.iter (fun _ (f : tfn) -> if f.fsig.smodule <> "core" then Ranges.ensure prog f) prog.fns;
    List.iter (fun (n, b, _, ps, _) -> Ranges.ensure_test prog n ps b) prog.tests;
    (* which results are unique without being declared so: see u_inferred *)
    Hashtbl.reset u_inferred;
    let main_u = match prog.main with Some m -> m | None -> "" in
    Hashtbl.iter (fun u (f : tfn) ->
        let sg = f.fsig in
        if (not sg.sexport) && sg.slend = None && not (List.mem "yield" sg.smods) && (not sg.sruniq) && u <> main_u
           && (match repr sg.sret with TUnit | TNever | TInt _ | TFloat | TF32 | TBool | TChar | TStr | TDur | TBytes -> false | _ -> true)
        then Hashtbl.replace u_inferred u ()) prog.fns;
    Hashtbl.reset u_inferred_params;
    let methods = Hashtbl.create 32 and valued = Hashtbl.create 32 in
    List.iter (fun (im : impl_info) -> List.iter (fun (_, g) -> Hashtbl.replace methods g ()) im.imethods_) prog.impls;
    List.iter (walk_texpr (fun (x : texpr) -> match x.e with XFnRef (u, _) -> Hashtbl.replace valued u () | _ -> ()) (fun _ -> ()))
      (Hashtbl.fold (fun _ (f : tfn) acc -> f.fbody :: acc) prog.fns []
       @ List.map (fun (_, b, _, _, _) -> b) prog.tests @ List.map (fun (l : lambda) -> l.lbody) prog.lambdas);
    Hashtbl.iter (fun u (f : tfn) ->
        let sg = f.fsig in
        if (not sg.sexport) && sg.slend = None && not (List.mem "yield" sg.smods) && u <> main_u && not (Hashtbl.mem methods u) && not (Hashtbl.mem valued u) then
          List.iteri (fun i ((v : var), (m, _, _, _)) ->
              if m = MTake && not v.vcell && not v.vcaptured then Hashtbl.replace u_inferred_params (u, i) ())
            (List.combine f.fparams sg.sparams)) prog.fns;
    u_inferring := true;
    let rec pass n =
      if Hashtbl.length u_inferred + Hashtbl.length u_inferred_params > 0 then begin
        Hashtbl.reset u_failed; Hashtbl.reset u_failed_params;
        (* an error of the program ends the search: nothing is inferred, and the error is
           reported by the generation that follows *)
        let ok = (try ignore (emit ~check_only ~profile prog ~debug); true with Exit -> true | _ -> false) in
        if not ok || n = 0 then (Hashtbl.reset u_inferred; Hashtbl.reset u_inferred_params)
        else if Hashtbl.length u_failed + Hashtbl.length u_failed_params > 0 then begin
          Hashtbl.iter (fun u () -> Hashtbl.remove u_inferred u) u_failed;
          Hashtbl.iter (fun k () -> Hashtbl.remove u_inferred_params k) u_failed_params;
          pass (n - 1)
        end
      end in
    Fun.protect ~finally:(fun () -> u_inferring := false) (fun () -> pass 12)
  end;
  unroll_fns := prog.fns;
  let st = {
    prog; fwd = Buffer.create 1024; typedefs = Buffer.create 4096; boxed_bodies = Buffer.create 1024;
    protos = Buffer.create 4096; helpers = Buffer.create 4096; funcs = Buffer.create 16384;
    defined = Hashtbl.create 64; pending_boxed = Queue.create (); instances = Hashtbl.create 64; asked_by = Hashtbl.create 64; compiling = ref "";
    queue = Queue.create (); strlits = Hashtbl.create 64; dps = ref None; reuse = ref []; movable = ref []; pinned = Hashtbl.create 32; self_sliced = Hashtbl.create 16; view_vars = Hashtbl.create 16; loops = Hashtbl.create 64; in_main = ref false; entries = Hashtbl.create 8; entry_defs = Hashtbl.create 32; errtypes = Hashtbl.create 8;
    layouts = Hashtbl.create 64; marking = ref false; cur = ref (Syntax.noloc, ""); marks = ref []; excused = ref []; records = ref []; names = ref []; demoted = Hashtbl.create 16; from_take = Hashtbl.create 16; trusted = ref []; explain = explain <> None; profile;
    debug; counter = 0 }
  in
  note_demotions st;
  u_copies := [];
  let main_u = match prog.main with
    | Some m -> m
    | None -> if check_only then "" else raise (Unsupported ("no main function", Syntax.noloc)) in
  (* a noalloc or inplace function is checked whether or not main reaches it; one with type
     parameters is checked in each form the program uses *)
  let checked = List.filter (fun u -> let sg = (Hashtbl.find prog.fns u).fsig in (sg.smods <> [] || sg.sruniq || List.mem true sg.suniq) && sg.stparams = []) prog.fn_order in
  if check_only then begin
    (* What this backend refuses (a copy of an iterator among it, section 10.6) is refused whether or
       not main reaches the function: every function without type parameters is compiled here. *)
    (* The prelude's own are left out, and so is all of it where the copies are being explained: that
       is a report on the program that runs. *)
    let plain =
      if explain <> None then []
      else List.filter (fun u -> let sg = (Hashtbl.find prog.fns u).fsig in sg.stparams = [] && sg.smodule <> "core" && not (List.mem u checked)) prog.fn_order in
    List.iter (fun u -> ignore (!request_instance st u [])) (checked @ (if main_u = "" then [] else [ main_u ]) @ plain);
    let rec drain () =
      if not (Queue.is_empty st.queue) then begin
        let cname, uname, tys = Queue.pop st.queue in
        compile_instance st cname uname tys;
        flush_boxed st;
        drain ()
      end in
    drain ();
    if not !u_inferring then Verify.run ~records:!(st.records) ~names:!(st.names) ~text:(verify_text st);
    Option.iter (fun out -> out := Verify.explain ~records:!(st.records) ~helpers:(Buffer.contents st.helpers) ~copies:!u_copies) explain;
    raise Exit
  end;
  let main_sg = (Hashtbl.find prog.fns main_u).fsig in
  let main_c = !request_instance st main_u [] in
  List.iter (fun u -> ignore (!request_instance st u [])) checked;
  let rec drain () =
    if not (Queue.is_empty st.queue) then begin
      let cname, uname, tys = Queue.pop st.queue in
      compile_instance st cname uname tys;
      flush_boxed st;
      drain ()
    end
  in
  drain ();
  (* main's errors are printed, so their Show code must exist before the last drain *)
  List.iter (fun t -> ignore (err_id st t)) main_sg.seff.errs;
  pr st.protos "static StnStr stn_show_error(StnError e);\n";
  let show_err = emit_show_error st in
  drain ();
  let show_err2 = emit_show_error st in
  drain ();
  flush_boxed st;
  ignore show_err;
  if not !u_inferring then Verify.run ~records:!(st.records) ~names:!(st.names) ~text:(verify_text st);
  Option.iter (fun out -> out := Verify.explain ~records:!(st.records) ~helpers:(Buffer.contents st.helpers) ~copies:!u_copies) explain;
  let out = Buffer.create 65536 in
  pr out "/* Generated by the Starnite compiler. */\n";
  if debug then pr out "#define STN_DEBUG 1\n";
  (* A build that keeps the checks the range analysis removed as tests (STN_CHECK_RANGES) says so
     in the C itself, as a debug build does: whatever compiles this file is then told, with no
     flag of its own to forward. *)
  if Sys.getenv_opt "STN_CHECK_RANGES" <> None then pr out "#ifndef STN_CHECK_RANGES\n#define STN_CHECK_RANGES 1\n#endif\n";
  if profile then pr out "#ifndef STN_PROFILE_COPIES\n#define STN_PROFILE_COPIES 1\n#endif\n";
  pr out "#include <stdint.h>\n#include <stdio.h>\n#include <math.h>\n#include \"stn_runtime.h\"\n\n";
  Buffer.add_buffer out st.fwd;
  Buffer.add_buffer out st.typedefs;
  Buffer.add_buffer out st.boxed_bodies;
  pr out "\n";
  Buffer.add_buffer out st.protos;
  Hashtbl.iter (fun name _ ->
      match Hashtbl.find_opt st.entry_defs name with
      | Some (proto, _) -> Buffer.add_string out proto
      | None -> ()) st.entries;
  pr out "\n";
  Buffer.add_buffer out st.helpers;
  pr out "\n";
  if profile then begin
    (* From here on, whatever can copy a shared value or raise a count first names the line it is
       on. The helpers above are left alone: they work for the statement that called them. *)
    let at name = pr out "#define %s(...) (stn_profile_at(__FILE__, __LINE__), %s(__VA_ARGS__))\n" name name in
    (* Every function of the runtime, not a chosen few: any of them may copy or raise a count
       somewhere inside, a slice of an array of counted values for one, and what it does must be
       put down to the line that called it, not to whichever line named itself last. *)
    ignore (Lazy.force Verify.quiet);
    List.iter at (List.sort_uniq compare (List.filter (fun n ->
        String.length n > 4 && String.sub n 0 4 = "stn_" && n <> "stn_profile_at" && n <> "stn_profile_event"
        && n <> "stn_dup" && n <> "stn_error_dup" && n <> "stn_str_dup") !Verify.runtime_functions));
    (* The runtime reports a count where one is raised, and a view where one is copied: keeping a
       string that is inline does neither, and keeping a struct raises one count for each counted
       field. These only say where. *)
    List.iter at ([ "stn_dup"; "stn_error_dup"; "stn_str_dup" ] @ Verify.dup_helpers (Buffer.contents st.helpers))
  end;
  Buffer.add_buffer out st.funcs;
  Hashtbl.iter (fun name _ ->
      match Hashtbl.find_opt st.entry_defs name with
      | Some (_, def) -> Buffer.add_string out def
      | None -> ()) st.entries;
  Buffer.add_buffer out show_err2;
  pr out "\nint main(int argc, char** argv) {\n  stn_runtime_init();\n  stn_set_args(argc, argv);\n";
  if sig_can_fail main_sg then begin
    pr out "  StnUnit r; StnError e;\n  if (%s(&r, &e)) {\n" main_c;
    pr out "    StnStr s = stn_show_error(e);\n    fflush(stdout);\n";
    pr out "    stn_runtime_flush_for_error();\n    fprintf(stderr, \"error: %%.*s\\n\", (int)stn_str_len(s), stn_str_ptr(&s));\n";
    pr out "    STN_STR_DROP(s); stn_error_drop(e);\n    stn_runtime_exit(1);\n  }\n"
  end else pr out "  %s();\n" main_c;
  pr out "  stn_runtime_exit(0);\n  return 0;\n}\n";
  Buffer.contents out

(* The checks of section 9.6 alone, for the commands that write no C. A program the C backend
   does not cover yet is left unchecked. *)
and check ?explain (prog : tprog) : unit =
  if explain <> None || Hashtbl.fold (fun _ (f : tfn) acc -> acc || f.fsig.smods <> [] || f.fsig.sruniq || List.mem true f.fsig.suniq) prog.fns false then
    try ignore (emit ~check_only:true ?explain prog ~debug:true) with Exit | Unsupported _ -> ()
