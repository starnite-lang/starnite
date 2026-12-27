(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* A Cast unit written back as C: every expression in parentheses, every type spelled out (the
   typedefs are gone), the struct and union definitions first. It exists to test the parser: what
   it prints is given to a C compiler and the program run beside the original. *)

open Stn_native
open Cast

let tag_name key =
  if key <> "" && key.[0] = '<' then "__" ^ String.sub key 1 (String.length key - 2) else key

let base_str = function
  | TVoid -> "void"
  | TInt (1, true) -> "char"
  | TInt (1, false) -> "unsigned char"
  | TInt (2, true) -> "short"
  | TInt (2, false) -> "unsigned short"
  | TInt (4, true) -> "int"
  | TInt (4, false) -> "unsigned"
  | TInt (_, true) -> "long"
  | TInt (_, false) -> "unsigned long"
  | TFloat -> "float"
  | TDouble -> "double"
  | TVec -> "__m128i"
  | TStruct k -> "struct " ^ tag_name k
  | TUnion k -> "union " ^ tag_name k
  | TPtr _ | TArray _ | TFunc _ -> assert false

let unop_str = function
  | Neg -> "-" | BNot -> "~" | LNot -> "!" | Deref -> "*" | Addr -> "&" | PreInc | PostInc -> "++"
  | PreDec | PostDec -> "--" | Plus -> "+"

let binop_str = function
  | Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Mod -> "%" | Shl -> "<<" | Shr -> ">>"
  | Lt -> "<" | Gt -> ">" | Le -> "<=" | Ge -> ">=" | Eq -> "==" | Ne -> "!="
  | BAnd -> "&" | BOr -> "|" | BXor -> "^" | LAnd -> "&&" | LOr -> "||"

let add_str_lit b s =
  Buffer.add_char b '"';
  String.iter (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | c when c >= ' ' && c < '\127' && c <> '?' -> Buffer.add_char b c
      | c -> Buffer.add_string b (Printf.sprintf "\\%03o" (Char.code c))) s;
  Buffer.add_char b '"'

let float_str v f =
  let s = Printf.sprintf "%.17g" v in
  let s = if String.contains s '.' || String.contains s 'e' || String.contains s 'n' then s else s ^ ".0" in
  if f then s ^ "f" else s

(* a declaration of [inner] (a name, or nothing) with type [ty] *)
let rec tystr ty inner =
  match ty with
  | TPtr t -> (match t with TArray _ | TFunc _ -> tystr t ("(*" ^ inner ^ ")") | _ -> tystr t ("*" ^ inner))
  | TArray (t, n) -> tystr t (inner ^ "[" ^ (match n with None -> "" | Some e -> expr_str e) ^ "]")
  | TFunc (r, ps, v) ->
    let ps = List.map (fun t -> tystr t "") ps in
    let ps = if v then ps @ ["..."] else if ps = [] then ["void"] else ps in
    tystr r (inner ^ "(" ^ String.concat ", " ps ^ ")")
  | b -> if inner = "" then base_str b else base_str b ^ " " ^ inner

and expr_str e = let b = Buffer.create 64 in expr b e; Buffer.contents b

and expr b (e : expr) =
  let s = Buffer.add_string b in
  match e.e with
  | EInt (v, u, l) ->
    if u then s (Printf.sprintf "%Lu%s" v (if l then "UL" else "U"))
    else if Int64.compare v 0L < 0 then s (Printf.sprintf "(%Ld%s)" v (if l then "L" else ""))
    else s (Printf.sprintf "%Ld%s" v (if l then "L" else ""))
  | EFloat (v, f) -> s (float_str v f)
  | EStr x -> add_str_lit b x
  | EId x -> s x
  | ECall (f, args) ->
    expr b f; s "(";
    List.iteri (fun i a -> if i > 0 then s ", "; expr b a) args;
    s ")"
  | EUn ((PostInc | PostDec) as op, a) -> s "("; expr b a; s (unop_str op); s ")"
  | EUn (op, a) -> s "("; s (unop_str op); s " "; expr b a; s ")"
  | EBin (op, x, y) -> s "("; expr b x; s " "; s (binop_str op); s " "; expr b y; s ")"
  | EAssign (op, x, y) ->
    s "("; expr b x; s " "; (match op with Some op -> s (binop_str op) | None -> ()); s "= "; expr b y; s ")"
  | ECond (c, x, y) -> s "("; expr b c; s " ? "; expr b x; s " : "; expr b y; s ")"
  | ECast (t, a) -> s "(("; s (tystr t ""); s ")"; expr b a; s ")"
  | ECompound (t, i) -> s "(("; s (tystr t ""); s ")"; init b i; s ")"
  | ESizeofT t -> s "sizeof("; s (tystr t ""); s ")"
  | ESizeofE a -> s "sizeof("; expr b a; s ")"
  | EAlignofT t -> s "_Alignof("; s (tystr t ""); s ")"
  | EOffsetof (t, m) -> s "__builtin_offsetof("; s (tystr t ""); s ", "; s m; s ")"
  | EMember (a, m) -> expr b a; s "."; s m
  | EArrow (a, m) -> expr b a; s "->"; s m
  | EIndex (a, i) -> expr b a; s "["; expr b i; s "]"
  | EComma (x, y) -> s "("; expr b x; s ", "; expr b y; s ")"

and init b = function
  | IExpr e -> expr b e
  | IList items ->
    Buffer.add_string b "{ ";
    List.iteri (fun i (ds, v) ->
        if i > 0 then Buffer.add_string b ", ";
        List.iter (function
            | DField f -> Buffer.add_char b '.'; Buffer.add_string b f
            | DIndex e -> Buffer.add_char b '['; expr b e; Buffer.add_char b ']') ds;
        if ds <> [] then Buffer.add_string b " = ";
        init b v) items;
    Buffer.add_string b " }"

let decl b (d : decl) =
  let s = Buffer.add_string b in
  (match d.dstorage with SStatic -> s "static " | SExtern -> s "extern " | SNone -> ());
  (match d.dalign with Some n -> s (Printf.sprintf "_Alignas(%d) " n) | None -> ());
  s (tystr d.dty d.dname);
  (match d.dinit with Some i -> s " = "; init b i | None -> ());
  s ";"

let rec stmt b ind (st : stmt) =
  let s = Buffer.add_string b in
  let pad () = s ind in
  let body x =       (* a sub-statement, always in braces *)
    match x.s with
    | SBlock _ -> stmt_inline b ind x
    | _ -> s "{\n"; stmt b (ind ^ "  ") x; pad (); s "}" in
  match st.s with
  | SBlock _ -> pad (); stmt_inline b ind st; s "\n"
  | SExpr e -> pad (); expr b e; s ";\n"
  | SDecl ds -> List.iter (fun d -> pad (); decl b d; s "\n") ds
  | SIf (c, x, y) ->
    pad (); s "if ("; expr b c; s ") "; body x;
    (match y with Some y -> s " else "; body y | None -> ());
    s "\n"
  | SWhile (c, x) -> pad (); s "while ("; expr b c; s ") "; body x; s "\n"
  | SDo (x, c) -> pad (); s "do "; body x; s " while ("; expr b c; s ");\n"
  | SFor (i, c, step, x) ->
    let head () =
      (match c with Some c -> s " "; expr b c | None -> ());
      s ";";
      (match step with Some e -> s " "; expr b e | None -> ());
      s ") "; body x; s "\n" in
    (match i with
     | Some { s = SDecl ds; _ } when List.length ds <> 1 ->
       (* declarators of different shapes cannot share one declaration here: a block holds them *)
       pad (); s "{\n";
       List.iter (fun d -> s ind; s "  "; decl b d; s "\n") ds;
       pad (); s "  for (;"; head ();
       pad (); s "}\n"
     | Some { s = SDecl [d]; _ } -> pad (); s "for ("; decl b d; head ()
     | Some { s = SExpr e; _ } -> pad (); s "for ("; expr b e; s ";"; head ()
     | _ -> pad (); s "for (;"; head ())
  | SSwitch (c, x) -> pad (); s "switch ("; expr b c; s ") "; body x; s "\n"
  | SCase (c, x) -> pad (); s "case "; expr b c; s ":"; after_label b ind x
  | SDefault x -> pad (); s "default:"; after_label b ind x
  | SLabel (l, x) -> pad (); s l; s ":"; after_label b ind x
  | SBreak -> pad (); s "break;\n"
  | SContinue -> pad (); s "continue;\n"
  | SReturn None -> pad (); s "return;\n"
  | SReturn (Some e) -> pad (); s "return "; expr b e; s ";\n"
  | SGoto l -> pad (); s "goto "; s l; s ";\n"
  | SEmpty -> pad (); s ";\n"

and after_label b ind (x : stmt) =
  match x.s with
  | SEmpty -> Buffer.add_string b " ;\n"
  | SDecl _ -> Buffer.add_string b " ;\n"; stmt b ind x     (* C11 has no label on a declaration *)
  | _ -> Buffer.add_string b "\n"; stmt b ind x

and stmt_inline b ind (st : stmt) =
  match st.s with
  | SBlock ss ->
    Buffer.add_string b "{\n";
    List.iter (stmt b (ind ^ "  ")) ss;
    Buffer.add_string b ind; Buffer.add_string b "}"
  | _ -> assert false

(* the definition of a struct or union, without its last semicolon; a member without a name is
   written in place *)
let rec sdef_body (structs : (string, sdef) Hashtbl.t) b ind (fields : field list) =
  Buffer.add_string b "{\n";
  List.iter (fun f ->
      Buffer.add_string b ind; Buffer.add_string b "  ";
      (match f.falign with Some n -> Buffer.add_string b (Printf.sprintf "_Alignas(%d) " n) | None -> ());
      (match f.fname, f.fty with
       | None, (TStruct k | TUnion k) ->
         Buffer.add_string b (match f.fty with TUnion _ -> "union " | _ -> "struct ");
         (match (Hashtbl.find structs k).fields with
          | Some fs -> sdef_body structs b (ind ^ "  ") fs
          | None -> failwith ("an anonymous member of the type " ^ k ^ ", which has no definition"))
       | None, _ -> failwith "a member has no name"
       | Some n, t -> Buffer.add_string b (tystr t n));
      Buffer.add_string b ";\n") fields;
  Buffer.add_string b ind; Buffer.add_string b "}"

(* the structs and unions whose full definition must come before a value of type ty can be declared *)
let rec ty_deps acc = function
  | TStruct k | TUnion k -> k :: acc
  | TArray (t, n) -> ty_deps (match n with Some e -> expr_deps acc e | None -> acc) t
  | _ -> acc

and expr_deps acc (e : expr) =
  match e.e with
  | ESizeofT t | EAlignofT t | EOffsetof (t, _) -> all_deps acc t
  | EBin (_, a, b) -> expr_deps (expr_deps acc a) b
  | EUn (_, a) | ECast (_, a) | ESizeofE a -> expr_deps acc a
  | _ -> acc

and all_deps acc = function
  | TStruct k | TUnion k -> k :: acc
  | TPtr t | TArray (t, _) -> all_deps acc t
  | _ -> acc

(* What the printed file needs before anything else, for a C compiler that is not the native
   backend: the backend's own built-in names, in terms of GCC's. *)
let gcc_preamble =
  "#define __builtin_atomic_fetch_add_u32(p, v) __atomic_fetch_add((p), (v), 0)\n\
   #define __builtin_atomic_fetch_sub_u32(p, v) __atomic_fetch_sub((p), (v), 4)\n\
   #define __builtin_nan() __builtin_nan(\"\")\n"

let func b (f : func) =
  let s = Buffer.add_string b in
  if f.fn_static then s "static ";
  List.iter (function
      | AInline -> s "inline "
      | ANoreturn -> s "_Noreturn "
      | ANoinline -> s "__attribute__((noinline)) "
      | AAlwaysInline -> s "__attribute__((always_inline)) "
      | AHot -> s "__attribute__((hot)) ") f.fn_attrs;
  let ps = List.map (fun (n, t) -> tystr t n) f.fn_params in
  let ps = if f.fn_variadic then ps @ ["..."] else if ps = [] then ["void"] else ps in
  s (tystr f.fn_ret (f.fn_name ^ "(" ^ String.concat ", " ps ^ ")"));
  match f.fn_body with
  | None -> s ";\n"
  | Some body -> s " "; stmt_inline b "" body; s "\n"

let unit_to_buffer ?(preamble = "") (u : unit_) : Buffer.t =
  let b = Buffer.create 65536 in
  let s = Buffer.add_string b in
  s preamble;
  let keys = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) u.structs []) in
  (* a type that is only the type of a member without a name is written inside its owner *)
  let inline_only = Hashtbl.create 16 in
  List.iter (fun k ->
      match (Hashtbl.find u.structs k).fields with
      | Some fs -> List.iter (fun f -> match f.fname, f.fty with
          | None, (TStruct m | TUnion m) -> Hashtbl.replace inline_only m ()
          | _ -> ()) fs
      | None -> ()) keys;
  let kw k = if (Hashtbl.find u.structs k).is_union then "union " else "struct " in
  List.iter (fun k -> if not (Hashtbl.mem inline_only k) then begin s (kw k); s (tag_name k); s ";\n" end) keys;
  let done_ = Hashtbl.create 64 in
  let rec deps_of k acc =
    match Hashtbl.find_opt u.structs k with
    | Some { fields = Some fs; _ } ->
      List.fold_left (fun acc f ->
          match f.fname, f.fty with
          | None, (TStruct m | TUnion m) -> deps_of m acc
          | _ -> ty_deps acc f.fty) acc fs
    | _ -> acc in
  let rec emit k =
    if not (Hashtbl.mem done_ k) then begin
      Hashtbl.replace done_ k ();
      match Hashtbl.find_opt u.structs k with
      | Some { fields = Some fs; _ } when not (Hashtbl.mem inline_only k) ->
        List.iter emit (deps_of k []);
        s (kw k); s (tag_name k); s " ";
        sdef_body u.structs b "" fs;
        s ";\n"
      | _ -> ()
    end in
  List.iter emit keys;
  List.iter (function
      | GFunc f -> func b f
      | GVar d -> decl b d; s "\n"
      | GEnum items ->
        s "enum { ";
        List.iteri (fun i (n, v) ->
            if i > 0 then s ", ";
            s n;
            match v with Some e -> s " = "; expr b e | None -> ()) items;
        s " };\n") u.globals;
  b

let to_string ?preamble u = Buffer.contents (unit_to_buffer ?preamble u)
