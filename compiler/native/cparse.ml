(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The parser of the native backend's C reader (section 11.7): recursive descent over the tokens
   that Cpp gives, to the tree of Cast. It resolves typedefs and collects struct and union
   definitions; it does not check types. *)

open Cast

exception Error of string * int

(* What a token is to the grammar, found once for the whole array so that the parser itself
   compares small integers, not strings. *)
type k =
  | KId | KInt | KFloat | KStr | KEof
  | Kvoid | Kchar | Kshort | Kint | Klong | Kfloat | Kdouble | Ksigned | Kunsigned | Kbool | Kvec
  | Kstruct | Kunion | Kenum
  | Ktypedef | Kstatic | Kextern | Kinline | Knoreturn
  | Kqual                      (* const volatile restrict register auto __extension__: read and dropped *)
  | Katomic | Kalignas | Kalignof | Ksizeof | Kattribute | Kstatic_assert | Koffsetof
  | Kif | Kelse | Kwhile | Kdo | Kfor | Kswitch | Kcase | Kdefault | Kbreak | Kcontinue | Kreturn | Kgoto
  | LParen | RParen | LBrace | RBrace | LBrack | RBrack | Semi | Comma | Dot | Arrow | Ellipsis
  | Plus | Minus | Star | Slash | Percent | Amp | Pipe | Caret | Tilde | Bang | Question | Colon
  | Assign | PlusEq | MinusEq | StarEq | SlashEq | PercentEq | ShlEq | ShrEq | AmpEq | PipeEq | CaretEq
  | EqEq | NotEq | Less | Greater | LessEq | GreaterEq | Shl | Shr | AndAnd | OrOr | Inc | Dec
  | KOther

let keywords : (string * k) list = [
  "void", Kvoid; "char", Kchar; "short", Kshort; "int", Kint; "long", Klong;
  "float", Kfloat; "double", Kdouble; "signed", Ksigned; "__signed__", Ksigned; "unsigned", Kunsigned;
  "_Bool", Kbool; "__stn_v128", Kvec;
  "struct", Kstruct; "union", Kunion; "enum", Kenum;
  "typedef", Ktypedef; "static", Kstatic; "extern", Kextern;
  "inline", Kinline; "__inline", Kinline; "__inline__", Kinline;
  "_Noreturn", Knoreturn;
  "const", Kqual; "volatile", Kqual; "restrict", Kqual; "register", Kqual; "auto", Kqual; "__const", Kqual;
  "__restrict", Kqual; "__restrict__", Kqual; "__volatile__", Kqual; "__extension__", Kqual;
  "_Atomic", Katomic; "_Alignas", Kalignas; "_Alignof", Kalignof; "__alignof__", Kalignof;
  "sizeof", Ksizeof; "__attribute__", Kattribute; "__attribute", Kattribute;
  "_Static_assert", Kstatic_assert; "__builtin_offsetof", Koffsetof;
  "if", Kif; "else", Kelse; "while", Kwhile; "do", Kdo; "for", Kfor;
  "switch", Kswitch; "case", Kcase; "default", Kdefault; "break", Kbreak;
  "continue", Kcontinue; "return", Kreturn; "goto", Kgoto;
]

(* The keywords by their first character, and for each first character the lengths of the keywords
   that begin with it, a bit each: most names of a file are told from the keywords by a look at
   their first character and their length. *)
let keywords_by_first : (string * k) list array =
  let t = Array.make 256 [] in
  List.iter (fun ((w, _) as e) -> let c = Char.code w.[0] in t.(c) <- e :: t.(c)) keywords;
  t

let keyword_lengths : int array =
  Array.map (List.fold_left (fun m (w, _) -> m lor (1 lsl String.length w)) 0) keywords_by_first

let rec keyword_in (s : string) = function
  | [] -> KId
  | (w, k) :: rest -> if String.equal w s then k else keyword_in s rest

let kind_of_ident (s : string) : k =
  let n = String.length s in
  if n = 0 || n > 62 then KId
  else begin
    let c = Char.code (String.unsafe_get s 0) in
    if Array.unsafe_get keyword_lengths c land (1 lsl n) = 0 then KId
    else keyword_in s (Array.unsafe_get keywords_by_first c)
  end

(* by its characters: nearly every punctuator of a file is one character long *)
let kind_of_punct (s : string) : k =
  match String.length s with
  | 1 ->
    (match String.unsafe_get s 0 with
     | '(' -> LParen | ')' -> RParen | '{' -> LBrace | '}' -> RBrace | '[' -> LBrack | ']' -> RBrack
     | ';' -> Semi | ',' -> Comma | '.' -> Dot
     | '+' -> Plus | '-' -> Minus | '*' -> Star | '/' -> Slash | '%' -> Percent
     | '&' -> Amp | '|' -> Pipe | '^' -> Caret | '~' -> Tilde | '!' -> Bang | '?' -> Question | ':' -> Colon
     | '=' -> Assign | '<' -> Less | '>' -> Greater
     | _ -> KOther)
  | 2 ->
    (match String.unsafe_get s 0, String.unsafe_get s 1 with
     | '-', '>' -> Arrow
     | '+', '=' -> PlusEq | '-', '=' -> MinusEq | '*', '=' -> StarEq | '/', '=' -> SlashEq | '%', '=' -> PercentEq
     | '&', '=' -> AmpEq | '|', '=' -> PipeEq | '^', '=' -> CaretEq
     | '=', '=' -> EqEq | '!', '=' -> NotEq | '<', '=' -> LessEq | '>', '=' -> GreaterEq
     | '<', '<' -> Shl | '>', '>' -> Shr | '&', '&' -> AndAnd | '|', '|' -> OrOr | '+', '+' -> Inc | '-', '-' -> Dec
     | _ -> KOther)
  | _ ->
    (match s with
     | "..." -> Ellipsis | "<<=" -> ShlEq | ">>=" -> ShrEq
     | _ -> KOther)

module Names = Hashtbl.Make (struct
    type t = string
    let equal = String.equal
    let hash (s : string) = Hashtbl.hash s
  end)

type p = {
  toks : Cpp.token array;
  kinds : k array;
  mutable pos : int;
  typedefs : ty option Names.t;               (* None: hidden by a variable of the same name *)
  structs : (string, sdef) Hashtbl.t;
  mutable anon : int;
  mutable globals : global list;              (* last first *)
  mutable depth : int;                        (* 0 at file scope *)
  mutable undo : string list;                 (* names of [typedefs] that the scope at hand added *)
}

let line p = (Array.unsafe_get p.toks p.pos).Cpp.line
let kind p = Array.unsafe_get p.kinds p.pos
let kind_at p i = if i < Array.length p.kinds then Array.unsafe_get p.kinds i else KEof
let adv p = p.pos <- p.pos + 1

let describe (t : Cpp.token) =
  match t.Cpp.tok with
  | Cpp.Ident s -> Printf.sprintf "\"%s\"" s
  | Cpp.Punct s -> Printf.sprintf "\"%s\"" s
  | Cpp.IntLit (v, _, _) -> Printf.sprintf "the number %Ld" v
  | Cpp.FloatLit (v, _) -> Printf.sprintf "the number %g" v
  | Cpp.StrLit _ -> "a string literal"
  | Cpp.Eof -> "the end of the file"

let fail p msg = raise (Error (Printf.sprintf "%s, at %s" msg (describe p.toks.(p.pos)), line p))

let expect p k what = if kind p == k then adv p else fail p (Printf.sprintf "expected %s" what)

let ident p =
  match (Array.unsafe_get p.toks p.pos).Cpp.tok with
  | Cpp.Ident s -> s
  | _ -> fail p "expected a name"

let ident_at p i = match p.toks.(i).Cpp.tok with Cpp.Ident s -> s | _ -> ""

let is_typedef_name p i =
  match Names.find p.typedefs (ident_at p i) with
  | exception Not_found -> false
  | Some _ -> true
  | None -> false

(* whether a type name starts at token i: a cast, sizeof(type), a compound literal *)
let starts_type p i =
  match kind_at p i with
  | Kvoid | Kchar | Kshort | Kint | Klong | Kfloat | Kdouble | Ksigned | Kunsigned | Kbool | Kvec
  | Kstruct | Kunion | Kenum | Kqual | Katomic | Kalignas -> true
  | KId -> is_typedef_name p i
  | _ -> false

let starts_decl p i =
  match kind_at p i with
  | Ktypedef | Kstatic | Kextern | Kinline | Knoreturn | Kattribute | Kstatic_assert -> true
  | _ -> starts_type p i

(* ---- scopes of typedef names ---- *)

let enter p = let saved = p.undo in p.undo <- []; p.depth <- p.depth + 1; saved
let leave p saved =
  List.iter (Names.remove p.typedefs) p.undo;
  p.undo <- saved; p.depth <- p.depth - 1

let add_typedef p name ty =
  if p.depth = 0 then Names.replace p.typedefs name (Some ty)
  else begin Names.add p.typedefs name (Some ty); p.undo <- name :: p.undo end

(* a variable or parameter: hides a typedef of the same name until its scope ends *)
let declare_var p name =
  if p.depth > 0 && name <> "" then
    match Names.find p.typedefs name with
    | exception Not_found -> ()
    | None -> ()
    | Some _ -> Names.add p.typedefs name None; p.undo <- name :: p.undo

(* ---- balanced skipping, attributes ---- *)

(* p is at an opening parenthesis: goes past the one that closes it *)
let skip_parens p =
  let depth = ref 0 in
  let continue = ref true in
  while !continue do
    (match kind p with
     | LParen -> incr depth
     | RParen -> decr depth; if !depth = 0 then continue := false
     | KEof -> fail p "a parenthesis is not closed"
     | _ -> ());
    adv p
  done

(* __attribute__((a, b(args), ...)) ...: the ones the backend wants, the rest dropped *)
let attributes p (acc : attr list) : attr list =
  let acc = ref acc in
  while kind p == Kattribute do
    adv p;
    let start = p.pos in
    if kind p != LParen then fail p "expected \"(\" after __attribute__";
    skip_parens p;
    for i = start to p.pos - 1 do
      if p.kinds.(i) == KId || p.kinds.(i) == Kinline then
        match ident_at p i with
        | "noinline" | "__noinline__" -> acc := ANoinline :: !acc
        | "always_inline" | "__always_inline__" -> acc := AAlwaysInline :: !acc
        | "noreturn" | "__noreturn__" -> acc := ANoreturn :: !acc
        | "hot" | "__hot__" -> acc := AHot :: !acc
        | _ -> ()
    done
  done;
  !acc

(* ---- constant expressions, as far as _Alignas needs them ---- *)

let rec const_int (e : expr) : int64 option =
  match e.e with
  | EInt (v, _, _) -> Some v
  | EUn (Neg, a) -> Option.map Int64.neg (const_int a)
  | EUn (Plus, a) -> const_int a
  | EUn (BNot, a) -> Option.map Int64.lognot (const_int a)
  | ECast (TInt _, a) -> const_int a
  | ESizeofT (TInt (n, _)) | EAlignofT (TInt (n, _)) -> Some (Int64.of_int n)
  | ESizeofT (TPtr _ | TDouble) | EAlignofT (TPtr _ | TDouble) -> Some 8L
  | ESizeofT TFloat | EAlignofT TFloat -> Some 4L
  | EBin (op, a, b) ->
    (match const_int a, const_int b with
     | Some a, Some b ->
       (match op with
        | Add -> Some (Int64.add a b) | Sub -> Some (Int64.sub a b) | Mul -> Some (Int64.mul a b)
        | Div -> if b = 0L then None else Some (Int64.div a b)
        | Mod -> if b = 0L then None else Some (Int64.rem a b)
        | Shl -> Some (Int64.shift_left a (Int64.to_int b land 63))
        | Shr -> Some (Int64.shift_right a (Int64.to_int b land 63))
        | BAnd -> Some (Int64.logand a b) | BOr -> Some (Int64.logor a b) | BXor -> Some (Int64.logxor a b)
        | _ -> None)
     | _ -> None)
  | _ -> None

(* ---- declarations ---- *)

type specs = {
  sty : ty;
  sstorage : storage;
  stypedef : bool;
  sattrs : attr list;
  salign : int option;
  sconst : bool;
}

let binprec = function
  | OrOr -> 1 | AndAnd -> 2 | Pipe -> 3 | Caret -> 4 | Amp -> 5
  | EqEq | NotEq -> 6
  | Less | Greater | LessEq | GreaterEq -> 7
  | Shl | Shr -> 8
  | Plus | Minus -> 9
  | Star | Slash | Percent -> 10
  | _ -> -1

let binop_of = function
  | OrOr -> LOr | AndAnd -> LAnd | Pipe -> BOr | Caret -> BXor | Amp -> BAnd
  | EqEq -> Eq | NotEq -> Ne | Less -> Lt | Greater -> Gt | LessEq -> Le | GreaterEq -> Ge
  | Shl -> Cast.Shl | Shr -> Cast.Shr | Plus -> Add | Minus -> Sub | Star -> Mul | Slash -> Div
  | _ -> Mod

let mk e line : expr = { e; line }

let rec specs p : specs =
  let storage = ref SNone and typedef = ref false and attrs = ref [] and align = ref None in
  let const = ref false in
  let base = ref None in            (* a struct, union, enum or typedef name *)
  let nlong = ref 0 and short = ref false and signed = ref false and unsigned = ref false in
  let word = ref KEof in            (* void char int float double _Bool *)
  let any = ref false in
  let continue = ref true in
  while !continue do
    match kind p with
    | Kqual -> (match ident_at p p.pos with "const" | "__const" -> const := true | _ -> ()); adv p
    | Katomic ->
      adv p;
      if kind p == LParen then begin        (* _Atomic(type) *)
        adv p; base := Some (type_name p); any := true; expect p RParen "\")\""
      end
    | Kstatic -> storage := SStatic; adv p
    | Kextern -> storage := SExtern; adv p
    | Ktypedef -> typedef := true; adv p
    | Kinline -> attrs := AInline :: !attrs; adv p
    | Knoreturn -> attrs := ANoreturn :: !attrs; adv p
    | Kattribute -> attrs := attributes p !attrs
    | Kalignas ->
      adv p;
      expect p LParen "\"(\"";
      if starts_type p p.pos then begin
        let t = type_name p in
        (match const_int (mk (EAlignofT t) 0) with
         | Some n -> align := Some (Int64.to_int n)
         | None -> fail p "_Alignas of this type is not supported")
      end else begin
        let e = cond p in
        match const_int e with
        | Some n -> align := Some (Int64.to_int n)
        | None -> fail p "_Alignas needs a constant the parser can work out"
      end;
      expect p RParen "\")\""
    | Kvoid | Kchar | Kint | Kfloat | Kdouble | Kbool | Kvec as k -> word := k; any := true; adv p
    | Klong -> incr nlong; any := true; adv p
    | Kshort -> short := true; any := true; adv p
    | Ksigned -> signed := true; any := true; adv p
    | Kunsigned -> unsigned := true; any := true; adv p
    | Kstruct -> base := Some (struct_spec p false); any := true
    | Kunion -> base := Some (struct_spec p true); any := true
    | Kenum -> base := Some (enum_spec p); any := true
    | KId when not !any ->
      (match Names.find p.typedefs (ident p) with
       | exception Not_found -> continue := false
       | None -> continue := false
       | Some t -> base := Some t; any := true; adv p)
    | _ -> continue := false
  done;
  let sty =
    match !base with
    | Some t -> t
    | None ->
      if not !any then fail p "expected a type";
      let sg = not !unsigned in
      (match !word with
       | Kvoid -> TVoid
       | Kchar -> TInt (1, sg)
       | Kbool -> TInt (1, false)
       | Kfloat -> TFloat
       | Kdouble -> TDouble
       | Kvec -> TVec
       | _ -> if !short then TInt (2, sg) else if !nlong > 0 then TInt (8, sg) else TInt (4, sg)) in
  { sty; sstorage = !storage; stypedef = !typedef; sattrs = !attrs; salign = !align; sconst = !const }

and struct_spec p is_union : ty =
  adv p;
  ignore (attributes p []);
  let tag = if kind p == KId then begin let t = ident p in adv p; Some t end else None in
  let mkty key = if is_union then TUnion key else TStruct key in
  if kind p == LBrace then begin
    let key = match tag with
      | Some t -> t
      | None -> p.anon <- p.anon + 1; Printf.sprintf "<anon%d>" p.anon in
    let sd = match Hashtbl.find_opt p.structs key with
      | Some sd ->
        if sd.fields <> None then fail p (Printf.sprintf "\"%s\" is defined twice" key);
        if sd.is_union <> is_union then fail p (Printf.sprintf "\"%s\" is declared as a struct and as a union" key);
        sd
      | None -> let sd = { is_union; fields = None } in Hashtbl.replace p.structs key sd; sd in
    adv p;
    let fields = ref [] in
    while kind p != RBrace do
      if kind p == Kstatic_assert then static_assert p
      else begin
        let s = specs p in
        if kind p == Semi then begin
          (* C11's anonymous struct or union member *)
          (match s.sty with
           | TStruct _ | TUnion _ -> fields := { fname = None; fty = s.sty; falign = s.salign } :: !fields
           | _ -> fail p "a member has no name")
        end else begin
          let continue = ref true in
          while !continue do
            let name, ty, _ = declarator p s.sty in
            ignore (attributes p []);
            if name = "" then fail p "a member has no name";
            if kind p == Colon then fail p "bit-fields are not supported";
            fields := { fname = Some name; fty = ty; falign = s.salign } :: !fields;
            if kind p == Comma then adv p else continue := false
          done
        end;
        expect p Semi "\";\" after a member"
      end
    done;
    adv p;
    ignore (attributes p []);
    sd.fields <- Some (List.rev !fields);
    mkty key
  end else begin
    match tag with
    | None -> fail p "expected a tag or \"{\""
    | Some key ->
      if not (Hashtbl.mem p.structs key) then Hashtbl.replace p.structs key { is_union; fields = None };
      mkty key
  end

and enum_spec p : ty =
  adv p;
  ignore (attributes p []);
  if kind p == KId then adv p;
  if kind p == LBrace then begin
    adv p;
    let items = ref [] in
    while kind p != RBrace do
      let name = ident p in
      adv p;
      let v = if kind p == Assign then begin adv p; Some (cond p) end else None in
      items := (name, v) :: !items;
      if kind p == Comma then adv p
      else if kind p != RBrace then fail p "expected \",\" or \"}\" in an enum"
    done;
    adv p;
    p.globals <- GEnum (List.rev !items) :: p.globals
  end;
  TInt (4, true)

and static_assert p =
  adv p;
  if kind p != LParen then fail p "expected \"(\" after _Static_assert";
  skip_parens p;
  expect p Semi "\";\" after _Static_assert"

(* A declarator over [base]: the name ("" for an abstract one), the type, and, when the
   declarator is name(parameters), those parameters with their names. *)
and declarator p (base : ty) : string * ty * (string * ty) list option =
  let base = ref base in
  while kind p == Star do
    adv p;
    while kind p == Kqual || kind p == Katomic do adv p done;
    base := TPtr !base
  done;
  ignore (attributes p []);
  match kind p with
  | LParen when nested_declarator p ->
    (* ( declarator ) suffixes: the suffixes belong to the base, so they are read first, and the
       inner declarator is then read over what they give *)
    let start = p.pos in
    skip_parens p;
    let ty, _ = suffixes p !base in
    let after = p.pos in
    p.pos <- start + 1;
    let r = declarator p ty in
    expect p RParen "\")\"";
    p.pos <- after;
    r
  | KId ->
    let name = ident p in
    adv p;
    let ty, params = suffixes p !base in
    name, ty, params
  | _ ->
    let ty, _ = suffixes p !base in
    "", ty, None

and nested_declarator p : bool =
  match kind_at p (p.pos + 1) with
  | Star | LParen | LBrack | Kattribute -> true
  | KId -> not (is_typedef_name p (p.pos + 1))
  | _ -> false

and suffixes p (base : ty) : ty * (string * ty) list option =
  match kind p with
  | LBrack ->
    adv p;
    while kind p == Kqual || kind p == Kstatic do adv p done;
    let n = if kind p == RBrack then None else Some (assign p) in
    expect p RBrack "\"]\"";
    let inner, _ = suffixes p base in
    TArray (inner, n), None
  | LParen ->
    adv p;
    let params, variadic = params p in
    expect p RParen "\")\" after the parameters";
    let ret, _ = suffixes p base in
    TFunc (ret, List.map snd params, variadic), Some params
  | _ -> base, None

and params p : (string * ty) list * bool =
  if kind p == RParen then [], false
  else if kind p == Kvoid && kind_at p (p.pos + 1) == RParen then begin adv p; [], false end
  else begin
    let acc = ref [] and variadic = ref false in
    let continue = ref true in
    while !continue do
      if kind p == Ellipsis then begin adv p; variadic := true; continue := false end
      else begin
        let s = specs p in
        let name, ty, _ = declarator p s.sty in
        ignore (attributes p []);
        (* C11 6.7.6.3p7, p8: a parameter that is an array or a function is a pointer *)
        let ty = match ty with
          | TArray (t, _) -> TPtr t
          | TFunc _ -> TPtr ty
          | t -> t in
        acc := (name, ty) :: !acc;
        if kind p == Comma then adv p else continue := false
      end
    done;
    List.rev !acc, !variadic
  end

and type_name p : ty =
  let s = specs p in
  let name, ty, _ = declarator p s.sty in
  if name <> "" then fail p "expected a type, not a declaration";
  ty

(* ---- expressions ---- *)

and expr p : expr =
  let l = ref (assign p) in
  while kind p == Comma do
    adv p;
    let r = assign p in
    l := mk (EComma (!l, r)) !l.line
  done;
  !l

and assign p : expr =
  let l = cond p in
  let k = kind p in
  match k with
  | Assign | PlusEq | MinusEq | StarEq | SlashEq | PercentEq | ShlEq | ShrEq | AmpEq | PipeEq | CaretEq ->
    adv p;
    let r = assign p in
    let op = match k with
      | PlusEq -> Some Add | MinusEq -> Some Sub | StarEq -> Some Mul
      | SlashEq -> Some Div | PercentEq -> Some Mod
      | ShlEq -> Some Cast.Shl | ShrEq -> Some Cast.Shr
      | AmpEq -> Some BAnd | PipeEq -> Some BOr | CaretEq -> Some BXor
      | _ -> None in
    mk (EAssign (op, l, r)) l.line
  | _ -> l

and cond p : expr =
  let c = binary p 1 in
  if kind p == Question then begin
    adv p;
    let a = expr p in
    expect p Colon "\":\"";
    let b = cond p in
    mk (ECond (c, a, b)) c.line
  end else c

and binary p minp : expr =
  let l = ref (cast p) in
  let continue = ref true in
  while !continue do
    let k = kind p in
    let pr = binprec k in
    if pr < minp then continue := false
    else begin
      adv p;
      let r = binary p (pr + 1) in
      l := mk (EBin (binop_of k, !l, r)) !l.line
    end
  done;
  !l

and cast p : expr =
  if kind p == LParen && starts_type p (p.pos + 1) then begin
    let ln = line p in
    adv p;
    let ty = type_name p in
    expect p RParen "\")\" after the type";
    if kind p == LBrace then postfix_ops p (mk (ECompound (ty, IList (init_list p))) ln)
    else mk (ECast (ty, cast p)) ln
  end
  else unary p

and unary p : expr =
  let ln = line p in
  match kind p with
  | Minus -> adv p; mk (EUn (Neg, cast p)) ln
  | Plus -> adv p; mk (EUn (Cast.Plus, cast p)) ln
  | Tilde -> adv p; mk (EUn (BNot, cast p)) ln
  | Bang -> adv p; mk (EUn (LNot, cast p)) ln
  | Star -> adv p; mk (EUn (Deref, cast p)) ln
  | Amp -> adv p; mk (EUn (Addr, cast p)) ln
  | Inc -> adv p; mk (EUn (PreInc, unary p)) ln
  | Dec -> adv p; mk (EUn (PreDec, unary p)) ln
  | Ksizeof ->
    adv p;
    if kind p == LParen && starts_type p (p.pos + 1) then begin
      adv p;
      let ty = type_name p in
      expect p RParen "\")\" after the type";
      if kind p == LBrace then mk (ESizeofE (postfix_ops p (mk (ECompound (ty, IList (init_list p))) ln))) ln
      else mk (ESizeofT ty) ln
    end
    else mk (ESizeofE (unary p)) ln
  | Kalignof ->
    adv p;
    expect p LParen "\"(\"";
    let ty = type_name p in
    expect p RParen "\")\"";
    mk (EAlignofT ty) ln
  | _ -> postfix_ops p (primary p)

and primary p : expr =
  let t = Array.unsafe_get p.toks p.pos in
  let ln = t.Cpp.line in
  match t.Cpp.tok with
  | Cpp.Ident s ->
    (match kind p with
     | KId -> adv p; mk (EId s) ln
     | Koffsetof ->
       adv p;
       expect p LParen "\"(\"";
       let ty = type_name p in
       expect p Comma "\",\"";
       let m = Buffer.create 16 in
       Buffer.add_string m (ident p); adv p;
       while kind p == Dot do adv p; Buffer.add_char m '.'; Buffer.add_string m (ident p); adv p done;
       expect p RParen "\")\"";
       mk (EOffsetof (ty, Buffer.contents m)) ln
     | _ -> fail p "expected an expression")
  | Cpp.IntLit (v, u, l) -> adv p; mk (EInt (v, u, l)) ln
  | Cpp.FloatLit (v, f) -> adv p; mk (EFloat (v, f)) ln
  | Cpp.StrLit s -> adv p; mk (EStr s) ln
  | Cpp.Punct _ when kind p == LParen ->
    adv p;
    if kind p == LBrace then fail p "statement expressions are not supported";
    let e = expr p in
    expect p RParen "\")\"";
    e
  | _ -> fail p "expected an expression"

and postfix_ops p (e : expr) : expr =
  match kind p with
  | LParen ->
    adv p;
    let args =
      if kind p == RParen then []
      else begin
        let acc = ref [assign p] in
        while kind p == Comma do adv p; acc := assign p :: !acc done;
        List.rev !acc
      end in
    expect p RParen "\")\" after the arguments";
    postfix_ops p (mk (ECall (e, args)) e.line)
  | LBrack ->
    adv p;
    let i = expr p in
    expect p RBrack "\"]\"";
    postfix_ops p (mk (EIndex (e, i)) e.line)
  | Dot -> adv p; let m = ident p in adv p; postfix_ops p (mk (EMember (e, m)) e.line)
  | Arrow -> adv p; let m = ident p in adv p; postfix_ops p (mk (EArrow (e, m)) e.line)
  | Inc -> adv p; postfix_ops p (mk (EUn (PostInc, e)) e.line)
  | Dec -> adv p; postfix_ops p (mk (EUn (PostDec, e)) e.line)
  | _ -> e

and initializer_ p : init =
  if kind p == LBrace then IList (init_list p) else IExpr (assign p)

and init_list p : (designator list * init) list =
  adv p;
  let acc = ref [] in
  while kind p != RBrace do
    let ds = ref [] in
    let continue = ref true in
    while !continue do
      match kind p with
      | Dot -> adv p; ds := DField (ident p) :: !ds; adv p
      | LBrack -> adv p; let e = cond p in expect p RBrack "\"]\""; ds := DIndex e :: !ds
      | _ -> continue := false
    done;
    (match !ds with [] -> () | _ -> expect p Assign "\"=\" after a designator");
    let i = initializer_ p in
    acc := (List.rev !ds, i) :: !acc;
    if kind p == Comma then adv p
    else if kind p != RBrace then fail p "expected \",\" or \"}\" in an initialiser"
  done;
  adv p;
  List.rev !acc

(* ---- statements ---- *)

let mks s sline : stmt = { s; sline }

(* the declarators of a declaration that is not a typedef and not a function definition, after
   the first has been read *)
let rec init_declarators p (s : specs) first ln0 : decl list =
  let one (name, ty, _) ln =
    if name = "" then fail p "a declaration has no name";
    ignore (attributes p []);
    declare_var p name;
    let dinit = if kind p == Assign then begin adv p; Some (initializer_ p) end else None in
    { dname = name; dty = ty; dinit; dstorage = s.sstorage; dconst = false; dalign = s.salign; dline = ln } in
  let acc = ref [one first ln0] in
  while kind p == Comma do
    adv p;
    let ln = line p in
    let d = declarator p s.sty in
    acc := one d ln :: !acc
  done;
  expect p Semi "\";\" after a declaration";
  List.rev !acc

and typedefs p (s : specs) =
  let continue = ref true in
  while !continue do
    let name, ty, _ = declarator p s.sty in
    ignore (attributes p []);
    if name = "" then fail p "a typedef has no name";
    add_typedef p name ty;
    if kind p == Comma then adv p else continue := false
  done;
  expect p Semi "\";\" after a typedef"

and local_decl p : stmt =
  let ln = line p in
  if kind p == Kstatic_assert then begin static_assert p; mks SEmpty ln end
  else begin
    let s = specs p in
    if kind p == Semi then begin adv p; mks SEmpty ln end
    else if s.stypedef then begin typedefs p s; mks SEmpty ln end
    else begin
      let first = declarator p s.sty in
      mks (SDecl (init_declarators p s first ln)) ln
    end
  end

and stmt p : stmt =
  let ln = line p in
  match kind p with
  | LBrace -> block p
  | Semi -> adv p; mks SEmpty ln
  | Kif ->
    adv p;
    expect p LParen "\"(\" after if";
    let c = expr p in
    expect p RParen "\")\"";
    let a = stmt p in
    if kind p == Kelse then begin adv p; let b = stmt p in mks (SIf (c, a, Some b)) ln end
    else mks (SIf (c, a, None)) ln
  | Kwhile ->
    adv p;
    expect p LParen "\"(\" after while";
    let c = expr p in
    expect p RParen "\")\"";
    let b = stmt p in
    mks (SWhile (c, b)) ln
  | Kdo ->
    adv p;
    let b = stmt p in
    expect p Kwhile "\"while\" after the body of do";
    expect p LParen "\"(\"";
    let c = expr p in
    expect p RParen "\")\"";
    expect p Semi "\";\"";
    mks (SDo (b, c)) ln
  | Kfor ->
    adv p;
    expect p LParen "\"(\" after for";
    let saved = enter p in
    let init =
      if kind p == Semi then begin adv p; None end
      else if starts_decl p p.pos then Some (local_decl p)
      else begin
        let l = line p in
        let e = expr p in
        expect p Semi "\";\"";
        Some (mks (SExpr e) l)
      end in
    let c = if kind p == Semi then None else Some (expr p) in
    expect p Semi "\";\"";
    let step = if kind p == RParen then None else Some (expr p) in
    expect p RParen "\")\"";
    let b = stmt p in
    leave p saved;
    mks (SFor (init, c, step, b)) ln
  | Kswitch ->
    adv p;
    expect p LParen "\"(\" after switch";
    let c = expr p in
    expect p RParen "\")\"";
    let b = stmt p in
    mks (SSwitch (c, b)) ln
  | Kcase ->
    adv p;
    let c = cond p in
    expect p Colon "\":\" after case";
    mks (SCase (c, labelled p)) ln
  | Kdefault ->
    adv p;
    expect p Colon "\":\" after default";
    mks (SDefault (labelled p)) ln
  | Kbreak -> adv p; expect p Semi "\";\""; mks SBreak ln
  | Kcontinue -> adv p; expect p Semi "\";\""; mks SContinue ln
  | Kreturn ->
    adv p;
    if kind p == Semi then begin adv p; mks (SReturn None) ln end
    else begin
      let e = expr p in
      expect p Semi "\";\" after return";
      mks (SReturn (Some e)) ln
    end
  | Kgoto ->
    adv p;
    let l = ident p in
    adv p;
    expect p Semi "\";\"";
    mks (SGoto l) ln
  | KId when kind_at p (p.pos + 1) == Colon ->
    let l = ident p in
    p.pos <- p.pos + 2;
    mks (SLabel (l, labelled p)) ln
  | _ ->
    if starts_decl p p.pos then local_decl p
    else begin
      let e = expr p in
      expect p Semi "\";\" after an expression";
      mks (SExpr e) ln
    end

(* what a label is put on: the next statement, or nothing when the block ends there *)
and labelled p : stmt =
  if kind p == RBrace then mks SEmpty (line p) else stmt p

and block p : stmt =
  let ln = line p in
  adv p;
  let saved = enter p in
  let acc = ref [] in
  while kind p != RBrace do
    if kind p == KEof then fail p "a block is not closed";
    acc := stmt p :: !acc
  done;
  adv p;
  leave p saved;
  mks (SBlock (List.rev !acc)) ln

(* ---- the file ---- *)

let external_decl p =
  match kind p with
  | Semi -> adv p
  | Kstatic_assert -> static_assert p
  | _ ->
    let ln = line p in
    let s = specs p in
    if kind p == Semi then adv p
    else if s.stypedef then typedefs p s
    else begin
      let func name ty params attrs body =
        match ty with
        | TFunc (ret, tys, variadic) ->
          let fn_params = match params with Some ps -> ps | None -> List.map (fun t -> "", t) tys in
          GFunc { fn_name = name; fn_ret = ret; fn_params; fn_variadic = variadic;
                  fn_static = s.sstorage = SStatic; fn_attrs = List.rev attrs; fn_body = body; fn_line = ln }
        | _ -> assert false in
      let (name, ty, params) as first = declarator p s.sty in
      let attrs = attributes p s.sattrs in
      match ty, kind p with
      | TFunc _, LBrace when params <> None ->
        if name = "" then fail p "a function has no name";
        let saved = enter p in
        List.iter (fun (n, _) -> declare_var p n) (Option.get params);
        let body = block p in
        leave p saved;
        p.globals <- func name ty params attrs (Some body) :: p.globals
      | _ ->
        let emit (name, ty, params) attrs dln =
          if name = "" then fail p "a declaration has no name";
          match ty with
          | TFunc _ -> p.globals <- func name ty params attrs None :: p.globals
          | _ ->
            let dinit = if kind p == Assign then begin adv p; Some (initializer_ p) end else None in
            (* const in front of a pointer is about what the pointer points to *)
            let rec own = function TArray (t, _) -> own t | TPtr _ -> false | _ -> true in
            p.globals <- GVar { dname = name; dty = ty; dinit; dstorage = s.sstorage; dconst = s.sconst && own ty; dalign = s.salign; dline = dln } :: p.globals in
        emit first attrs ln;
        while kind p == Comma do
          adv p;
          let dln = line p in
          let d = declarator p s.sty in
          let attrs = attributes p s.sattrs in
          emit d attrs dln
        done;
        expect p Semi "\";\" after a declaration"
    end

let parse (toks : Cpp.token array) : unit_ =
  let n = Array.length toks in
  if n = 0 || toks.(n - 1).Cpp.tok <> Cpp.Eof then raise (Error ("the tokens do not end with Eof", 0));
  let kinds = Array.make (n + 2) KEof in
  for i = 0 to n - 1 do
    Array.unsafe_set kinds i
      (match (Array.unsafe_get toks i).Cpp.tok with
       | Cpp.Ident s -> kind_of_ident s
       | Cpp.Punct s -> kind_of_punct s
       | Cpp.IntLit _ -> KInt
       | Cpp.FloatLit _ -> KFloat
       | Cpp.StrLit _ -> KStr
       | Cpp.Eof -> KEof)
  done;
  let p = { toks; kinds; pos = 0; typedefs = Names.create 256; structs = Hashtbl.create 256;
            anon = 0; globals = []; depth = 0; undo = [] } in
  while kind p != KEof do external_decl p done;
  { structs = p.structs; globals = List.rev p.globals }
