(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The syntax tree of the C that the native backend reads (section 11.7).

   The compiler has no Counted Core of its own yet: the C that cgen writes, with the inline
   functions and macros of the runtime's header, is the one complete form of a program after
   counting, reuse, destination passing and placement. The native backend therefore reads that C,
   and only that C: this is the subset of C11 that cgen and stn_runtime.h use, not the language. *)

type ty =
  | TVoid
  | TInt of int * bool            (* bytes (1, 2, 4, 8), signed *)
  | TFloat                        (* 4 bytes *)
  | TDouble
  | TVec                          (* 16 bytes worked on as one value: an SSE2 register *)
  | TPtr of ty
  | TArray of ty * expr option    (* the length as written; None for [] *)
  | TFunc of ty * ty list * bool  (* result, parameters, variadic *)
  | TStruct of string             (* a key of [structs]: the tag, or "<anonN>" *)
  | TUnion of string

and field = {
  fname : string option;          (* None: an anonymous struct or union member *)
  fty : ty;
  falign : int option;            (* _Alignas(n) *)
}

and sdef = {
  is_union : bool;
  mutable fields : field list option;   (* None while only declared *)
}

and unop = Neg | BNot | LNot | Deref | Addr | PreInc | PreDec | PostInc | PostDec | Plus

and binop =
  | Add | Sub | Mul | Div | Mod | Shl | Shr | Lt | Gt | Le | Ge | Eq | Ne
  | BAnd | BOr | BXor | LAnd | LOr

and expr = { e : edesc; line : int }

and edesc =
  | EInt of int64 * bool * bool          (* value, unsigned (u suffix or INT64 out of int range in hex), 64-bit (l, ll suffix or does not fit 32 bits) *)
  | EFloat of float * bool               (* value, has the f suffix *)
  | EStr of string                       (* the bytes, without the terminator *)
  | EId of string
  | ECall of expr * expr list
  | EUn of unop * expr
  | EBin of binop * expr * expr
  | EAssign of binop option * expr * expr
  | ECond of expr * expr * expr
  | ECast of ty * expr
  | ECompound of ty * init               (* (T){ ... } *)
  | ESizeofT of ty
  | ESizeofE of expr
  | EAlignofT of ty
  | EOffsetof of ty * string             (* __builtin_offsetof(T, member) *)
  | EMember of expr * string
  | EArrow of expr * string
  | EIndex of expr * expr
  | EComma of expr * expr

and init =
  | IExpr of expr
  | IList of (designator list * init) list

and designator = DField of string | DIndex of expr

type storage = SNone | SStatic | SExtern

type decl = {
  dname : string;
  dty : ty;
  dinit : init option;
  dstorage : storage;
  dconst : bool;                         (* a global declared const, itself and not what it points to *)
  dalign : int option;                   (* _Alignas(n) on the declaration *)
  dline : int;
}

type stmt = { s : sdesc; sline : int }

and sdesc =
  | SExpr of expr
  | SDecl of decl list
  | SBlock of stmt list
  | SIf of expr * stmt * stmt option
  | SWhile of expr * stmt
  | SDo of stmt * expr
  | SFor of stmt option * expr option * expr option * stmt   (* init is an SDecl or an SExpr *)
  | SSwitch of expr * stmt
  | SCase of expr * stmt
  | SDefault of stmt
  | SBreak
  | SContinue
  | SReturn of expr option
  | SGoto of string
  | SLabel of string * stmt
  | SEmpty

type attr = ANoinline | AAlwaysInline | ANoreturn | AHot | AInline

type func = {
  fn_name : string;
  fn_ret : ty;
  fn_params : (string * ty) list;        (* "" for an unnamed parameter *)
  fn_variadic : bool;
  fn_static : bool;
  fn_attrs : attr list;
  fn_body : stmt option;                 (* None for a prototype *)
  fn_line : int;
}

type global =
  | GFunc of func
  | GVar of decl
  | GEnum of (string * expr option) list   (* the constants of an enum, in order *)

type unit_ = {
  structs : (string, sdef) Hashtbl.t;
  globals : global list;                   (* in source order; typedefs are resolved by the parser *)
}
