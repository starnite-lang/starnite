(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Syntax tree produced by pass 1 (section 2). *)

type loc = { file : string; line : int; col : int }

let noloc = { file = "<builtin>"; line = 0; col = 0 }

exception Error of string * loc * string (* code, location, message *)

let error code loc fmt = Printf.ksprintf (fun m -> raise (Error (code, loc, m))) fmt

(* a program that is valid but uses something a backend does not support yet *)
exception Unsupported of string * loc

type mode = MBorrow | MMut | MTake

type ty =
  | TyPath of string list * ty list * loc        (* Array[Int], geometry.Vec3 *)
  | TyAny of string * ty list * loc              (* any Figure *)
  | TyFn of (mode * ty) list * ty option * ty list option * loc
      (* params, return, effects (None = effect-polymorphic) *)
  | TyTuple of ty list * loc                     (* () is Unit *)
  | TyOpt of ty * loc                            (* T? *)
  | TyQual of string * ty * loc                  (* iso / frozen / unique *)

let ty_loc = function
  | TyPath (_, _, l) | TyAny (_, _, l) | TyFn (_, _, _, l) | TyTuple (_, l)
  | TyOpt (_, l) | TyQual (_, _, l) -> l

type lit =
  | LInt of string      (* raw text, underscores removed *)
  | LFloat of float
  | LStr of string
  | LChar of int
  | LBool of bool
  | LUnit
  | LDur of int64 * string   (* value, unit *)

type expr = { d : expr_d; loc : loc }

and expr_d =
  | Lit of lit
  | FStr of fpart list
  | Name of string
  | Field of expr * string
  | Call of expr * arg list
  | Bracket of expr * barg list
  | Tuple of expr list
  | ArrayLit of expr list
  | ArrayRepeat of expr * expr                   (* [x; n]: n copies of x *)
  | Comp of expr * comp list
  | MapComp of expr * expr * comp list           (* {k: v for ...} *)
  | SetComp of expr * comp list                  (* {x for ...} *)
  | BraceLit of expr list                        (* set literal (milestone 2) *)
  | MapLit of (expr * expr) list                 (* map literal (milestone 2) *)
  | IfE of expr * expr * expr
  | Lambda of param list * lambda_body
  | Binop of string * expr * expr
  | Unop of string * expr                        (* "-", "not", "try", "iso", "spawn" *)
  | Range of expr * expr
  | Elvis of expr * expr                         (* a ?: b: what an option holds, or b *)
  | BlockE of block                              (* the block of a try statement *)
  | Handle of expr * handler                     (* handle e by h, or handle e: with an arm for each operation (section 7.3) *)

and fpart = FLit of string | FExpr of expr

and handler = HBy of expr | HArms of harm list

(* op(params) -> block: what the operation does where the handled expression performs it *)
and harm = { hop : string; hparams : param list; hbody : block; hloc : loc }

and arg = { aname : string option; amode : mode option; aexpr : expr; aloc : loc }

and barg = BExpr of expr | BType of ty

and comp = { cpat : pattern; citer : expr; cif : expr option }

and lambda_body = LExpr of expr | LAssign of expr * string * expr

and param = {
  pmode : mode;
  pname : string;
  pty : ty option;
  pdefault : expr option;
  ploc : loc;
  plocal : bool;                 (* declared local: it does not outlive the call (section 10.5) *)
}

and pattern = { p : pattern_d; ploc_ : loc }

and pattern_d =
  | PWild
  | PVar of string
  | PLit of lit
  | PNeg of lit                                   (* -1 in a pattern *)
  | PCtor of string list * pattern list option   (* None = no parentheses *)
  | PTuple of pattern list
  | PArray of pattern list * bool                (* [a, b] and [a, b, ..]: an array of that length, or at least it *)

and stmt = { s : stmt_d; sloc : loc }

and stmt_d =
  | Let of pattern * ty option * expr
  | Var of bool * string * ty option * expr       (* shared? *)
  | Assign of expr * string * expr                (* place, op ("=", "+=", ...), value *)
  | Return of expr option
  | Break
  | Continue
  | Check of expr
  | Lend of bool * expr
  | Yield of expr                                 (* yield e: the next value of a `-> yield T` function *)
  | Resume of expr option
  | Assert of expr
  | AssertFails of ty * expr
  | AssertSnapshot of expr
  | Expr of expr
  | If of (expr * block) list * block option
  | Match of expr * arm list
  | For of bool * pattern * mode * expr * block   (* par?, pattern, mode, iterable *)
  | While of expr * block
  | LocalFn of fn_def
  | With of string * expr * block                 (* with name = e: block (section 6.5) *)

and block = stmt list

(* amust_leave: the else of a `let ... else`, which may not run on into what follows *)
and arm = { apat : pattern; aguard : expr option; abody : block; arm_loc : loc; amust_leave : bool }

and fn_def = {
  fname : string;
  fexport : bool;
  fmods : string list;
  fgenerics : gparam list;
  fparams : param list;
  fret : ty option;
  fret_lend : string option;       (* Some "lend" / Some "lend mut" *)
  feffects : ty list option;       (* None = no ! list written *)
  fwhere : expr option;
  fensures : expr option;
  fbody : block option;
  floc : loc;
}

and gparam = { gname : string; gbounds : ty list; gloc : loc }

type field = { fdname : string option; fdty : ty; fddefault : expr option; fdloc : loc }

type variant = { vname : string; vfields : field list option; vloc : loc }

type type_body =
  | BStruct of field list
  | BData of variant list
  | BAlias of ty
  | BNone

type type_def = {
  tname : string;
  texport : bool;
  tresource : bool;
  topen : bool;
  trepr : string option;
  tgenerics : gparam list;
  tbody : type_body;
  tloc : loc;
}

type trait_def = {
  trname : string;
  trexport : bool;
  trgenerics : gparam list;
  trmethods : fn_def list;
  trloc : loc;
}

(* Shorter ways to write an impl (section 3.4). Each stands for the methods it is expanded to
   before the program is checked, so an impl written with one is an impl like any other.
     SVia [f; g]      every method calls the same method on the field x.f.g of its first parameter
     STable entries   `{ name = value, ... }`: each method named is the function its value gives
     SSingle e        `= e`, for a trait with one method: that method is the function e
     SScope           nothing written: each method is the function of that name in scope
     SNot             `Type: !Show`: the type is declared without the trait, and no impl is made *)
type sugar = SNone | SVia of string list | STable of (string * expr * loc) list | SSingle of expr | SScope | SNot

type impl_def = {
  igenerics : gparam list;
  itrait : string list;
  itargs : ty list;
  ifor : ty;
  imethods : fn_def list;
  iloc : loc;
  isugar : sugar;
}

type test_def = {
  tsname : string;
  tsrejects : string option;
  tsparams : param list;          (* a property test: `for x: T, y: U` (section 20.2) *)
  tswhere : expr option;          (* its `where` clause *)
  tsbody : block;
  tsloc : loc;
}

(* extern "C" from "lib": the functions of a foreign library, each with the C symbol it names
   when that is not its own name (section 18.1) *)
type extern_def = { xabi : string; xlib : string; xfns : (fn_def * string option) list; xloc : loc }

type item =
  | IFn of fn_def
  | IType of type_def
  | ITrait of trait_def
  | IImpl of impl_def
  | IConst of string * bool * ty option * expr * loc
  | ITest of test_def
  | IImport of string list * string option * loc
  | IEffect of trait_def                         (* effect Name: the signatures of its operations (section 7.3) *)
  | IExtern of extern_def

type file = { items : item list; path : string }
