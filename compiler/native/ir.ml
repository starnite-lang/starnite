(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The SSA form of the native backend (section 11.7, pipeline step 1).

   A function is a graph of blocks. Every value is a virtual register with one definition (once
   Ssa has run; before that, locals live in stack slots). Structs are never values: they live in
   slots or behind pointers, and the lowering reads and writes their scalar leaves. A pointer is
   an I64. *)

type ty = I8 | I16 | I32 | I64 | F32 | F64 | V128     (* V128: sixteen bytes in one SSE2 register *)

let size_of = function I8 -> 1 | I16 -> 2 | I32 | F32 -> 4 | I64 | F64 -> 8 | V128 -> 16
(* whether a value of the type lives in an SSE register *)
let is_float = function F32 | F64 | V128 -> true | _ -> false
let ty_name = function I8 -> "i8" | I16 -> "i16" | I32 -> "i32" | I64 -> "i64" | F32 -> "f32" | F64 -> "f64" | V128 -> "v128"

type operand =
  | V of int                (* a virtual register *)
  | C of int64              (* an integer constant, sign-extended from the width it is used at *)
  | F of float              (* a floating constant (an F32 one holds a value a float can hold) *)
  | G of string * int       (* the address of a symbol, plus an offset *)
  | A of int * int          (* the address of a stack slot, plus an offset *)

type binop =
  | Add | Sub | Mul | SDiv | UDiv | SRem | URem | And | Or | Xor | Shl | LShr | AShr
  | FAdd | FSub | FMul | FDiv
  | VCmpEq8 | VAnd          (* on V128: each byte all ones where the two are equal, and bitwise and *)

type cmp = Eq | Ne | Slt | Sle | Sgt | Sge | Ult | Ule | Ugt | Uge | FEq | FNe | FLt | FLe | FGt | FGe

type conv = Zext | Sext | Trunc | SiToF | UiToF | FToSi | FToUi | FExt | FTrunc | Bits

type unop = FNeg | FSqrt | FAbs | Clz | Ctz
  | VSplat8                 (* a V128 of sixteen copies of the low byte of an I32 *)
  | VMask                   (* an I32 whose bit n is the top bit of byte n of a V128 *)

type ovf = OAdd | OSub | OMul

(* How a value travels in a call (the System V rules, already applied to its type): alone, as the
   one or two eightbytes of a small struct, which go in registers together or not at all, or as a
   copy in the argument area of the stack, made from the bytes at an address. *)
type arg = AVal of ty * operand | AGroup of (ty * operand) list | AByval of operand * int * int

type callee = Direct of string | Indirect of operand

type call = {
  callee : callee;
  args : arg list;
  rets : ty list;           (* none, one, or the two registers of a small struct *)
  variadic : bool;
  noreturn : bool;
}

type op =
  | Mov of operand
  | Bin of binop * operand * operand
  | Un of unop * operand
  | Cmp of cmp * ty * operand * operand        (* the type is that of the operands; the result is 0 or 1 *)
  | Conv of conv * ty * operand                (* from the given type to the instruction's *)
  | Select of operand * operand * operand      (* the first when the condition is not zero *)
  | Load of operand * int                      (* address, offset *)
  | Store of ty * operand * int * operand      (* address, offset, value *)
  | Memcpy of operand * operand * int          (* to, from, a size known here; the two do not overlap *)
  | Ovf of ovf * bool * operand * operand      (* signed?; dst is the wrapped result, dst2 is 1 when it overflowed *)
  | AtomicAdd of operand * operand             (* address of an I32, what to add; dst is the old value *)
  | Call of call
  | Nop

type instr = { mutable op : op; mutable dst : int; mutable dst2 : int; ty : ty }

type term =
  | Jmp of int
  | Br of operand * int * int * int            (* not zero?, then, else, and a hint: 1 likely taken, -1 unlikely, 0 unknown *)
  | Switch of operand * (int64 * int) list * int
  | Ret of (ty * operand) list
  | Unreachable

type phi = { pdst : int; pty : ty; mutable pargs : (int * operand) list }   (* predecessor, value *)

type block = {
  bid : int;
  mutable phis : phi list;
  mutable body : instr list;
  mutable term : term;
  mutable preds : int list;
  mutable dead : bool;
}

type slot = { ssize : int; salign : int }

type param = PVal of ty * int | PGroup of (ty * int) list | PByval of int * int * int   (* the register that holds its address, size, alignment *)

(* a vector that grows *)
type 'a vec = { mutable arr : 'a array; mutable len : int; fill : 'a }
let vec fill = { arr = Array.make 16 fill; len = 0; fill }
let push v x =
  if v.len = Array.length v.arr then begin
    let a = Array.make (2 * v.len) v.fill in
    Array.blit v.arr 0 a 0 v.len;
    v.arr <- a
  end;
  v.arr.(v.len) <- x;
  v.len <- v.len + 1
let get v i = v.arr.(i)

type func = {
  name : string;
  params : param list;
  rets : ty list;
  variadic : bool;
  noinline : bool;
  always_inline : bool;
  inline_hint : bool;
  static : bool;
  mutable blocks : block array;      (* by bid; the entry is block 0 *)
  mutable nblocks : int;
  vty : ty vec;                      (* the type of each virtual register *)
  slots : slot vec;
  mutable max_out : int;             (* scratch for later passes *)
}

let fresh f ty = push f.vty ty; f.vty.len - 1
let new_slot f size align = push f.slots { ssize = size; salign = align }; f.slots.len - 1

let new_block f =
  let b = { bid = f.nblocks; phis = []; body = []; term = Unreachable; preds = []; dead = false } in
  if f.nblocks = Array.length f.blocks then begin
    let a = Array.make (max 8 (2 * f.nblocks)) b in
    Array.blit f.blocks 0 a 0 f.nblocks;
    f.blocks <- a
  end;
  f.blocks.(f.nblocks) <- b;
  f.nblocks <- f.nblocks + 1;
  b

let iter_blocks f k = for i = 0 to f.nblocks - 1 do let b = f.blocks.(i) in if not b.dead then k b done

let succs = function
  | Jmp b -> [ b ]
  | Br (_, a, b, _) -> if a = b then [ a ] else [ a; b ]
  | Switch (_, cases, d) -> List.sort_uniq compare (d :: List.map snd cases)
  | Ret _ | Unreachable -> []

(* marks blocks that cannot be reached dead, drops them from phis, and recomputes preds *)
let compute_preds f =
  let seen = Array.make f.nblocks false in
  let stack = ref [ 0 ] in
  seen.(0) <- true;
  while !stack <> [] do
    match !stack with
    | b :: rest ->
        stack := rest;
        List.iter (fun s -> if not seen.(s) then (seen.(s) <- true; stack := s :: !stack)) (succs f.blocks.(b).term)
    | [] -> ()
  done;
  for i = 0 to f.nblocks - 1 do
    let b = f.blocks.(i) in
    b.preds <- [];
    if not seen.(i) then begin b.dead <- true; b.body <- []; b.phis <- []; b.term <- Unreachable end
  done;
  for i = 0 to f.nblocks - 1 do
    let b = f.blocks.(i) in
    if not b.dead then List.iter (fun s -> let sb = f.blocks.(s) in sb.preds <- i :: sb.preds) (succs b.term)
  done;
  iter_blocks f (fun b ->
      if b.phis <> [] then
        List.iter (fun p -> p.pargs <- List.filter (fun (pr, _) -> List.mem pr b.preds) p.pargs) b.phis)

(* ---- operands of instructions ---- *)

let arg_operands = function
  | AVal (_, o) -> [ o ]
  | AGroup l -> List.map snd l
  | AByval (o, _, _) -> [ o ]

let op_operands = function
  | Mov a | Un (_, a) | Conv (_, _, a) | Load (a, _) -> [ a ]
  | Bin (_, a, b) | Cmp (_, _, a, b) | Ovf (_, _, a, b) | AtomicAdd (a, b) | Memcpy (a, b, _) -> [ a; b ]
  | Store (_, a, _, v) -> [ a; v ]
  | Select (c, a, b) -> [ c; a; b ]
  | Call c -> (match c.callee with Indirect o -> [ o ] | Direct _ -> []) @ List.concat_map arg_operands c.args
  | Nop -> []

let term_operands = function
  | Br (c, _, _, _) | Switch (c, _, _) -> [ c ]
  | Ret l -> List.map snd l
  | Jmp _ | Unreachable -> []

let map_arg g = function
  | AVal (t, o) -> AVal (t, g o)
  | AGroup l -> AGroup (List.map (fun (t, o) -> (t, g o)) l)
  | AByval (o, s, a) -> AByval (g o, s, a)

let map_op g = function
  | Mov a -> Mov (g a)
  | Un (u, a) -> Un (u, g a)
  | Conv (c, t, a) -> Conv (c, t, g a)
  | Load (a, o) -> Load (g a, o)
  | Bin (b, x, y) -> Bin (b, g x, g y)
  | Cmp (c, t, x, y) -> Cmp (c, t, g x, g y)
  | Ovf (k, s, x, y) -> Ovf (k, s, g x, g y)
  | AtomicAdd (x, y) -> AtomicAdd (g x, g y)
  | Memcpy (x, y, n) -> Memcpy (g x, g y, n)
  | Store (t, a, o, v) -> Store (t, g a, o, g v)
  | Select (c, a, b) -> Select (g c, g a, g b)
  | Call c -> Call { c with callee = (match c.callee with Indirect o -> Indirect (g o) | d -> d); args = List.map (map_arg g) c.args }
  | Nop -> Nop

let map_term g = function
  | Br (c, a, b, h) -> Br (g c, a, b, h)
  | Switch (c, cases, d) -> Switch (g c, cases, d)
  | Ret l -> Ret (List.map (fun (t, o) -> (t, g o)) l)
  | t -> t

(* whether an instruction can be dropped when its results are unused *)
let pure = function
  | Mov _ | Bin ((Add | Sub | Mul | And | Or | Xor | Shl | LShr | AShr | FAdd | FSub | FMul | FDiv | VCmpEq8 | VAnd), _, _)
  | Un _ | Cmp _ | Conv _ | Select _ | Load _ | Ovf _ | Nop -> true
  (* a division traps on zero: kept unless the divisor is a constant that is not zero or minus one *)
  | Bin ((SDiv | UDiv | SRem | URem), _, C k) -> k <> 0L && k <> -1L
  | Bin _ -> false
  | Store _ | Memcpy _ | AtomicAdd _ | Call _ -> false

(* ---- printing, for the compiler's own debugging ---- *)

let show_operand = function
  | V n -> Printf.sprintf "v%d" n
  | C k -> Int64.to_string k
  | F x -> Printf.sprintf "%h" x
  | G (s, 0) -> "@" ^ s
  | G (s, o) -> Printf.sprintf "@%s%+d" s o
  | A (s, o) -> Printf.sprintf "slot%d%+d" s o

let bin_name = function
  | Add -> "add" | Sub -> "sub" | Mul -> "mul" | SDiv -> "sdiv" | UDiv -> "udiv" | SRem -> "srem" | URem -> "urem"
  | And -> "and" | Or -> "or" | Xor -> "xor" | Shl -> "shl" | LShr -> "lshr" | AShr -> "ashr"
  | FAdd -> "fadd" | FSub -> "fsub" | FMul -> "fmul" | FDiv -> "fdiv" | VCmpEq8 -> "vcmpeq8" | VAnd -> "vand"

let cmp_name = function
  | Eq -> "eq" | Ne -> "ne" | Slt -> "slt" | Sle -> "sle" | Sgt -> "sgt" | Sge -> "sge" | Ult -> "ult" | Ule -> "ule"
  | Ugt -> "ugt" | Uge -> "uge" | FEq -> "feq" | FNe -> "fne" | FLt -> "flt" | FLe -> "fle" | FGt -> "fgt" | FGe -> "fge"

let conv_name = function
  | Zext -> "zext" | Sext -> "sext" | Trunc -> "trunc" | SiToF -> "sitof" | UiToF -> "uitof" | FToSi -> "ftosi"
  | FToUi -> "ftoui" | FExt -> "fext" | FTrunc -> "ftrunc" | Bits -> "bits"

let show_arg = function
  | AVal (t, o) -> ty_name t ^ " " ^ show_operand o
  | AGroup l -> "{" ^ String.concat ", " (List.map (fun (t, o) -> ty_name t ^ " " ^ show_operand o) l) ^ "}"
  | AByval (o, s, _) -> Printf.sprintf "byval(%d) %s" s (show_operand o)

let show_op = function
  | Mov a -> show_operand a
  | Bin (b, x, y) -> Printf.sprintf "%s %s, %s" (bin_name b) (show_operand x) (show_operand y)
  | Un (u, a) -> Printf.sprintf "%s %s" (match u with FNeg -> "fneg" | FSqrt -> "fsqrt" | FAbs -> "fabs" | Clz -> "clz" | Ctz -> "ctz" | VSplat8 -> "vsplat8" | VMask -> "vmask") (show_operand a)
  | Cmp (c, t, x, y) -> Printf.sprintf "cmp %s %s %s, %s" (cmp_name c) (ty_name t) (show_operand x) (show_operand y)
  | Conv (c, t, a) -> Printf.sprintf "%s %s %s" (conv_name c) (ty_name t) (show_operand a)
  | Select (c, a, b) -> Printf.sprintf "select %s, %s, %s" (show_operand c) (show_operand a) (show_operand b)
  | Load (a, o) -> Printf.sprintf "load %s%+d" (show_operand a) o
  | Store (t, a, o, v) -> Printf.sprintf "store %s %s%+d, %s" (ty_name t) (show_operand a) o (show_operand v)
  | Memcpy (a, b, n) -> Printf.sprintf "memcpy %s, %s, %d" (show_operand a) (show_operand b) n
  | Ovf (k, s, x, y) -> Printf.sprintf "%s%s.ovf %s, %s" (if s then "s" else "u") (match k with OAdd -> "add" | OSub -> "sub" | OMul -> "mul") (show_operand x) (show_operand y)
  | AtomicAdd (a, b) -> Printf.sprintf "atomic_add %s, %s" (show_operand a) (show_operand b)
  | Call c ->
      Printf.sprintf "call %s(%s)%s"
        (match c.callee with Direct s -> s | Indirect o -> "*" ^ show_operand o)
        (String.concat ", " (List.map show_arg c.args)) (if c.noreturn then " noreturn" else "")
  | Nop -> "nop"

let show_term = function
  | Jmp b -> Printf.sprintf "jmp b%d" b
  | Br (c, a, b, h) -> Printf.sprintf "br %s, b%d, b%d%s" (show_operand c) a b (if h > 0 then " likely" else if h < 0 then " unlikely" else "")
  | Switch (c, cases, d) ->
      Printf.sprintf "switch %s [%s] default b%d" (show_operand c)
        (String.concat "; " (List.map (fun (k, b) -> Printf.sprintf "%Ld: b%d" k b) cases)) d
  | Ret l -> "ret " ^ String.concat ", " (List.map (fun (t, o) -> ty_name t ^ " " ^ show_operand o) l)
  | Unreachable -> "unreachable"

let print_func oc f =
  Printf.fprintf oc "func %s(%s)\n" f.name
    (String.concat ", "
       (List.map (function
            | PVal (t, v) -> Printf.sprintf "%s v%d" (ty_name t) v
            | PGroup l -> "{" ^ String.concat ", " (List.map (fun (t, v) -> Printf.sprintf "%s v%d" (ty_name t) v) l) ^ "}"
            | PByval (v, s, _) -> Printf.sprintf "byval(%d) v%d" s v) f.params));
  for i = 0 to f.slots.len - 1 do
    Printf.fprintf oc "  slot%d: %d bytes, align %d\n" i (get f.slots i).ssize (get f.slots i).salign
  done;
  iter_blocks f (fun b ->
      Printf.fprintf oc "b%d:  ; preds %s\n" b.bid (String.concat " " (List.map string_of_int b.preds));
      List.iter (fun p ->
          Printf.fprintf oc "  v%d = phi %s %s\n" p.pdst (ty_name p.pty)
            (String.concat ", " (List.map (fun (b, o) -> Printf.sprintf "[b%d: %s]" b (show_operand o)) p.pargs))) b.phis;
      List.iter (fun i ->
          if i.dst >= 0 && i.dst2 >= 0 then Printf.fprintf oc "  v%d, v%d = %s %s\n" i.dst i.dst2 (ty_name i.ty) (show_op i.op)
          else if i.dst >= 0 then Printf.fprintf oc "  v%d = %s %s\n" i.dst (ty_name i.ty) (show_op i.op)
          else Printf.fprintf oc "  %s\n" (show_op i.op)) b.body;
      Printf.fprintf oc "  %s\n" (show_term b.term))
