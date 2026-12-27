(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Arithmetic on constants, as the target does it. Used when the SSA form is built and by the
   passes that simplify it. *)

open Ir

(* a constant as it is held: sign-extended from its width *)
let norm ty k =
  match ty with
  | I8 -> Int64.shift_right (Int64.shift_left k 56) 56
  | I16 -> Int64.shift_right (Int64.shift_left k 48) 48
  | I32 -> Int64.of_int32 (Int64.to_int32 k)
  | _ -> k

(* its bits, zero-extended *)
let zext ty k =
  match ty with
  | I8 -> Int64.logand k 0xFFL
  | I16 -> Int64.logand k 0xFFFFL
  | I32 -> Int64.logand k 0xFFFFFFFFL
  | _ -> k

let bits ty = 8 * size_of ty

let single x = Int32.float_of_bits (Int32.bits_of_float x)
let fnorm ty x = if ty = F32 then single x else x

let bin ty op a b : operand option =
  match op, a, b with
  | (Add | Sub | Mul | SDiv | UDiv | SRem | URem | And | Or | Xor | Shl | LShr | AShr), C x, C y -> (
      let r k = Some (C (norm ty k)) in
      match op with
      | Add -> r (Int64.add x y)
      | Sub -> r (Int64.sub x y)
      | Mul -> r (Int64.mul x y)
      | And -> r (Int64.logand x y)
      | Or -> r (Int64.logor x y)
      | Xor -> r (Int64.logxor x y)
      | SDiv -> if y = 0L || (y = -1L && x = norm ty (Int64.shift_left 1L (bits ty - 1))) then None else r (Int64.div x y)
      | SRem -> if y = 0L || y = -1L then None else r (Int64.rem x y)
      | UDiv -> if y = 0L then None else r (Int64.unsigned_div (zext ty x) (zext ty y))
      | URem -> if y = 0L then None else r (Int64.unsigned_rem (zext ty x) (zext ty y))
      | Shl -> if y < 0L || y >= Int64.of_int (bits ty) then None else r (Int64.shift_left x (Int64.to_int y))
      | LShr -> if y < 0L || y >= Int64.of_int (bits ty) then None else r (Int64.shift_right_logical (zext ty x) (Int64.to_int y))
      | AShr -> if y < 0L || y >= Int64.of_int (bits ty) then None else r (Int64.shift_right x (Int64.to_int y))
      | _ -> None)
  | (FAdd | FSub | FMul | FDiv), F x, F y ->
      let v = match op with FAdd -> x +. y | FSub -> x -. y | FMul -> x *. y | _ -> x /. y in
      Some (F (fnorm ty v))
  | _ -> None

let cmp c ty a b : operand option =
  let r b = Some (C (if b then 1L else 0L)) in
  match a, b with
  | C x, C y -> (
      let ux = zext ty x and uy = zext ty y in
      let ucmp = Int64.unsigned_compare ux uy in
      match c with
      | Eq -> r (x = y) | Ne -> r (x <> y)
      | Slt -> r (x < y) | Sle -> r (x <= y) | Sgt -> r (x > y) | Sge -> r (x >= y)
      | Ult -> r (ucmp < 0) | Ule -> r (ucmp <= 0) | Ugt -> r (ucmp > 0) | Uge -> r (ucmp >= 0)
      | _ -> None)
  | F (x : float), F y -> (
      match c with
      | FEq -> r (x = y) | FNe -> r (x <> y) | FLt -> r (x < y) | FLe -> r (x <= y) | FGt -> r (x > y) | FGe -> r (x >= y)
      | _ -> None)
  | _ -> None

let conv c from to_ a : operand option =
  match c, a with
  | Zext, C x -> Some (C (norm to_ (zext from x)))
  | Sext, C x -> Some (C x)
  | Trunc, C x -> Some (C (norm to_ x))
  | SiToF, C x -> Some (F (fnorm to_ (Int64.to_float x)))
  | UiToF, C x ->
      let u = zext from x in
      if u >= 0L then Some (F (fnorm to_ (Int64.to_float u))) else None
  | FToSi, F x ->
      (* only where the result is the same on every target: a value in range *)
      if to_ = I64 then (if x > -9.2e18 && x < 9.2e18 then Some (C (Int64.of_float x)) else None)
      else if x > -2147483649.0 && x < 2147483648.0 then Some (C (norm to_ (Int64.of_float x)))
      else None
  | FExt, F x -> Some (F x)
  | FTrunc, F x -> Some (F (single x))
  | Bits, C x -> if to_ = F64 then Some (F (Int64.float_of_bits x)) else if to_ = F32 then Some (F (Int32.float_of_bits (Int64.to_int32 x))) else None
  | Bits, F x -> if to_ = I64 then Some (C (Int64.bits_of_float x)) else if to_ = I32 then Some (C (Int64.of_int32 (Int32.bits_of_float x))) else None
  | _ -> None

(* the instruction as a constant, when it is one *)
let op ty (o : op) : operand option =
  match o with
  | Bin ((VCmpEq8 | VAnd), _, _) -> None
  | Bin (b, x, y) -> bin ty b x y
  | Cmp (c, t, x, y) -> cmp c t x y
  | Conv (c, from, x) -> conv c from ty x
  | Select (C k, a, b) -> Some (if k <> 0L then a else b)
  | Un (FNeg, F x) -> Some (F (-.x))
  | Un (FAbs, F x) -> Some (F (Float.abs x))
  | _ -> None
