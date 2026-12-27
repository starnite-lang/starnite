(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Instruction selection for x86-64 (section 11.7, pipeline step 3): from the SSA form to machine
   instructions over virtual registers, with phis turned into moves on the edges.

   Machine register 32 + n is the form's register n; temporaries made here are new registers of
   the function. Places in the frame are named through the bases of Mach until Regalloc lays the
   frame out. *)

open Ir
open Mach
module X = X86

type pool = {
  consts : (int64 * int, string) Hashtbl.t;
  mutable pdata : (string * Bytes.t * int) list;     (* name, bytes, alignment: read-only data *)
  mutable npool : int;
}

let new_pool () = { consts = Hashtbl.create 64; pdata = []; npool = 0 }

type st = {
  f : func;
  pool : pool;
  local : string -> bool;          (* a symbol of this program or of the runtime: reached without the GOT *)
  def : instr option array;
  nuses : int array;
  deferred : bool array;           (* compares made where they are branched on *)
  fused : bool array;              (* overflow flags branched on at once *)
  mutable out : mi list;
  mutable freq : float;
  mutable nlabel : int;
  mutable out_size : int;
  mutable hoisted : (int64 * int) list;     (* wide constants used in loops, each made once on entry *)
}

let ins st i = st.out <- { ins = i; xuse = []; xdef = []; freq = st.freq; keep = false } :: st.out
let ins_keep st i = st.out <- { ins = i; xuse = []; xdef = []; freq = st.freq; keep = true } :: st.out
let insx st i xuse xdef = st.out <- { ins = i; xuse; xdef; freq = st.freq; keep = false } :: st.out
let tmp st ty = 32 + fresh st.f ty
let r n = 32 + n
let sz ty = if ty = I64 then X.Q else X.L
let msz = function I8 -> X.B | I16 -> X.W | I32 | F32 -> X.L | I64 | F64 | V128 -> X.Q
let fsz ty = if ty = F32 then X.FS else X.FD
let fits32 k = Int64.compare k (-0x80000000L) >= 0 && Int64.compare k 0x7FFFFFFFL <= 0
let new_label st = st.nlabel <- st.nlabel + 1; st.nlabel - 1
let def_of st n = if n < Array.length st.def then st.def.(n) else None
let uses_of st n = if n < Array.length st.nuses then st.nuses.(n) else 2

let pool_sym st (bits : int64) size : string =
  match Hashtbl.find_opt st.pool.consts (bits, size) with
  | Some s -> s
  | None ->
      st.pool.npool <- st.pool.npool + 1;
      let name = Printf.sprintf ".LC%d" st.pool.npool in
      let b = Bytes.create size in
      (match size with
       | 4 -> Bytes.set_int32_le b 0 (Int64.to_int32 bits)
       | 8 -> Bytes.set_int64_le b 0 bits
       | _ -> Bytes.set_int64_le b 0 bits; Bytes.set_int64_le b 8 bits);
      st.pool.pdata <- (name, b, size) :: st.pool.pdata;
      Hashtbl.replace st.pool.consts (bits, size) name;
      name

let fbits ty x = if ty = F32 then Int64.logand (Int64.of_int32 (Int32.bits_of_float x)) 0xFFFFFFFFL else Int64.bits_of_float x
let fmem st ty x = { no_mem with sym = Some (pool_sym st (fbits ty x) (size_of ty)) }

(* an integer operand in a register *)
let ireg st ty (o : operand) : int =
  match o with
  | V n -> r n
  | C k when ty = I64 && not (fits32 k) && st.freq >= 10.0 -> (
      (* a constant too wide to be part of an instruction, in a loop: one register holds it for the function *)
      match List.assoc_opt k st.hoisted with
      | Some t -> t
      | None -> let t = tmp st I64 in st.hoisted <- (k, t) :: st.hoisted; t)
  | C k -> let t = tmp st (if ty = I64 then I64 else I32) in ins st (X.Mov (sz ty, X.Reg t, X.Imm k)); t
  | G (s, off) ->
      let t = tmp st I64 in
      if st.local s then ins st (X.Lea (X.Q, t, { no_mem with sym = Some s; disp = off }))
      else begin
        ins st (X.MovGot (t, s));
        if off <> 0 then ins st (X.Alu (X.Add, X.Q, X.Reg t, X.Imm (Int64.of_int off)))
      end;
      t
  | A (s, off) -> let t = tmp st I64 in ins st (X.Lea (X.Q, t, { no_mem with base = slot_base s; disp = off })); t
  | F _ -> failwith "isel: a float where an integer is needed"

(* an integer operand as the source of an instruction: a register, or a constant that fits *)
let iopnd st ty (o : operand) : X.opnd =
  match o with
  | C k when ty <> I64 || fits32 k -> X.Imm k
  | _ -> X.Reg (ireg st ty o)

let freg st ty (o : operand) : int =
  match o with
  | V n -> r n
  | F x ->
      let t = tmp st ty in
      if Int64.bits_of_float x = 0L then ins st (X.Fxor (X.FS, t, X.Reg t)) else ins st (X.Fmov (fsz ty, X.Reg t, X.Mem (fmem st ty x)));
      t
  | _ -> failwith "isel: an integer where a float is needed"

let fopnd st ty (o : operand) : X.opnd = match o with F x -> X.Mem (fmem st ty x) | _ -> X.Reg (freg st ty o)

(* d = o, for a register of either kind *)
let mov_to st ty (d : int) (o : operand) =
  if is_float ty then begin
    match o with
    | F x when Int64.bits_of_float x = 0L -> ins st (X.Fxor (X.FS, d, X.Reg d))
    | F x -> ins st (X.Fmov (fsz ty, X.Reg d, X.Mem (fmem st ty x)))
    | _ -> ins st (X.Fmov (fsz ty, X.Reg d, X.Reg (freg st ty o)))
  end else begin
    match o with
    | V n -> ins st (X.Mov (sz ty, X.Reg d, X.Reg (r n)))
    | C k -> ins st (X.Mov (sz ty, X.Reg d, X.Imm k))
    | G (s, off) when st.local s -> ins st (X.Lea (X.Q, d, { no_mem with sym = Some s; disp = off }))
    | G (s, off) ->
        ins st (X.MovGot (d, s));
        if off <> 0 then ins st (X.Alu (X.Add, X.Q, X.Reg d, X.Imm (Int64.of_int off)))
    | A (s, off) -> ins st (X.Lea (X.Q, d, { no_mem with base = slot_base s; disp = off }))
    | F _ -> failwith "isel: a float moved to an integer register"
  end

let scaled st i : (int * int) option =
  match def_of st i with
  | Some { op = Bin (Mul, V j, C ((2L | 4L | 8L) as s)); ty = I64 } -> Some (r j, Int64.to_int s)
  | Some { op = Bin (Shl, V j, C ((1L | 2L | 3L) as k)); ty = I64 } -> Some (r j, 1 lsl Int64.to_int k)
  | _ -> None

let small_disp d = d > -0x40000000 && d < 0x40000000

(* The memory at an address plus an offset, with the additions that make the address taken into
   the addressing mode. The registers of those additions are still what they were: a phi's
   register changes only on the way into its block, which is passed again before any use. *)
let rec amem st (a : operand) (off : int) : X.mem =
  match a with
  | A (s, o) -> { no_mem with base = slot_base s; disp = o + off }
  | G (s, o) when st.local s -> { no_mem with sym = Some s; disp = o + off }
  | G (s, o) -> let t = tmp st I64 in ins st (X.MovGot (t, s)); { no_mem with base = t; disp = o + off }
  | C _ | F _ -> { no_mem with base = ireg st I64 a; disp = off }
  | V n -> (
      match def_of st n with
      | Some { op = Bin (Add, V b, C k); ty = I64 } when fits32 k && small_disp (Int64.to_int k + off) -> amem st (V b) (off + Int64.to_int k)
      | Some { op = Bin (Add, A (s, o), V i); ty = I64 } | Some { op = Bin (Add, V i, A (s, o)); ty = I64 } ->
          let idx, sc = match scaled st i with Some x -> x | None -> (r i, 1) in
          { base = slot_base s; index = idx; scale = sc; disp = o + off; sym = None }
      | Some { op = Bin (Add, V b, V i); ty = I64 } -> (
          match scaled st i with
          | Some (j, sc) -> { base = r b; index = j; scale = sc; disp = off; sym = None }
          | None -> (
              match scaled st b with
              | Some (j, sc) -> { base = r i; index = j; scale = sc; disp = off; sym = None }
              | None -> { base = r b; index = r i; scale = 1; disp = off; sym = None }))
      | _ -> { no_mem with base = r n; disp = off })

let moff (m : X.mem) k = { m with disp = m.disp + k }

(* n bytes from one place to another *)
let copy st (md : X.mem) (ms : X.mem) n =
  let t = tmp st I64 in
  let rec go off left =
    let step size s =
      ins st (X.Mov (s, X.Reg t, X.Mem (moff ms off)));
      ins st (X.Mov (s, X.Mem (moff md off), X.Reg t));
      go (off + size) (left - size) in
    if left >= 8 then step 8 X.Q else if left >= 4 then step 4 X.L else if left >= 2 then step 2 X.W else if left = 1 then step 1 X.B in
  go 0 n

let copy_big st (d : operand) (s : operand) n =
  if n <= 128 then copy st (amem st d 0) (amem st s 0) n
  else begin
    let rd = ireg st I64 d and rs = ireg st I64 s in
    ins st (X.Mov (X.Q, X.Reg X.rdi, X.Reg rd));
    ins st (X.Mov (X.Q, X.Reg X.rsi, X.Reg rs));
    ins st (X.Mov (X.Q, X.Reg X.rcx, X.Imm (Int64.of_int n)));
    ins st X.RepMovsb
  end

(* a value into memory *)
let store_val st ty (m : X.mem) (v : operand) =
  if ty = V128 then ins st (X.Vmov (X.Mem m, X.Reg (freg st ty v)))
  else if is_float ty then begin
    match v with
    | F x ->
        let bits = fbits ty x in
        if ty = F32 then ins st (X.Mov (X.L, X.Mem m, X.Imm bits))
        else if fits32 bits then ins st (X.Mov (X.Q, X.Mem m, X.Imm bits))
        else begin
          let t = tmp st I64 in
          ins st (X.Mov (X.Q, X.Reg t, X.Imm bits));
          ins st (X.Mov (X.Q, X.Mem m, X.Reg t))
        end
    | _ -> ins st (X.Fmov (fsz ty, X.Mem m, X.Reg (freg st ty v)))
  end else begin
    match v with
    | C k when ty <> I64 || fits32 k -> ins st (X.Mov (msz ty, X.Mem m, X.Imm (Fold.norm ty k)))
    | _ -> ins st (X.Mov (msz ty, X.Mem m, X.Reg (ireg st (if ty = I64 then I64 else I32) v)))
  end

type cond = CC of X.cc | CFeq | CFne

let negate (c : X.cc) : X.cc =
  match c with
  | X.O -> X.NO | X.NO -> X.O | X.B_ -> X.AE | X.AE -> X.B_ | X.E -> X.NE | X.NE -> X.E | X.BE -> X.A | X.A -> X.BE
  | X.S -> X.NS | X.NS -> X.S | X.P -> X.NP | X.NP -> X.P | X.LT -> X.GE | X.GE -> X.LT | X.LE -> X.G | X.G -> X.LE

(* sets the flags for a comparison and says which condition holds when it is true *)
let emit_cmp st (c : cmp) ty (a : operand) (b : operand) : cond =
  match c with
  | FLt -> ins st (X.Fcmp (fsz ty, freg st ty b, fopnd st ty a)); CC X.A
  | FLe -> ins st (X.Fcmp (fsz ty, freg st ty b, fopnd st ty a)); CC X.AE
  | FGt -> ins st (X.Fcmp (fsz ty, freg st ty a, fopnd st ty b)); CC X.A
  | FGe -> ins st (X.Fcmp (fsz ty, freg st ty a, fopnd st ty b)); CC X.AE
  | FEq -> ins st (X.Fcmp (fsz ty, freg st ty a, fopnd st ty b)); CFeq
  | FNe -> ins st (X.Fcmp (fsz ty, freg st ty a, fopnd st ty b)); CFne
  | _ ->
      let swap = (match a, b with C _, C _ -> false | C _, _ -> true | _ -> false) in
      let a, b = if swap then (b, a) else (a, b) in
      let c = if not swap then c else (match c with Slt -> Sgt | Sgt -> Slt | Sle -> Sge | Sge -> Sle | Ult -> Ugt | Ugt -> Ult | Ule -> Uge | Uge -> Ule | c -> c) in
      let masked = (match a, b, c with
          | V n, C 0L, (Eq | Ne) when uses_of st n = 1 -> (
              match def_of st n with
              | Some { op = Bin (And, V x, C k); ty = t } when t = ty && fits32 k && not (ty = I64 && Int64.compare k 0L < 0) -> Some (x, k)
              | _ -> None)
          | _ -> None) in
      (match masked with
       | Some (x, k) -> ins st (X.Test (sz ty, X.Reg (r x), X.Imm k))       (* a mask that is only tested is tested where it is *)
       | None ->
           let ra = ireg st ty a in
           match b, c with
           | C 0L, (Eq | Ne) -> ins st (X.Test (sz ty, X.Reg ra, X.Reg ra))
           | _ -> ins st (X.Alu (X.Cmp, sz ty, X.Reg ra, iopnd st ty b)));
      CC (match c with
          | Eq -> X.E | Ne -> X.NE | Slt -> X.LT | Sle -> X.LE | Sgt -> X.G | Sge -> X.GE
          | Ult -> X.B_ | Ule -> X.BE | Ugt -> X.A | _ -> X.AE)

(* the condition an operand that is tested stands for: its own compare, made here, or a test of it *)
let cond_of st (c : operand) : cond =
  match c with
  | V n when n < Array.length st.deferred && st.deferred.(n) -> (
      match def_of st n with
      | Some { op = Cmp (k, t, a, b) } -> emit_cmp st k t a b
      | _ -> failwith "isel: a deferred compare without its instruction")
  | V n when n < Array.length st.fused && st.fused.(n) -> (
      match def_of st n with
      | Some { op = Ovf (k, signed, _, _) } -> CC (if signed || k = OMul && signed then X.O else if k = OMul then X.B_ else X.B_)
      | _ -> failwith "isel: a fused overflow flag without its instruction")
  | V n -> (
      let ty = get st.f.vty n in
      match def_of st n with
      | Some { op = Bin (And, V x, C k) } when uses_of st n = 1 && fits32 k && not (ty = I64 && Int64.compare k 0L < 0) ->
          (* a mask that is only tested is tested where it is *)
          ins st (X.Test (sz ty, X.Reg (r x), X.Imm k));
          CC X.NE
      | _ ->
          ins st (X.Test (sz ty, X.Reg (r n), X.Reg (r n)));
          CC X.NE)
  | _ ->
      let t = ireg st I64 c in
      ins st (X.Test (X.Q, X.Reg t, X.Reg t));
      CC X.NE

let sel_call st (i : instr) (c : call) =
  let shapes = List.map (function
      | AVal (t, _) -> SVal (is_float t)
      | AGroup l -> SGroup (List.map (fun (t, _) -> is_float t) l)
      | AByval (_, s, a) -> SByval (s, a)) c.args in
  let locs, stack, nsse = assign shapes in
  st.out_size <- max st.out_size stack;
  let out off = { no_mem with base = X.rsp; disp = off } in
  (* copies first: a large one uses the registers the arguments travel in *)
  List.iter2 (fun a l ->
      match a, l with
      | AByval (src, size, _), [ LStack off ] ->
          if size <= 128 then copy st (out off) (amem st src 0) size
          else begin
            let rs = ireg st I64 src in
            ins st (X.Lea (X.Q, X.rdi, out off));
            ins st (X.Mov (X.Q, X.Reg X.rsi, X.Reg rs));
            ins st (X.Mov (X.Q, X.Reg X.rcx, X.Imm (Int64.of_int size)));
            ins st X.RepMovsb
          end
      | _ -> ()) c.args locs;
  let pieces = List.concat (List.map2 (fun a l ->
      match a with
      | AVal (t, o) -> [ (t, o, List.hd l) ]
      | AGroup ps -> List.map2 (fun (t, o) loc -> (t, o, loc)) ps l
      | AByval _ -> []) c.args locs) in
  List.iter (fun (t, o, loc) -> match loc with LStack off -> store_val st (if is_float t then t else I64) (out off) (match o with C k -> C k | o -> o) | LReg _ -> ()) pieces;
  let target = match c.callee with Indirect o -> Some (ireg st I64 o) | Direct _ -> None in
  let used = ref [] in
  List.iter (fun (t, o, loc) -> match loc with LReg p -> mov_to st t p o; used := p :: !used | LStack _ -> ()) pieces;
  if c.variadic then begin
    ins st (X.Mov (X.L, X.Reg X.rax, X.Imm (Int64.of_int nsse)));
    used := X.rax :: !used
  end;
  (match target with
   | Some t -> insx st (X.CallInd (X.Reg t)) !used caller_saved
   | None -> insx st (X.Call (match c.callee with Direct s -> s | _ -> "")) !used caller_saved);
  let ints = ref [ X.rax; X.rdx ] and floats = ref [ X.xmm 0; X.xmm 1 ] in
  List.iteri (fun k t ->
      let d = if k = 0 then i.dst else i.dst2 in
      let src = if is_float t then (let p = List.hd !floats in floats := List.tl !floats; p) else (let p = List.hd !ints in ints := List.tl !ints; p) in
      if d >= 0 then begin
        if is_float t then ins st (X.Fmov (fsz t, X.Reg (r d), X.Reg src)) else ins st (X.Mov (sz t, X.Reg (r d), X.Reg src))
      end) c.rets

(* a value that is two shifts of one value put together, which make a rotation: the value and how far left *)
let rotation st ty a b : (int * int) option =
  let bits = if ty = I64 then 64 else 32 in
  let one x = uses_of st x = 1 in
  match def_of st a, def_of st b with
  | Some { op = Bin (Shl, V x, C n) }, Some { op = Bin (LShr, V y, C m) } when x = y && one a && one b && Int64.to_int n + Int64.to_int m = bits && n <> 0L && m <> 0L -> Some (x, Int64.to_int n)
  | Some { op = Bin (LShr, V y, C m) }, Some { op = Bin (Shl, V x, C n) } when x = y && one a && one b && Int64.to_int n + Int64.to_int m = bits && n <> 0L && m <> 0L -> Some (x, Int64.to_int n)
  | _ -> None

(* the multiplier and the shift that divide a signed 64-bit number by d, for d of 2 and more
   either side of zero (Hacker's Delight, second edition, figure 10-1) *)
let magic64 (d : int64) : int64 * int =
  let two63 = Int64.min_int in
  let ad = Int64.abs d in
  let t = Int64.add two63 (Int64.shift_right_logical d 63) in
  let anc = Int64.sub (Int64.sub t 1L) (Int64.unsigned_rem t ad) in
  let p = ref 63 in
  let q1 = ref (Int64.unsigned_div two63 anc) in
  let r1 = ref (Int64.sub two63 (Int64.mul !q1 anc)) in
  let q2 = ref (Int64.unsigned_div two63 ad) in
  let r2 = ref (Int64.sub two63 (Int64.mul !q2 ad)) in
  let again = ref true in
  while !again do
    incr p;
    q1 := Int64.shift_left !q1 1; r1 := Int64.shift_left !r1 1;
    if Int64.unsigned_compare !r1 anc >= 0 then begin q1 := Int64.add !q1 1L; r1 := Int64.sub !r1 anc end;
    q2 := Int64.shift_left !q2 1; r2 := Int64.shift_left !r2 1;
    if Int64.unsigned_compare !r2 ad >= 0 then begin q2 := Int64.add !q2 1L; r2 := Int64.sub !r2 ad end;
    let delta = Int64.sub ad !r2 in
    again := Int64.unsigned_compare !q1 delta < 0 || (!q1 = delta && !r1 = 0L)
  done;
  let m = Int64.add !q2 1L in
  ((if Int64.compare d 0L < 0 then Int64.neg m else m), !p - 64)

(* d = x / k or x % k for a constant k, signed, without a division: shifts when k is a power of
   two, and otherwise the upper half of a product and a correction *)
let div_const st ty (rem : bool) (d : int) (x : int) (k : int64) =
  let k = Fold.norm ty k in
  let s = sz ty in
  let bits = if ty = I64 then 64 else 32 in
  let pow2 = Int64.compare k 0L > 0 && Int64.logand k (Int64.pred k) = 0L in
  if pow2 then begin
    let n = (let rec go n v = if v = 1L then n else go (n + 1) (Int64.shift_right_logical v 1) in go 0 k) in
    (* what must be added to a negative number for the shift to round toward zero *)
    let t = tmp st ty in
    ins st (X.Mov (s, X.Reg t, X.Reg x));
    if n > 1 then ins st (X.ShImm (X.Sar, s, X.Reg t, bits - 1));
    ins st (X.ShImm (X.Shr, s, X.Reg t, bits - n));
    if not rem then begin
      let q = tmp st ty in
      ins st (X.Lea (s, q, { no_mem with base = t; index = x }));
      ins st (X.ShImm (X.Sar, s, X.Reg q, n));
      ins st (X.Mov (s, X.Reg d, X.Reg q))
    end else begin
      let u = tmp st ty in
      ins st (X.Lea (s, u, { no_mem with base = t; index = x }));
      ins st (X.Alu (X.And, s, X.Reg u, iopnd st ty (C (Int64.pred k))));
      ins st (X.Alu (X.Sub, s, X.Reg u, X.Reg t));
      ins st (X.Mov (s, X.Reg d, X.Reg u))
    end
  end else begin
    (* in 64 bits whatever the width: a 32-bit number is widened first *)
    let x64 = if ty = I64 then x else (let t = tmp st I64 in ins st (X.Movsx (X.Q, t, X.L, X.Reg x)); t) in
    let m, sh = magic64 k in
    let q = tmp st I64 in
    let mr = ireg st I64 (C m) in
    ins st (X.Mov (X.Q, X.Reg X.rax, X.Reg x64));
    ins st (X.Imul1 (X.Q, X.Reg mr));
    ins st (X.Mov (X.Q, X.Reg q, X.Reg X.rdx));
    if Int64.compare k 0L > 0 && Int64.compare m 0L < 0 then ins st (X.Alu (X.Add, X.Q, X.Reg q, X.Reg x64));
    if Int64.compare k 0L < 0 && Int64.compare m 0L > 0 then ins st (X.Alu (X.Sub, X.Q, X.Reg q, X.Reg x64));
    if sh > 0 then ins st (X.ShImm (X.Sar, X.Q, X.Reg q, sh));
    let sign = tmp st I64 in
    ins st (X.Mov (X.Q, X.Reg sign, X.Reg x64));
    ins st (X.ShImm (X.Shr, X.Q, X.Reg sign, 63));
    (* the quotient rounds down: one more when the number is negative, one less when the divisor is *)
    let q2 = tmp st I64 in
    if Int64.compare k 0L > 0 then ins st (X.Lea (X.Q, q2, { no_mem with base = q; index = sign }))
    else begin
      ins st (X.Mov (X.Q, X.Reg q2, X.Reg q));
      ins st (X.ShImm (X.Shr, X.Q, X.Reg q2, 63));
      ins st (X.Alu (X.Add, X.Q, X.Reg q2, X.Reg q))
    end;
    if not rem then ins st (X.Mov (s, X.Reg d, X.Reg q2))
    else begin
      let p = tmp st I64 in
      if fits32 k then ins st (X.Imul3 (X.Q, p, X.Reg q2, Int64.to_int k))
      else begin ins st (X.Mov (X.Q, X.Reg p, X.Imm k)); ins st (X.Imul (X.Q, p, X.Reg q2)) end;
      let u = tmp st I64 in
      ins st (X.Mov (X.Q, X.Reg u, X.Reg x64));
      ins st (X.Alu (X.Sub, X.Q, X.Reg u, X.Reg p));
      ins st (X.Mov (s, X.Reg d, X.Reg u))
    end
  end

(* the multiplier, the shift, and whether the longer sequence is needed, that divide an unsigned
   64-bit number by d, for d of 2 and more (Hacker's Delight, second edition, figure 10-2) *)
let magicu64 (d : int64) : int64 * int * bool =
  let ult a b = Int64.unsigned_compare a b < 0 and uge a b = Int64.unsigned_compare a b >= 0 in
  let two63 = Int64.min_int in
  let nc = Int64.sub (-1L) (Int64.unsigned_rem (Int64.neg d) d) in
  let p = ref 63 in
  let q1 = ref (Int64.unsigned_div two63 nc) in
  let r1 = ref (Int64.sub two63 (Int64.mul !q1 nc)) in
  let q2 = ref (Int64.unsigned_div Int64.max_int d) in
  let r2 = ref (Int64.sub Int64.max_int (Int64.mul !q2 d)) in
  let add = ref false in
  let again = ref true in
  while !again do
    incr p;
    if uge !r1 (Int64.sub nc !r1) then begin q1 := Int64.add (Int64.shift_left !q1 1) 1L; r1 := Int64.sub (Int64.shift_left !r1 1) nc end
    else begin q1 := Int64.shift_left !q1 1; r1 := Int64.shift_left !r1 1 end;
    if uge (Int64.add !r2 1L) (Int64.sub d !r2) then begin
      if uge !q2 Int64.max_int then add := true;
      q2 := Int64.add (Int64.shift_left !q2 1) 1L;
      r2 := Int64.sub (Int64.add (Int64.shift_left !r2 1) 1L) d
    end else begin
      if uge !q2 two63 then add := true;
      q2 := Int64.shift_left !q2 1;
      r2 := Int64.add (Int64.shift_left !r2 1) 1L
    end;
    let delta = Int64.sub (Int64.sub d 1L) !r2 in
    again := !p < 128 && (ult !q1 delta || (!q1 = delta && !r1 = 0L))
  done;
  (Int64.add !q2 1L, !p - 64, !add)

(* d = x / k or x % k for a constant k, unsigned, without a division. A 32-bit number times
   2^64 / k rounded up has the quotient as its upper half; a 64-bit one takes the multiplier
   above and, for some divisors, one more step. *)
let udiv_const st ty (rem : bool) (d : int) (x : int) (k : int64) =
  let s = sz ty in
  let pow2 = Int64.logand k (Int64.pred k) = 0L in
  if pow2 then begin
    let n = (let rec go n v = if v = 1L then n else go (n + 1) (Int64.shift_right_logical v 1) in go 0 k) in
    ins st (X.Mov (s, X.Reg d, X.Reg x));
    if rem then ins st (X.Alu (X.And, s, X.Reg d, iopnd st ty (C (Int64.pred k)))) else ins st (X.ShImm (X.Shr, s, X.Reg d, n))
  end else begin
    let q = tmp st I64 in
    if ty = I32 then begin
      let m = Int64.add (Int64.unsigned_div (-1L) k) 1L in         (* 2^64 / k, rounded up: k does not divide 2^64 *)
      let mr = ireg st I64 (C m) in
      ins_keep st (X.Mov (X.L, X.Reg X.rax, X.Reg x));
      ins st (X.Mul1 (X.Q, X.Reg mr));
      ins st (X.Mov (X.Q, X.Reg q, X.Reg X.rdx))
    end else begin
      let m, sh, add = magicu64 k in
      let mr = ireg st I64 (C m) in
      ins st (X.Mov (X.Q, X.Reg X.rax, X.Reg x));
      ins st (X.Mul1 (X.Q, X.Reg mr));
      ins st (X.Mov (X.Q, X.Reg q, X.Reg X.rdx));
      if add then begin
        let t = tmp st I64 in
        ins st (X.Mov (X.Q, X.Reg t, X.Reg x));
        ins st (X.Alu (X.Sub, X.Q, X.Reg t, X.Reg q));
        ins st (X.ShImm (X.Shr, X.Q, X.Reg t, 1));
        ins st (X.Alu (X.Add, X.Q, X.Reg q, X.Reg t));
        if sh > 1 then ins st (X.ShImm (X.Shr, X.Q, X.Reg q, sh - 1))
      end else if sh > 0 then ins st (X.ShImm (X.Shr, X.Q, X.Reg q, sh))
    end;
    if not rem then ins st (X.Mov (s, X.Reg d, X.Reg q))
    else begin
      let p = tmp st I64 in
      if fits32 k then ins st (X.Imul3 (X.Q, p, X.Reg q, Int64.to_int k))
      else begin ins st (X.Mov (X.Q, X.Reg p, X.Imm k)); ins st (X.Imul (X.Q, p, X.Reg q)) end;
      let u = tmp st I64 in
      ins st (X.Mov (X.Q, X.Reg u, X.Reg x));
      ins st (X.Alu (X.Sub, X.Q, X.Reg u, X.Reg p));
      ins st (X.Mov (s, X.Reg d, X.Reg u))
    end
  end

let sel st (i : instr) =
  let d = if i.dst >= 0 then r i.dst else -1 in
  let ty = i.ty in
  match i.op with
  | Nop -> ()
  | Mov o -> mov_to st ty d o
  | Bin (((FAdd | FSub | FMul | FDiv) as op), a, b) ->
      let a, b = (match op, a, b with (FAdd | FMul), F _, V _ -> (b, a) | _ -> (a, b)) in
      mov_to st ty d a;
      ins st (X.Fop ((match op with FAdd -> X.FAdd | FSub -> X.FSub | FMul -> X.FMul | _ -> X.FDiv), fsz ty, d, fopnd st ty b))
  | Bin ((Or | Xor | Add), V a, V b) when rotation st ty a b <> None ->
      (match rotation st ty a b with
       | Some (x, n) -> mov_to st ty d (V x); ins st (X.ShImm (X.Rol, sz ty, X.Reg d, n))
       | None -> ())
  | Bin (Add, a, b) -> (
      let a, b = (match a, b with (C _ | A _), V _ -> (b, a) | _ -> (a, b)) in
      match a, b with
      | (V _, C k) when ty = I64 && fits32 k && small_disp (Int64.to_int k) -> ins st (X.Lea (X.Q, d, amem st (V i.dst) 0))     (* with the additions it is made of *)
      | (V _, V _) when ty = I64 -> ins st (X.Lea (X.Q, d, amem st (V i.dst) 0))
      | V x, C k when fits32 k -> ins st (X.Lea (sz ty, d, { no_mem with base = r x; disp = Int64.to_int k }))
      | V x, V y -> ins st (X.Lea (sz ty, d, { no_mem with base = r x; index = r y }))
      | V x, A (s, o) -> ins st (X.Lea (X.Q, d, { no_mem with base = slot_base s; index = r x; disp = o }))
      | _ -> mov_to st ty d a; ins st (X.Alu (X.Add, sz ty, X.Reg d, iopnd st ty b)))
  | Bin (Sub, V x, C k) when fits32 (Int64.neg k) && k <> Int64.min_int -> ins st (X.Lea (sz ty, d, { no_mem with base = r x; disp = Int64.to_int (Int64.neg k) }))
  | Bin (Sub, a, b) ->
      let rb = iopnd st ty b in
      mov_to st ty d a;
      ins st (X.Alu (X.Sub, sz ty, X.Reg d, rb))
  | Bin (Mul, a, b) -> (
      let a, b = (match a, b with C _, _ -> (b, a) | _ -> (a, b)) in
      match b with
      | C k when fits32 k -> ins st (X.Imul3 (sz ty, d, X.Reg (ireg st ty a), Int64.to_int k))
      | _ ->
          let rb = ireg st ty b in
          mov_to st ty d a;
          ins st (X.Imul (sz ty, d, X.Reg rb)))
  | Bin (((And | Or | Xor) as op), a, b) ->
      let a, b = (match a, b with C _, V _ -> (b, a) | _ -> (a, b)) in
      let rb = iopnd st ty b in
      mov_to st ty d a;
      ins st (X.Alu ((match op with And -> X.And | Or -> X.Or | _ -> X.Xor), sz ty, X.Reg d, rb))
  | Bin (((Shl | LShr | AShr) as op), a, b) -> (
      let k = (match op with Shl -> X.Shl | LShr -> X.Shr | _ -> X.Sar) in
      match b with
      | C n ->
          mov_to st ty d a;
          ins st (X.ShImm (k, sz ty, X.Reg d, Int64.to_int n land (if ty = I64 then 63 else 31)))
      | _ ->
          let rb = ireg st ty b in
          mov_to st ty d a;
          ins st (X.Mov (X.L, X.Reg X.rcx, X.Reg rb));
          ins st (X.Sh (k, sz ty, X.Reg d)))
  | Bin (((SDiv | SRem) as op), V x, C k) when k <> 0L && k <> 1L && k <> -1L && k <> Int64.min_int && Fold.norm ty k <> Fold.norm ty (Int64.shift_left 1L (Fold.bits ty - 1)) ->
      div_const st ty (op = SRem) d (r x) k
  | Bin (((UDiv | URem) as op), V x, C k) when Fold.zext ty k <> 0L && Fold.zext ty k <> 1L && (ty = I32 || ty = I64) ->
      udiv_const st ty (op = URem) d (r x) (Fold.zext ty k)
  | Bin (((SDiv | SRem | UDiv | URem) as op), a, b) ->
      let rb = ireg st ty b in
      mov_to st ty X.rax a;
      if op = SDiv || op = SRem then begin ins st (X.Cwd (sz ty)); ins st (X.Idiv (sz ty, X.Reg rb)) end
      else begin ins st (X.Alu (X.Xor, X.L, X.Reg X.rdx, X.Reg X.rdx)); ins st (X.Div (sz ty, X.Reg rb)) end;
      ins st (X.Mov (sz ty, X.Reg d, X.Reg (if op = SDiv || op = UDiv then X.rax else X.rdx)))
  | Un (FNeg, a) ->
      mov_to st ty d a;
      let mask = if ty = F32 then 0x8000000080000000L else Int64.min_int in
      ins st (X.Fxor (fsz ty, d, X.Mem { no_mem with sym = Some (pool_sym st mask 16) }))
  | Un (FAbs, a) ->
      mov_to st ty d a;
      let mask = if ty = F32 then 0x7FFFFFFF7FFFFFFFL else Int64.max_int in
      ins st (X.Fand (fsz ty, d, X.Mem { no_mem with sym = Some (pool_sym st mask 16) }))
  | Un (FSqrt, a) -> ins st (X.Fop (X.FSqrt, fsz ty, d, fopnd st ty a))
  | Un (Clz, a) ->
      ins st (X.Bsr (X.Q, d, X.Reg (ireg st I64 a)));
      ins st (X.Alu (X.Xor, X.Q, X.Reg d, X.Imm 63L))
  | Un (Ctz, a) -> ins st (X.Bsf (X.L, d, X.Reg (ireg st I32 a)))
  | Un (VSplat8, a) -> (
      match a with
      | C k ->
          let bits = Int64.mul (Int64.logand k 0xFFL) 0x0101010101010101L in
          if bits = 0L then ins st (X.Fxor (X.FS, d, X.Reg d)) else ins st (X.Vmov (X.Reg d, X.Mem { no_mem with sym = Some (pool_sym st bits 16) }))
      | _ ->
          (* the byte into the low end, then doubled three times over *)
          ins st (X.MovXG (X.L, d, ireg st I32 a));
          ins st (X.Vop (X.PUnpcklBW, d, X.Reg d));
          ins st (X.Vop (X.PUnpcklWD, d, X.Reg d));
          ins st (X.Pshufd (d, X.Reg d, 0)))
  | Un (VMask, a) -> ins st (X.Pmovmskb (d, freg st V128 a))
  | Bin (((VCmpEq8 | VAnd) as op), a, b) ->
      let rb = freg st V128 b in
      mov_to st ty d a;
      ins st (X.Vop ((if op = VCmpEq8 then X.PCmpEqB else X.PAnd), d, X.Reg rb))
  | Cmp (c, t, a, b) ->
      if not (i.dst < Array.length st.deferred && st.deferred.(i.dst)) then begin
        match emit_cmp st c t a b with
        | CC cc -> ins st (X.Setcc (cc, X.Reg d)); ins st (X.Movzx (X.L, d, X.B, X.Reg d))
        | CFeq ->
            let t2 = tmp st I32 in
            ins st (X.Setcc (X.NP, X.Reg t2));
            ins st (X.Setcc (X.E, X.Reg d));
            ins st (X.Alu (X.And, X.L, X.Reg d, X.Reg t2));
            ins st (X.Movzx (X.L, d, X.B, X.Reg d))
        | CFne ->
            let t2 = tmp st I32 in
            ins st (X.Setcc (X.P, X.Reg t2));
            ins st (X.Setcc (X.NE, X.Reg d));
            ins st (X.Alu (X.Or, X.L, X.Reg d, X.Reg t2));
            ins st (X.Movzx (X.L, d, X.B, X.Reg d))
      end
  | Conv (c, from, a) -> (
      match c with
      | Zext ->
          if from = I32 then ins_keep st (X.Mov (X.L, X.Reg d, X.Reg (ireg st I32 a)))
          else if (match a with V x -> (match def_of st x with Some { op = Load _ } -> true | _ -> false) | _ -> false)
          then ins st (X.Mov (X.L, X.Reg d, X.Reg (ireg st I32 a)))     (* a narrow load is already zero-extended *)
          else ins st (X.Movzx (X.L, d, msz from, X.Reg (ireg st I32 a)))
      | Sext -> ins st (X.Movsx (sz ty, d, msz from, X.Reg (ireg st from a)))
      | Trunc -> ins st (X.Mov (X.L, X.Reg d, X.Reg (ireg st from a)))
      | SiToF ->
          (* the conversion keeps the upper part of its destination: cleared first, it does not
             wait for whatever last wrote that register *)
          let ra = ireg st from a in
          ins st (X.Fxor (X.FS, d, X.Reg d));
          ins st (X.Cvtsi2f (fsz ty, sz from, d, X.Reg ra))
      | UiToF ->
          if from <> I64 then begin
            let t = tmp st I64 in
            ins_keep st (X.Mov (X.L, X.Reg t, X.Reg (ireg st I32 a)));
            ins st (X.Fxor (X.FS, d, X.Reg d));
            ins st (X.Cvtsi2f (fsz ty, X.Q, d, X.Reg t))
          end else begin
            (* a value with its top bit set is halved, keeping the bit that rounding needs, and doubled after *)
            let ra = ireg st I64 a in
            let slow = new_label st and done_ = new_label st in
            let t = tmp st I64 and t2 = tmp st I64 in
            ins st (X.Test (X.Q, X.Reg ra, X.Reg ra));
            ins st (X.Jcc (X.S, slow));
            ins st (X.Cvtsi2f (fsz ty, X.Q, d, X.Reg ra));
            ins st (X.Jmp done_);
            ins st (X.Label slow);
            ins st (X.Mov (X.Q, X.Reg t, X.Reg ra));
            ins st (X.ShImm (X.Shr, X.Q, X.Reg t, 1));
            ins st (X.Mov (X.Q, X.Reg t2, X.Reg ra));
            ins st (X.Alu (X.And, X.Q, X.Reg t2, X.Imm 1L));
            ins st (X.Alu (X.Or, X.Q, X.Reg t, X.Reg t2));
            ins st (X.Cvtsi2f (fsz ty, X.Q, d, X.Reg t));
            ins st (X.Fop (X.FAdd, fsz ty, d, X.Reg d));
            ins st (X.Label done_)
          end
      | FToSi -> ins st (X.Cvttf2si (fsz from, sz ty, d, fopnd st from a))
      | FToUi ->
          let ra = freg st from a in
          let lim = fmem st from 9223372036854775808.0 in
          let big = new_label st and done_ = new_label st in
          let t = tmp st from and t2 = tmp st I64 in
          ins st (X.Fcmp (fsz from, ra, X.Mem lim));
          ins st (X.Jcc (X.AE, big));
          ins st (X.Cvttf2si (fsz from, X.Q, d, X.Reg ra));
          ins st (X.Jmp done_);
          ins st (X.Label big);
          ins st (X.Fmov (fsz from, X.Reg t, X.Reg ra));
          ins st (X.Fop (X.FSub, fsz from, t, X.Mem lim));
          ins st (X.Cvttf2si (fsz from, X.Q, d, X.Reg t));
          ins st (X.Mov (X.Q, X.Reg t2, X.Imm Int64.min_int));
          ins st (X.Alu (X.Xor, X.Q, X.Reg d, X.Reg t2));
          ins st (X.Label done_)
      | FExt -> ins st (X.Cvtf2f (X.FS, d, fopnd st F32 a))
      | FTrunc -> ins st (X.Cvtf2f (X.FD, d, fopnd st F64 a))
      | Bits ->
          if is_float ty then ins st (X.MovXG ((if ty = F64 then X.Q else X.L), d, ireg st from a))
          else ins st (X.MovGX ((if ty = I64 then X.Q else X.L), d, freg st from a)))
  | Select (c, a, b) ->
      if is_float ty then begin
        let skip = new_label st in
        let ra = freg st ty a in
        mov_to st ty d b;
        (match cond_of st c with
         | CC cc -> ins st (X.Jcc (negate cc, skip))
         | CFeq -> ins st (X.Jcc (X.P, skip)); ins st (X.Jcc (X.NE, skip))
         | CFne ->
             let take = new_label st in
             ins st (X.Jcc (X.P, take)); ins st (X.Jcc (X.E, skip)); ins st (X.Label take));
        ins st (X.Fmov (fsz ty, X.Reg d, X.Reg ra));
        ins st (X.Label skip)
      end else begin
        let ra = ireg st ty a in
        mov_to st ty d b;
        match cond_of st c with
        | CC cc -> ins st (X.Cmov (cc, sz ty, d, X.Reg ra))
        | CFeq ->
            (* true only when equal and ordered: start from b, take a when equal, put b back when unordered *)
            let rb = ireg st ty b in
            ins st (X.Cmov (X.E, sz ty, d, X.Reg ra));
            ins st (X.Cmov (X.P, sz ty, d, X.Reg rb))
        | CFne ->
            ins st (X.Cmov (X.NE, sz ty, d, X.Reg ra));
            ins st (X.Cmov (X.P, sz ty, d, X.Reg ra))
      end
  | Load (a, off) -> (
      let m = amem st a off in
      match ty with
      | I64 -> ins st (X.Mov (X.Q, X.Reg d, X.Mem m))
      | I32 -> ins st (X.Mov (X.L, X.Reg d, X.Mem m))
      | I16 -> ins st (X.Movzx (X.L, d, X.W, X.Mem m))
      | I8 -> ins st (X.Movzx (X.L, d, X.B, X.Mem m))
      | F32 | F64 -> ins st (X.Fmov (fsz ty, X.Reg d, X.Mem m))
      | V128 -> ins st (X.Vmov (X.Reg d, X.Mem m)))
  | Store (t, a, off, v) ->
      let m = amem st a off in
      store_val st t m v
  | Memcpy (dst, src, n) -> copy_big st dst src n
  | Ovf (k, signed, a, b) ->
      (match k with
       | OAdd | OSub ->
           let rb = iopnd st ty b in
           mov_to st ty d a;
           ins_keep st (X.Alu ((if k = OAdd then X.Add else X.Sub), sz ty, X.Reg d, rb))
       | OMul when signed ->
           let rb = ireg st ty b in
           mov_to st ty d a;
           ins_keep st (X.Imul (sz ty, d, X.Reg rb))
       | OMul ->
           let rb = ireg st ty b in
           mov_to st ty X.rax a;
           ins st (X.Mul1 (sz ty, X.Reg rb));
           ins st (X.Mov (sz ty, X.Reg d, X.Reg X.rax)));
      if i.dst2 >= 0 && not st.fused.(i.dst2) && uses_of st i.dst2 > 0 then begin
        let d2 = r i.dst2 in
        ins st (X.Setcc ((if signed then X.O else X.B_), X.Reg d2));
        ins st (X.Movzx (X.L, d2, X.B, X.Reg d2))
      end
  | AtomicAdd (a, delta) ->
      let m = amem st a 0 in
      mov_to st I32 d delta;
      ins st (X.LockXadd (X.L, m, d))
  | Call c -> sel_call st i c

(* a jump on a condition to t, otherwise to f; next is the block that follows in the layout *)
let jump_on st (c : cond) t f next =
  match c with
  | CC cc ->
      if t = next then ins st (X.Jcc (negate cc, f))
      else begin
        ins st (X.Jcc (cc, t));
        if f <> next then ins st (X.Jmp f)
      end
  | CFeq ->
      ins st (X.Jcc (X.P, f));
      ins st (X.Jcc (X.NE, f));
      if t <> next then ins st (X.Jmp t)
  | CFne ->
      ins st (X.Jcc (X.P, t));
      ins st (X.Jcc (X.NE, t));
      if f <> next then ins st (X.Jmp f)

let sel_term st (t : term) next =
  match t with
  | Jmp b -> if b <> next then ins st (X.Jmp b)
  | Br (c, a, b, _) -> jump_on st (cond_of st c) a b next
  | Switch (c, cases, d) ->
      let ty = (match c with V n -> get st.f.vty n | _ -> I64) in
      let x = ireg st ty c in
      let cases = Array.of_list (List.sort_uniq (fun (a, _) (b, _) -> compare a b) cases) in
      (* a few compares in a row, or a search when there are many *)
      let rec go lo hi =
        if hi - lo <= 4 then begin
          for k = lo to hi - 1 do
            let v, b = cases.(k) in
            ins st (X.Alu (X.Cmp, sz ty, X.Reg x, iopnd st ty (C v)));
            ins st (X.Jcc (X.E, b))
          done;
          ins st (X.Jmp d)
        end else begin
          let mid = (lo + hi) / 2 in
          let right = new_label st in
          ins st (X.Alu (X.Cmp, sz ty, X.Reg x, iopnd st ty (C (fst cases.(mid)))));
          ins st (X.Jcc (X.GE, right));
          go lo mid;
          ins st (X.Label right);
          go mid hi
        end in
      go 0 (Array.length cases)
  | Ret l ->
      let ints = ref [ X.rax; X.rdx ] and floats = ref [ X.xmm 0; X.xmm 1 ] in
      let used = ref [] in
      List.iter (fun (ty, o) ->
          let p = if is_float ty then (let p = List.hd !floats in floats := List.tl !floats; p) else (let p = List.hd !ints in ints := List.tl !ints; p) in
          mov_to st ty p o;
          used := p :: !used) l;
      insx st X.Ret !used []
  | Unreachable -> ins st X.Ud2

(* ---- out of SSA ---- *)

(* Splits each edge that leaves a block with several ways out and enters a block with phis, and
   gives for every block the moves its phis ask of it, to be made together at its end. *)
let edge_moves (f : func) : (int, (int * ty * operand) list) Hashtbl.t =
  compute_preds f;
  let work = ref [] in
  iter_blocks f (fun b -> if b.phis <> [] then List.iter (fun p -> work := (p, b.bid) :: !work) b.preds);
  let moves = Hashtbl.create 16 in
  List.iter (fun (p, b) ->
      let pb = f.blocks.(p) and bb = f.blocks.(b) in
      let from =
        if List.length (succs pb.term) > 1 then begin
          let e = new_block f in
          e.term <- Jmp b;
          let re x = if x = b then e.bid else x in
          pb.term <- (match pb.term with
              | Br (c, x, y, h) -> Br (c, re x, re y, h)
              | Switch (c, cases, d) -> Switch (c, List.map (fun (k, x) -> (k, re x)) cases, re d)
              | t -> t);
          e.bid
        end else p in
      Hashtbl.replace moves from (List.map (fun ph -> (ph.pdst, ph.pty, (try List.assoc p ph.pargs with Not_found -> if is_float ph.pty then F 0.0 else C 0L))) bb.phis)) !work;
  moves

(* moves that happen together, in an order that gives the same result *)
let sequentialize (f : func) (moves : (int * ty * operand) list) : (int * ty * operand) list =
  let pending = ref (List.filter (fun (d, _, s) -> s <> V d) moves) in
  let out = ref [] in
  while !pending <> [] do
    let is_src d = List.exists (fun (_, _, s) -> s = V d) !pending in
    match List.partition (fun (d, _, _) -> not (is_src d)) !pending with
    | (_ :: _ as ready), rest -> out := List.rev_append ready !out; pending := rest
    | [], (d, t, s) :: rest ->
        let tv = fresh f t in
        out := (tv, t, V d) :: !out;
        pending := (d, t, s) :: List.map (fun (d', t', s') -> if s' = V d then (d', t', V tv) else (d', t', s')) rest
    | [], [] -> ()
  done;
  List.rev !out

type mfunc = {
  mname : string;
  mf : func;
  code : mi array;
  out_size : int;          (* bytes of outgoing arguments *)
  mglobal : bool;
}

let select (pool : pool) (local : string -> bool) (f : func) : mfunc =
  let moves = edge_moves f in
  compute_preds f;
  let cfg = Cfg.compute f in
  let n = f.vty.len in
  let def = Array.make n None and nuses = Array.make n 0 in
  let use = function V x when x < n -> nuses.(x) <- nuses.(x) + 1 | _ -> () in
  iter_blocks f (fun b ->
      List.iter (fun p -> List.iter (fun (_, o) -> use o) p.pargs) b.phis;
      List.iter (fun i ->
          if i.dst >= 0 then def.(i.dst) <- Some i;
          if i.dst2 >= 0 then def.(i.dst2) <- Some i;
          List.iter use (op_operands i.op)) b.body;
      List.iter use (term_operands b.term));
  let deferred = Array.make n false and fused = Array.make n false in
  let is_cmp x = (match def.(x) with Some { op = Cmp _ } -> nuses.(x) = 1 | _ -> false) in
  iter_blocks f (fun b ->
      List.iter (fun i -> match i.op with Select (V c, _, _) when is_cmp c -> deferred.(c) <- true | _ -> ()) b.body;
      (match b.term with
       | Br (V c, _, _, _) when is_cmp c -> deferred.(c) <- true
       | Br (V c, _, _, _) when nuses.(c) = 1 -> (
           (* the check is the last thing the block does, but for stores, which leave the flags alone *)
           let rec last = function
             | { op = Store _ } :: rest -> last rest
             | { op = Ovf _; dst2 } :: _ when dst2 = c -> fused.(c) <- true
             | _ -> () in
           last (List.rev (List.filter (fun i -> i.op <> Nop) b.body)))
       | _ -> ()));
  let st = { f; pool; local; def; nuses; deferred; fused; out = []; freq = 1.0; nlabel = f.nblocks; out_size = 0; hoisted = [] } in
  (* Cold blocks: those that end in a trap, those a branch marked unlikely leads to, and those
     reached only from cold blocks. The layout is reverse postorder with the cold blocks after
     all the others, so the likely path runs straight. *)
  let is_cold = Array.make f.nblocks false in
  iter_blocks f (fun b ->
      (match b.term with Unreachable when b.bid <> 0 -> is_cold.(b.bid) <- true | _ -> ());
      match b.term with
      | Br (_, t, e, h) when h <> 0 && t <> e ->
          let u = if h > 0 then e else t in
          if (match f.blocks.(u).preds with [ _ ] -> true | _ -> false) then is_cold.(u) <- true
      | _ -> ());
  Array.iter (fun b ->
      let preds = f.blocks.(b).preds in
      if b <> 0 && preds <> [] && List.for_all (fun p -> is_cold.(p)) preds then is_cold.(b) <- true) cfg.Cfg.rpo;
  let cold b = is_cold.(b) in
  let order = Array.to_list cfg.Cfg.rpo in
  (* A loop whose header decides whether to go round again has the header laid out after its
     body: going round is then one jump taken at the bottom, where a header on top costs a jump
     not taken there and a jump back as well. Entering the loop jumps down to the header once. *)
  let warm = ref (List.filter (fun b -> not (cold b)) order) in
  List.iter (fun (h, body) ->
      let inl b = Hashtbl.mem body b && not (cold b) in
      match f.blocks.(h).term with
      | Br (_, x, y, _) when h <> 0 && x <> y && (inl x <> inl y) ->
          let rec split before = function
            | b :: rest when b = h ->
                let rec take acc = function b :: rest when inl b -> take (b :: acc) rest | rest -> (List.rev acc, rest) in
                let inside, after = take [] rest in
                (* only when the loop is one run of blocks that starts at its header *)
                if inside <> [] && not (List.exists inl after) && not (List.exists inl before) then Some (List.rev_append before (inside @ (h :: after))) else None
            | b :: rest -> split (b :: before) rest
            | [] -> None in
          (match split [] !warm with Some o -> warm := o | None -> ())
      | _ -> ()) cfg.Cfg.loops;
  let order = Array.of_list (!warm @ List.filter cold order) in
  (* the parameters, from where the caller put them *)
  let shapes = List.map (function
      | PVal (t, _) -> SVal (is_float t)
      | PGroup l -> SGroup (List.map (fun (t, _) -> is_float t) l)
      | PByval (_, s, a) -> SByval (s, a)) f.params in
  let locs, _, _ = assign shapes in
  let regs = List.concat_map (List.filter_map (function LReg p -> Some p | LStack _ -> None)) locs in
  insx st (X.Align 1) [] regs;
  let incoming off = { no_mem with base = incoming_base; disp = off } in
  let take t v loc =
    match loc with
    | LReg p -> if is_float t then ins st (X.Fmov (fsz t, X.Reg (r v), X.Reg p)) else ins st (X.Mov (sz t, X.Reg (r v), X.Reg p))
    | LStack off -> if is_float t then ins st (X.Fmov (fsz t, X.Reg (r v), X.Mem (incoming off))) else ins st (X.Mov (sz t, X.Reg (r v), X.Mem (incoming off))) in
  List.iter2 (fun p l ->
      match p, l with
      | PVal (t, v), [ loc ] -> take t v loc
      | PGroup ps, ls -> List.iter2 (fun (t, v) loc -> take t v loc) ps ls
      | PByval (v, _, _), [ LStack off ] -> ins st (X.Lea (X.Q, r v, incoming off))
      | _ -> failwith "isel: a parameter without a place") f.params locs;
  let entry_len = List.length st.out in
  Array.iteri (fun idx b ->
      let blk = f.blocks.(b) in
      st.freq <- (match cfg.Cfg.depth.(b) with 0 -> 1.0 | 1 -> 10.0 | 2 -> 100.0 | 3 -> 1000.0 | _ -> 10000.0) *. (if cold b then 0.01 else 1.0);
      ins st (X.Label b);
      List.iter (sel st) blk.body;
      (match Hashtbl.find_opt moves b with
       | Some ms -> List.iter (fun (d, t, s) -> mov_to st t (r d) s) (sequentialize f ms)
       | None -> ());
      let next = if idx + 1 < Array.length order then order.(idx + 1) else -1 in
      sel_term st blk.term next) order;
  let code = List.rev st.out in
  let code =
    if st.hoisted = [] then code
    else begin
      let consts = List.rev_map (fun (k, t) -> { ins = X.Mov (X.Q, X.Reg t, X.Imm k); xuse = []; xdef = []; freq = 1.0; keep = false }) st.hoisted in
      List.filteri (fun i _ -> i < entry_len) code @ consts @ List.filteri (fun i _ -> i >= entry_len) code
    end in
  { mname = f.name; mf = f; code = Array.of_list code; out_size = st.out_size; mglobal = not f.static }
