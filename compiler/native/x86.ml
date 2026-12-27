(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* x86-64 instructions and their encoding (section 11.7, step 1).

   A register is a number: 0 to 15 are the general registers in their encoding order (rax, rcx,
   rdx, rbx, rsp, rbp, rsi, rdi, r8 to r15), 16 to 31 are xmm0 to xmm15, and anything from 32 up
   is a virtual register that only exists before register allocation. The encoder takes
   physical registers only. *)

let rax = 0 let rcx = 1 let rdx = 2 let rbx = 3 let rsp = 4 let rbp = 5 let rsi = 6 let rdi = 7
let r8 = 8 let r9 = 9 let r10 = 10 let r11 = 11 let r12 = 12 let r13 = 13 let r14 = 14 let r15 = 15
let xmm n = 16 + n
let first_virtual = 32

type size = B | W | L | Q                 (* 8, 16, 32, 64 bits *)

type cc = O | NO | B_ | AE | E | NE | BE | A | S | NS | P | NP | LT | GE | LE | G

(* [base + index * scale + disp], or [rip + sym + disp] when sym is given (base and index are
   then -1). -1 stands for no base or no index. *)
type mem = { base : int; index : int; scale : int; disp : int; sym : string option }

type opnd = Reg of int | Mem of mem | Imm of int64

type alu = Add | Or | Adc | Sbb | And | Sub | Xor | Cmp
type sh = Shl | Shr | Sar | Rol | Ror
type fsz = FS | FD                         (* single, double *)
type fop = FAdd | FSub | FMul | FDiv | FSqrt | FMin | FMax
type vop = PCmpEqB | PAnd | PUnpcklBW | PUnpcklWD

type insn =
  | Mov of size * opnd * opnd              (* dst, src. src may be Imm: for Q into a register any 64-bit value (the shortest encoding is chosen), into memory a sign-extended 32-bit one *)
  | Movzx of size * int * size * opnd      (* dst size, dst reg, src size, src reg or mem; src B or W (L to Q is a Mov L) *)
  | Movsx of size * int * size * opnd      (* the same, sign-extending; src L with dst Q is movsxd *)
  | Lea of size * int * mem
  | Alu of alu * size * opnd * opnd        (* dst, src: reg/reg, reg/mem, mem/reg, reg/imm32, mem/imm32 *)
  | Test of size * opnd * opnd             (* reg or mem, reg or imm32 *)
  | Imul of size * int * opnd              (* reg *= reg or mem; W, L, Q *)
  | Imul3 of size * int * opnd * int       (* reg = (reg or mem) * imm32 *)
  | Mul1 of size * opnd                    (* rdx:rax = rax * operand, unsigned *)
  | Imul1 of size * opnd
  | Div of size * opnd                     (* unsigned: rax = rdx:rax / operand, rdx = remainder (B: ax, ah) *)
  | Idiv of size * opnd
  | Cwd of size                            (* W: cwd, L: cdq, Q: cqo *)
  | Neg of size * opnd
  | Not of size * opnd
  | Sh of sh * size * opnd                 (* by cl *)
  | ShImm of sh * size * opnd * int
  | Setcc of cc * opnd                     (* an 8-bit register or memory *)
  | Cmov of cc * size * int * opnd         (* W, L, Q *)
  | Bsr of size * int * opnd
  | Bsf of size * int * opnd
  | Popcnt of size * int * opnd
  | LockXadd of size * mem * int           (* lock xadd [mem], reg *)
  | Jmp of int                             (* a label of this function *)
  | Jcc of cc * int
  | JmpInd of opnd
  | Call of string                         (* a symbol, through the PLT *)
  | CallInd of opnd
  | Ret
  | Push of int
  | Pop of int
  | Ud2
  | Label of int
  | Align of int                           (* pad with nops to a multiple of this many bytes *)
  | MovGot of int * string                 (* mov reg, [rip + sym@GOTPCREL]: the address of a symbol that may live elsewhere *)
  (* SSE2 scalar *)
  | Fmov of fsz * opnd * opnd              (* dst, src: xmm/xmm (movaps), xmm/mem, mem/xmm (movss, movsd) *)
  | Fop of fop * fsz * int * opnd          (* xmm op= xmm or mem (sqrt: xmm = sqrt(operand)) *)
  | Fcmp of fsz * int * opnd               (* ucomiss, ucomisd *)
  | Cvtsi2f of fsz * size * int * opnd     (* xmm = (float) reg or mem, of size L or Q *)
  | Cvttf2si of fsz * size * int * opnd    (* reg (L or Q) = (int) xmm or mem, truncating *)
  | Cvtf2f of fsz * int * opnd             (* from the given size to the other: cvtss2sd, cvtsd2ss *)
  | MovXG of size * int * int              (* movd (L) or movq (Q) xmm, general register *)
  | MovGX of size * int * int              (* general register, xmm *)
  | Fxor of fsz * int * opnd               (* xorps, xorpd *)
  | Fand of fsz * int * opnd               (* andps, andpd *)
  (* SSE2 on whole registers *)
  | Vmov of opnd * opnd                    (* dst, src: xmm/xmm (movdqa), xmm/mem, mem/xmm (movdqu) *)
  | Vop of vop * int * opnd                (* xmm op= xmm or aligned mem *)
  | Pshufd of int * opnd * int             (* xmm = the doublewords of xmm or mem picked by the immediate *)
  | Pmovmskb of int * int                  (* general register = the top bit of each byte of xmm *)
  (* string moves, for copies whose size is known only when they run or is large *)
  | RepMovsb
  | RepStosb

type reloc_kind =
  | R_PC32          (* S + A - P: a 32-bit place relative to the next instruction *)
  | R_PLT32         (* the same for a call *)
  | R_GOTPCRELX     (* R_X86_64_REX_GOTPCRELX, for MovGot *)
  | R_ABS64         (* S + A, in data *)

type reloc = { r_offset : int; r_kind : reloc_kind; r_sym : string; r_addend : int }

(* ---- the encoder ---- *)

(* its parts are kept in a module of their own, out of the way of whoever opens this one *)
module Enc = struct
  type st = { b : Buffer.t; mutable rl : reloc list (* newest first *) }

  let fail fmt = Printf.ksprintf failwith ("x86: " ^^ fmt)

  let gpr r =
    if r >= 0 && r < 16 then r
    else if r >= first_virtual then fail "virtual register %d" r
    else if r >= 16 then fail "xmm%d where a general register is needed" (r - 16)
    else fail "no register (%d)" r

  let xr r =
    if r >= 16 && r < first_virtual then r - 16
    else if r >= first_virtual then fail "virtual register %d" r
    else fail "general register %d where an xmm register is needed" r

  let byte b v = Buffer.add_char b (Char.unsafe_chr (v land 0xFF))
  let le16 b v = Buffer.add_uint16_le b (v land 0xFFFF)
  let le32 b v = le16 b v; le16 b (v asr 16)

  (* one or two bytes packed in an int, the first byte in the high half: opcodes (0x0FAF) and
     legacy prefixes (0x66F3) *)
  let packed b v = if v > 0xFF then byte b (v lsr 8); byte b v
  let prefix b p = if p <> 0 then packed b p

  (* r, x, bs: the registers (0 to 15) in the reg field, the index and the base or r/m; [force]
     emits a REX byte even when it carries no bit (spl, bpl, sil, dil) *)
  let rex b w r x bs force =
    let v = (if w then 8 else 0) lor ((r lsr 1) land 4) lor ((x lsr 2) land 2) lor ((bs lsr 3) land 1) in
    if v <> 0 || force then byte b (0x40 lor v)

  let fits8 d = d >= -128 && d <= 127
  let fits32 d = d >= -0x80000000 && d <= 0x7FFFFFFF

  (* [pfx] [rex] opc modrm, both operands registers *)
  let rr st pfx w force opc reg rm =
    let b = st.b in
    prefix b pfx; rex b w reg 0 rm force; packed b opc;
    byte b (0xC0 lor ((reg land 7) lsl 3) lor (rm land 7))

  (* [pfx] [rex] opc modrm [sib] [disp] with a memory operand. [immlen] is the number of
     immediate bytes the caller writes after this: a rip-relative displacement counts from the
     end of the instruction, so they go into the addend. *)
  let rm_mem st pfx w force opc reg (m : mem) immlen =
    let b = st.b in
    let r3 = (reg land 7) lsl 3 in
    if not (fits32 m.disp) then fail "displacement %d does not fit in 32 bits" m.disp;
    prefix b pfx;
    match m.sym with
    | Some s ->
      if m.base >= 0 || m.index >= 0 then fail "[rip + %s] with a base or an index" s;
      rex b w reg 0 0 force; packed b opc; byte b (r3 lor 5);
      st.rl <- { r_offset = Buffer.length b; r_kind = R_PC32; r_sym = s; r_addend = m.disp - 4 - immlen } :: st.rl;
      le32 b 0
    | None ->
      let base = if m.base < 0 then -1 else gpr m.base and index = if m.index < 0 then -1 else gpr m.index in
      let disp = m.disp in
      rex b w reg (if index < 0 then 0 else index) (if base < 0 then 0 else base) force;
      packed b opc;
      if index < 0 && base >= 0 && base land 7 <> 4 then begin
        (* no SIB; rbp and r13 cannot have mod 00 (that is rip-relative) *)
        if disp = 0 && base land 7 <> 5 then byte b (r3 lor (base land 7))
        else if fits8 disp then (byte b (0x40 lor r3 lor (base land 7)); byte b disp)
        else (byte b (0x80 lor r3 lor (base land 7)); le32 b disp)
      end else begin
        let si =
          if index < 0 then 0x20                                  (* index 100: none *)
          else if index = 4 then fail "rsp as an index"
          else
            (match m.scale with 1 -> 0 | 2 -> 0x40 | 4 -> 0x80 | 8 -> 0xC0 | s -> fail "scale %d" s)
            lor ((index land 7) lsl 3) in
        if base < 0 then (byte b (r3 lor 4); byte b (si lor 5); le32 b disp)   (* mod 00, base 101: disp32 only *)
        else if disp = 0 && base land 7 <> 5 then (byte b (r3 lor 4); byte b (si lor (base land 7)))
        else if fits8 disp then (byte b (0x44 lor r3); byte b (si lor (base land 7)); byte b disp)
        else (byte b (0x84 lor r3); byte b (si lor (base land 7)); le32 b disp)
      end

  let lo8 sz r = sz = B && r >= 4 && r <= 7       (* spl, bpl, sil, dil: without REX these are ah to bh *)
  let wb = function B -> 0 | W | L | Q -> 1       (* the low bit of most opcodes: byte or full size *)
  let ilen = function B -> 1 | W -> 2 | L | Q -> 4
  let imm b sz v = match sz with B -> byte b v | W -> le16 b v | L | Q -> le32 b v

  (* An instruction of operand size [sz] with a general register or memory in r/m: 0x66 for W
     (before any other prefix, as gas has it), REX.W for Q. [regb] says the reg field is a
     register of that size too, not an opcode extension. *)
  let ins st sz pfx opc regb reg (o : opnd) immlen =
    let pfx = if sz = W then (if pfx = 0 then 0x66 else 0x6600 lor pfx) else pfx in
    match o with
    | Reg r -> let r = gpr r in rr st pfx (sz = Q) ((regb && lo8 sz reg) || lo8 sz r) opc reg r
    | Mem m -> rm_mem st pfx (sz = Q) (regb && lo8 sz reg) opc reg m immlen
    | Imm _ -> fail "an immediate where a register or memory is needed"

  (* an xmm register or memory in r/m *)
  let sse st pfx w opc reg (o : opnd) =
    match o with
    | Reg r -> rr st pfx w false opc reg (xr r)
    | Mem m -> rm_mem st pfx w false opc reg m 0
    | Imm _ -> fail "an immediate where an xmm register or memory is needed"

  (* The immediate of an instruction of size [sz], as the signed value of its low bits (so that
     0xFFFFFFF0 for L is -16 and takes the one-byte form). B, W and L take any value that fits
     signed or unsigned; Q takes a signed 32-bit one, which the processor sign-extends. *)
  let simm sz (v : int64) =
    if Int64.compare v (-0x80000000L) < 0 || Int64.compare v 0xFFFFFFFFL > 0 then
      fail "immediate %Ld does not fit in 32 bits" v;
    let v = Int64.to_int v in
    let bits, ok =
      match sz with
      | B -> 8, v >= -128 && v <= 255
      | W -> 16, v >= -32768 && v <= 65535
      | L -> 32, true
      | Q -> 32, v <= 0x7FFFFFFF in
    if not ok then fail "immediate %d does not fit" v;
    let s = Sys.int_size - bits in
    (v lsl s) asr s

  let alu_n = function Add -> 0 | Or -> 1 | Adc -> 2 | Sbb -> 3 | And -> 4 | Sub -> 5 | Xor -> 6 | Cmp -> 7
  let sh_n = function Rol -> 0 | Ror -> 1 | Shl -> 4 | Shr -> 5 | Sar -> 7
  let cc_n = function
    | O -> 0 | NO -> 1 | B_ -> 2 | AE -> 3 | E -> 4 | NE -> 5 | BE -> 6 | A -> 7
    | S -> 8 | NS -> 9 | P -> 10 | NP -> 11 | LT -> 12 | GE -> 13 | LE -> 14 | G -> 15
  let fop_n = function
    | FAdd -> 0x0F58 | FMul -> 0x0F59 | FSub -> 0x0F5C | FMin -> 0x0F5D | FDiv -> 0x0F5E
    | FMax -> 0x0F5F | FSqrt -> 0x0F51
  let fp = function FS -> 0xF3 | FD -> 0xF2              (* scalar single, scalar double *)
  let pd = function FS -> 0 | FD -> 0x66                 (* packed single, packed double *)
  let not_b what sz = if sz = B then fail "%s has no 8-bit form" what
  let l_or_q what sz = match sz with L | Q -> () | B | W -> fail "%s takes a 32-bit or 64-bit size" what

  let mov_ri st sz d (v : int64) =
    let b = st.b in
    let short () = rex b false 0 0 d false; byte b (0xB8 lor (d land 7)); le32 b (Int64.to_int v) in
    match sz with
    | B -> rex b false 0 0 d (lo8 B d); byte b (0xB0 lor (d land 7)); byte b (Int64.to_int v)
    | W -> byte b 0x66; rex b false 0 0 d false; byte b (0xB8 lor (d land 7)); le16 b (Int64.to_int v)
    | L -> short ()
    | Q ->
      if Int64.compare v 0L >= 0 && Int64.compare v 0xFFFFFFFFL <= 0 then short ()   (* mov r32 clears the upper half *)
      else if Int64.compare v 0L < 0 && Int64.compare v (-0x80000000L) >= 0 then begin
        rex b true 0 0 d false; byte b 0xC7; byte b (0xC0 lor (d land 7)); le32 b (Int64.to_int v)
      end else (rex b true 0 0 d false; byte b (0xB8 lor (d land 7)); Buffer.add_int64_le b v)

  (* every instruction but jumps, labels and alignment, which [assemble] lays out afterwards *)
  let encode st (i : insn) =
    let b = st.b in
    match i with
    | Mov (sz, ((Reg _ | Mem _) as dst), Reg s) -> ins st sz 0 (0x88 lor wb sz) true (gpr s) dst 0
    | Mov (sz, Reg d, (Mem _ as src)) -> ins st sz 0 (0x8A lor wb sz) true (gpr d) src 0
    | Mov (sz, Reg d, Imm v) -> mov_ri st sz (gpr d) v
    | Mov (sz, (Mem _ as dst), Imm v) ->
      let v = if sz = Q then simm Q v else Int64.to_int v in
      ins st sz 0 (0xC6 lor wb sz) false 0 dst (ilen sz); imm b sz v
    | Mov (_, Mem _, Mem _) -> fail "two memory operands"
    | Mov (_, Imm _, _) -> fail "an immediate as the destination"
    | Movzx (dsz, d, ssz, src) ->
      (* into a 64-bit register this is the 32-bit form, which clears the upper half *)
      let opc = match dsz, ssz with
        | (W | L | Q), B -> 0x0FB6 | (L | Q), W -> 0x0FB7
        | _ -> fail "movzx: these sizes" in
      let d = gpr d and pfx = if dsz = W then 0x66 else 0 in
      (match src with
       | Reg r -> let r = gpr r in rr st pfx false (lo8 ssz r) opc d r
       | Mem m -> rm_mem st pfx false false opc d m 0
       | Imm _ -> fail "movzx from an immediate")
    | Movsx (dsz, d, ssz, src) ->
      let opc = match dsz, ssz with
        | (W | L | Q), B -> 0x0FBE | (L | Q), W -> 0x0FBF | Q, L -> 0x63
        | _ -> fail "movsx: these sizes" in
      let d = gpr d and pfx = if dsz = W then 0x66 else 0 in
      (match src with
       | Reg r -> let r = gpr r in rr st pfx (dsz = Q) (lo8 ssz r) opc d r
       | Mem m -> rm_mem st pfx (dsz = Q) false opc d m 0
       | Imm _ -> fail "movsx from an immediate")
    | Lea (sz, d, m) -> l_or_q "lea" sz; rm_mem st 0 (sz = Q) false 0x8D (gpr d) m 0
    | Alu (op, sz, ((Reg _ | Mem _) as dst), Reg s) -> ins st sz 0 ((alu_n op lsl 3) lor wb sz) true (gpr s) dst 0
    | Alu (op, sz, Reg d, (Mem _ as src)) -> ins st sz 0 ((alu_n op lsl 3) lor 2 lor wb sz) true (gpr d) src 0
    | Alu (op, sz, dst, Imm v) ->
      let v = simm sz v and n = alu_n op in
      if sz = B then begin
        (match dst with Reg 0 -> byte b ((n lsl 3) lor 4) | _ -> ins st B 0 0x80 false n dst 1);
        byte b v
      end else if fits8 v then (ins st sz 0 0x83 false n dst 1; byte b v)
      else begin
        (match dst with
         | Reg 0 -> if sz = W then byte b 0x66; rex b (sz = Q) 0 0 0 false; byte b ((n lsl 3) lor 5)   (* op rax, imm *)
         | _ -> ins st sz 0 0x81 false n dst (ilen sz));
        imm b sz v
      end
    | Alu (_, _, Mem _, Mem _) -> fail "two memory operands"
    | Alu (_, _, Imm _, _) -> fail "an immediate as the destination"
    | Test (sz, ((Reg _ | Mem _) as x), Reg r) | Test (sz, Reg r, (Mem _ as x)) -> ins st sz 0 (0x84 lor wb sz) true (gpr r) x 0
    | Test (sz, x, Imm v) ->
      let v = simm sz v in
      (match x with
       | Reg 0 -> if sz = W then byte b 0x66; rex b (sz = Q) 0 0 0 false; byte b (0xA8 lor wb sz)
       | _ -> ins st sz 0 (0xF6 lor wb sz) false 0 x (ilen sz));
      imm b sz v
    | Test (_, Mem _, Mem _) -> fail "two memory operands"
    | Test (_, Imm _, _) -> fail "test of an immediate"
    | Imul (sz, d, src) -> not_b "imul reg, r/m" sz; ins st sz 0 0x0FAF true (gpr d) src 0
    | Imul3 (sz, d, src, v) ->
      not_b "imul reg, r/m, imm" sz;
      let v = simm sz (Int64.of_int v) and d = gpr d in
      if fits8 v then (ins st sz 0 0x6B true d src 1; byte b v)
      else (ins st sz 0 0x69 true d src (ilen sz); imm b sz v)
    | Not (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 2 x 0
    | Neg (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 3 x 0
    | Mul1 (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 4 x 0
    | Imul1 (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 5 x 0
    | Div (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 6 x 0
    | Idiv (sz, x) -> ins st sz 0 (0xF6 lor wb sz) false 7 x 0
    | Cwd sz ->
      (match sz with W -> byte b 0x66 | Q -> byte b 0x48 | L -> () | B -> fail "cwd has no 8-bit form");
      byte b 0x99
    | Sh (op, sz, x) -> ins st sz 0 (0xD2 lor wb sz) false (sh_n op) x 0
    | ShImm (op, sz, x, n) ->
      if n < 0 || n > 255 then fail "shift count %d" n;
      if n = 1 then ins st sz 0 (0xD0 lor wb sz) false (sh_n op) x 0
      else (ins st sz 0 (0xC0 lor wb sz) false (sh_n op) x 1; byte b n)
    | Setcc (c, x) -> ins st B 0 (0x0F90 lor cc_n c) false 0 x 0
    | Cmov (c, sz, d, src) -> not_b "cmov" sz; ins st sz 0 (0x0F40 lor cc_n c) true (gpr d) src 0
    | Bsr (sz, d, src) -> not_b "bsr" sz; ins st sz 0 0x0FBD true (gpr d) src 0
    | Bsf (sz, d, src) -> not_b "bsf" sz; ins st sz 0 0x0FBC true (gpr d) src 0
    | Popcnt (sz, d, src) -> not_b "popcnt" sz; ins st sz 0xF3 0x0FB8 true (gpr d) src 0
    | LockXadd (sz, m, r) -> ins st sz 0xF0 (0x0FC0 lor wb sz) true (gpr r) (Mem m) 0
    | JmpInd x -> ins st L 0 0xFF false 4 x 0
    | CallInd x -> ins st L 0 0xFF false 2 x 0
    | Call s ->
      byte b 0xE8;
      st.rl <- { r_offset = Buffer.length b; r_kind = R_PLT32; r_sym = s; r_addend = -4 } :: st.rl;
      le32 b 0
    | Ret -> byte b 0xC3
    | Push r -> let r = gpr r in rex b false 0 0 r false; byte b (0x50 lor (r land 7))
    | Pop r -> let r = gpr r in rex b false 0 0 r false; byte b (0x58 lor (r land 7))
    | Ud2 -> byte b 0x0F; byte b 0x0B
    | MovGot (r, s) ->
      (* the linker may relax this to a lea, and needs the REX byte to be there for that *)
      let r = gpr r in
      byte b (0x48 lor ((r lsr 1) land 4)); byte b 0x8B; byte b (((r land 7) lsl 3) lor 5);
      st.rl <- { r_offset = Buffer.length b; r_kind = R_GOTPCRELX; r_sym = s; r_addend = -4 } :: st.rl;
      le32 b 0
    | Fmov (_, Reg d, Reg s) -> rr st 0 false false 0x0F28 (xr d) (xr s)
    | Fmov (f, Reg d, (Mem _ as src)) -> sse st (fp f) false 0x0F10 (xr d) src
    | Fmov (f, Mem m, Reg s) -> rm_mem st (fp f) false false 0x0F11 (xr s) m 0
    | Fmov _ -> fail "fmov: these operands"
    | Fop (op, f, d, src) -> sse st (fp f) false (fop_n op) (xr d) src
    | Fcmp (f, d, src) -> sse st (pd f) false 0x0F2E (xr d) src
    | Cvtsi2f (f, isz, d, src) -> l_or_q "cvtsi2ss/sd" isz; ins st isz (fp f) 0x0F2A false (xr d) src 0
    | Cvttf2si (f, isz, d, src) -> l_or_q "cvttss/sd2si" isz; sse st (fp f) (isz = Q) 0x0F2C (gpr d) src
    | Cvtf2f (f, d, src) -> sse st (fp f) false 0x0F5A (xr d) src
    | MovXG (sz, x, g) -> l_or_q "movd/movq" sz; rr st 0x66 (sz = Q) false 0x0F6E (xr x) (gpr g)
    | MovGX (sz, g, x) -> l_or_q "movd/movq" sz; rr st 0x66 (sz = Q) false 0x0F7E (xr x) (gpr g)
    | Fxor (f, d, src) -> sse st (pd f) false 0x0F57 (xr d) src
    | Fand (f, d, src) -> sse st (pd f) false 0x0F54 (xr d) src
    | Vmov (Reg d, Reg s) -> rr st 0x66 false false 0x0F6F (xr d) (xr s)
    | Vmov (Reg d, (Mem _ as src)) -> sse st 0xF3 false 0x0F6F (xr d) src
    | Vmov (Mem m, Reg s) -> rm_mem st 0xF3 false false 0x0F7F (xr s) m 0
    | Vmov _ -> fail "vmov: these operands"
    | Vop (op, d, src) -> sse st 0x66 false (match op with PCmpEqB -> 0x0F74 | PAnd -> 0x0FDB | PUnpcklBW -> 0x0F60 | PUnpcklWD -> 0x0F61) (xr d) src
    | Pshufd (d, Reg s, k) -> rr st 0x66 false false 0x0F70 (xr d) (xr s); byte b k
    | Pshufd (d, Mem m, k) -> rm_mem st 0x66 false false 0x0F70 (xr d) m 1; byte b k
    | Pshufd _ -> fail "pshufd: these operands"
    | Pmovmskb (d, s) -> rr st 0x66 false false 0x0FD7 (gpr d) (xr s)
    | RepMovsb -> byte b 0xF3; byte b 0xA4
    | RepStosb -> byte b 0xF3; byte b 0xAA
    | Jmp _ | Jcc _ | Label _ | Align _ -> assert false

  (* the padding gas writes: the longest nop as often as it fits, then one for the rest; past
     87 bytes a jump over the nops *)
  let nop_seq = [|
    ""; "\x90"; "\x66\x90"; "\x0F\x1F\x00"; "\x0F\x1F\x40\x00"; "\x0F\x1F\x44\x00\x00";
    "\x66\x0F\x1F\x44\x00\x00"; "\x0F\x1F\x80\x00\x00\x00\x00"; "\x0F\x1F\x84\x00\x00\x00\x00\x00";
    "\x66\x0F\x1F\x84\x00\x00\x00\x00\x00"; "\x66\x2E\x0F\x1F\x84\x00\x00\x00\x00\x00";
    "\x66\x66\x2E\x0F\x1F\x84\x00\x00\x00\x00\x00" |]

  let nops out at n =
    let at, n =
      if n / 11 <= 7 then at, n
      else if n - 2 <= 127 then (Bytes.set_uint8 out at 0xEB; Bytes.set_uint8 out (at + 1) (n - 2); at + 2, n - 2)
      else (Bytes.set_uint8 out at 0xE9; Bytes.set_int32_le out (at + 1) (Int32.of_int (n - 5)); at + 5, n - 5) in
    let whole = n / 11 in
    for k = 0 to whole - 1 do Bytes.blit_string nop_seq.(11) 0 out (at + 11 * k) 11 done;
    Bytes.blit_string nop_seq.(n mod 11) 0 out (at + 11 * whole) (n mod 11)
end

(* the passes of the plain kind [assemble] makes before the other kind; the tests set it to 0
   to put everything through the other kind *)
let plain_passes = ref 16

(* [assemble insns] is the code of one function and the relocations in it, their offsets counted
   from the start of that code. Jumps between labels of the function are resolved here, each in
   its short form where the distance allows. [Align n] counts from the start of the function,
   so the function itself must be placed at a multiple of the largest n it uses.

   Everything but jumps, labels and alignment is encoded once into one buffer. Those three are
   kept aside as "points", each with its place in that buffer, and only they are looked at
   again. Jumps start short and only ever grow, as in gas, until a pass over the points grows
   none; that pass has then seen every jump against the final addresses. *)
let assemble (insns : insn list) : Bytes.t * reloc list =
  let count = ref 0 in
  let n = List.fold_left (fun n i -> incr count; match i with Jmp _ | Jcc _ | Label _ | Align _ -> n + 1 | _ -> n) 0 insns in
  let st = { Enc.b = Buffer.create (5 * !count + 16); rl = [] } in
  let pos = Array.make n 0                  (* where the point is in the buffer *)
  and kind = Array.make n 0                 (* a jump: its condition, 16 for jmp; a label: -1; Align a: -1 - a *)
  and arg = Array.make n 0 in               (* the label; for a jump, later the point of its label *)
  let np = ref 0 and k = ref 0 in
  let point kd a = let j = !np in pos.(j) <- Buffer.length st.b; kind.(j) <- kd; arg.(j) <- a; np := j + 1 in
  (try
     List.iter (fun i ->
         (match i with
          | Jmp l -> point 16 l
          | Jcc (c, l) -> point (Enc.cc_n c) l
          | Label l -> point (-1) l
          | Align a -> if a < 1 then Enc.fail "alignment %d" a; point (-1 - a) 0
          | _ -> Enc.encode st i);
         incr k) insns
   with Failure m -> failwith (Printf.sprintf "%s (instruction %d)" m !k));
  if n = 0 then (Buffer.to_bytes st.b, List.rev st.rl)
  else begin
    let addr = Array.make n 0               (* where the point is in the function *)
    and size = Array.make n 0               (* the bytes it takes itself *)
    and region = Array.make n 0 in          (* the number of alignments before it *)
    (* the labels: an array when their numbers are close together, as they mostly are *)
    let lo = ref max_int and hi = ref min_int in
    for i = 0 to n - 1 do
      if kind.(i) = -1 then (if arg.(i) < !lo then lo := arg.(i); if arg.(i) > !hi then hi := arg.(i))
    done;
    let lo = !lo and hi = !hi in
    let span = if lo > hi then -1 else hi - lo in
    let dense = span >= 0 && span < 4 * n + 64 in
    let arr = if dense then Array.make (span + 1) (-1) else [||]
    and tbl = Hashtbl.create (if dense then 1 else n) in
    let r = ref 0 in
    for i = 0 to n - 1 do
      region.(i) <- !r;
      let kd = kind.(i) in
      if kd >= 0 then size.(i) <- 2
      else if kd < -1 then incr r
      else begin
        let l = arg.(i) in
        if (if dense then arr.(l - lo) >= 0 else Hashtbl.mem tbl l) then Enc.fail "label %d defined twice" l;
        if dense then arr.(l - lo) <- i else Hashtbl.add tbl l i
      end
    done;
    let pad a k = let m = a mod k in if m = 0 then 0 else k - m in
    let d = ref 0 in
    for i = 0 to n - 1 do
      let a = pos.(i) + !d and kd = kind.(i) in
      addr.(i) <- a;
      if kd >= 0 then begin
        let l = arg.(i) in
        let t = if dense then (if l < lo || l > hi then -1 else arr.(l - lo))
          else (try Hashtbl.find tbl l with Not_found -> -1) in
        if t < 0 then Enc.fail "jump to the undefined label %d" l;
        arg.(i) <- t
      end else if kd < -1 then size.(i) <- pad a (-1 - kd);
      d := !d + size.(i)
    done;
    let pass = ref 0 and changed = ref true in
    while !changed && !pass < !plain_passes do
      changed := false;
      incr pass;
      let d = ref 0 in
      for i = 0 to n - 1 do
        let a = pos.(i) + !d and kd = kind.(i) in
        let stretch = a - addr.(i) in       (* how far this pass has moved this point *)
        addr.(i) <- a;
        if kd < -1 then size.(i) <- pad a (-1 - kd)
        else if kd >= 0 && size.(i) = 2 then begin
          let t = arg.(i) in
          (* A label further on still has the address of the last pass. It is taken to move as
             far as this jump did, unless an alignment in between may absorb the move. *)
          let ta =
            if t < i then addr.(t)
            else if stretch < 0 || region.(t) = region.(i) then addr.(t) + stretch
            else addr.(t) in
          let dist = ta - (a + 2) in
          if (dist < -128 || dist > 127) && (t < i || ta >= a) then begin
            size.(i) <- (if kd = 16 then 5 else 6);
            changed := true
          end
        end;
        d := !d + size.(i)
      done
    done;
    (* A forward jump that has to grow because a later one inside its reach grew is only seen
       on the next pass, so a run of jumps that push each other out of reach takes a pass each:
       the square of their number in all. Ordinary code is done in two or three passes. After
       [plain_passes] of them a pass goes back instead when a jump grows: the short forward
       jumps it lies inside start at most 129 bytes before it, [est], their distance, grows
       with it, and the pass goes on from the first one now out of reach. A jump grows once,
       so the work is in proportion to the points. Without alignment the outcome is the same
       either way (the fewest long jumps); with it, both are right but may differ. *)
    if !changed then begin
      let est = Array.make n 0 in
      while !changed do
        changed := false;
        for i = 0 to n - 1 do
          if kind.(i) >= 0 && size.(i) = 2 && arg.(i) > i then est.(i) <- addr.(arg.(i)) - (addr.(i) + 2)
        done;
        let i = ref 0 and d = ref 0 in
        while !i < n do
          let j = !i in
          let a = pos.(j) + !d and kd = kind.(j) in
          let next = ref (j + 1) in
          addr.(j) <- a;
          if kd < -1 then size.(j) <- pad a (-1 - kd)
          else if kd >= 0 && size.(j) = 2 then begin
            let t = arg.(j) in
            if (if t < j then addr.(t) - (a + 2) < -128 else est.(j) > 127) then begin
              let grow = if kd = 16 then 3 else 4 in
              size.(j) <- 2 + grow;
              changed := true;
              let q = ref (j - 1) in
              while !q >= 0 && a - addr.(!q) <= 129 do
                let q' = !q in
                (* not over an alignment, which may absorb the growth: the next pass sees to those *)
                if kind.(q') >= 0 && size.(q') = 2 && arg.(q') > j && region.(arg.(q')) = region.(q') then begin
                  est.(q') <- est.(q') + grow;
                  if est.(q') > 127 then next := q'
                end;
                decr q
              done
            end
          end;
          if !next <= j then d := addr.(!next) - pos.(!next) else d := !d + size.(j);
          i := !next
        done
      done
    end;
    let flen = Buffer.length st.b in
    let total = flen + addr.(n - 1) + size.(n - 1) - pos.(n - 1) in
    let out = Bytes.create total in
    let prev = ref 0 in
    for i = 0 to n - 1 do
      let p = pos.(i) and a = addr.(i) and kd = kind.(i) in
      let len = p - !prev in
      Buffer.blit st.b !prev out (a - len) len;
      prev := p;
      if kd >= 0 then begin
        let dist = addr.(arg.(i)) - (a + size.(i)) in
        if size.(i) = 2 then begin
          Bytes.set_uint8 out a (if kd = 16 then 0xEB else 0x70 lor kd);
          Bytes.set_int8 out (a + 1) dist
        end else if kd = 16 then (Bytes.set_uint8 out a 0xE9; Bytes.set_int32_le out (a + 1) (Int32.of_int dist))
        else begin
          Bytes.set_uint8 out a 0x0F; Bytes.set_uint8 out (a + 1) (0x80 lor kd);
          Bytes.set_int32_le out (a + 2) (Int32.of_int dist)
        end
      end else if kd < -1 then Enc.nops out a size.(i)
    done;
    Buffer.blit st.b !prev out (total - (flen - !prev)) (flen - !prev);
    (* move the relocations by what was put in before them; they come last first *)
    let j = ref (n - 1) in
    let rl =
      List.fold_left (fun acc r ->
          while !j >= 0 && pos.(!j) > r.r_offset do decr j done;
          let shift = if !j < 0 then 0 else addr.(!j) + size.(!j) - pos.(!j) in
          (if shift = 0 then r else { r with r_offset = r.r_offset + shift }) :: acc) [] st.rl in
    (out, rl)
  end
