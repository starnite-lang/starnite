(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Tests of the x86-64 encoder and of the ELF writer.

   1. Every instruction form, written out in assembler syntax, goes through GNU as; the bytes
      and the relocations must be the ones [X86.assemble] gives.
   2. Functions with jumps, labels and alignment go the same way, and are also checked on
      their own: every jump must land on its label.
   3. An object made by [Elf.write] is read by readelf, linked by ld and gcc with a C main,
      and run.

   [test_asm.exe bench] times the two modules instead. STN_ASM_KEEP=1 keeps the files. *)

open Stn_native
open X86
open Printf

(* ---- helpers ---- *)

let dir =
  let f = Filename.temp_file "stn-asm" "" in
  Sys.remove f; Sys.mkdir f 0o700; f

let in_dir name = Filename.concat dir name
let run fmt = ksprintf (fun c -> Sys.command c = 0) fmt
let must fmt = ksprintf (fun c -> if Sys.command c <> 0 then (eprintf "command failed: %s\n" c; exit 2)) fmt

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

let write f s = let oc = open_out_bin f in output_string oc s; close_out oc
let hex s = String.concat " " (List.init (String.length s) (fun i -> sprintf "%02x" (Char.code s.[i])))

let failures = ref 0
let report name ok detail =
  if not ok then incr failures;
  printf "%-56s %s%s\n%!" name (if ok then "ok" else "FAILED") (if detail = "" then "" else "  (" ^ detail ^ ")")

(* ---- instructions in the syntax of gas (.intel_syntax noprefix) ---- *)

let r64 = [| "rax"; "rcx"; "rdx"; "rbx"; "rsp"; "rbp"; "rsi"; "rdi"; "r8"; "r9"; "r10"; "r11"; "r12"; "r13"; "r14"; "r15" |]
let r32 = [| "eax"; "ecx"; "edx"; "ebx"; "esp"; "ebp"; "esi"; "edi" |]
let r16 = [| "ax"; "cx"; "dx"; "bx"; "sp"; "bp"; "si"; "di" |]
let r8l = [| "al"; "cl"; "dl"; "bl"; "spl"; "bpl"; "sil"; "dil" |]

let rn sz r =
  if r >= 16 then sprintf "xmm%d" (r - 16)
  else match sz with
    | Q -> r64.(r)
    | L -> if r < 8 then r32.(r) else r64.(r) ^ "d"
    | W -> if r < 8 then r16.(r) else r64.(r) ^ "w"
    | B -> if r < 8 then r8l.(r) else r64.(r) ^ "b"

let mem_s (m : mem) =
  match m.sym with
  | Some s -> sprintf "[rip + %s%+d]" s m.disp
  | None ->
    if m.base < 0 && m.index < 0 then sprintf "[%d]" m.disp
    else
      sprintf "[%s%s%s%+d]" (if m.base < 0 then "" else r64.(m.base))
        (if m.base >= 0 && m.index >= 0 then "+" else "")
        (if m.index < 0 then "" else sprintf "%s*%d" r64.(m.index) m.scale) m.disp

let ptr = function B -> "BYTE" | W -> "WORD" | L -> "DWORD" | Q -> "QWORD"
let fptr = function FS -> "DWORD" | FD -> "QWORD"

(* an operand whose memory form is "<p> PTR [...]" *)
let op_p p sz = function
  | Reg r -> rn sz r
  | Mem m -> sprintf "%s PTR %s" p (mem_s m)
  | Imm v -> sprintf "%Ld" v
let op sz o = op_p (ptr sz) sz o
let fo f o = op_p (fptr f) Q o

let cc_s = function
  | O -> "o" | NO -> "no" | B_ -> "b" | AE -> "ae" | E -> "e" | NE -> "ne" | BE -> "be" | A -> "a"
  | S -> "s" | NS -> "ns" | P -> "p" | NP -> "np" | LT -> "l" | GE -> "ge" | LE -> "le" | G -> "g"
let alu_s = function Add -> "add" | Or -> "or" | Adc -> "adc" | Sbb -> "sbb" | And -> "and" | Sub -> "sub" | Xor -> "xor" | Cmp -> "cmp"
let sh_s = function Shl -> "shl" | Shr -> "shr" | Sar -> "sar" | Rol -> "rol" | Ror -> "ror"
let fop_s = function FAdd -> "add" | FSub -> "sub" | FMul -> "mul" | FDiv -> "div" | FSqrt -> "sqrt" | FMin -> "min" | FMax -> "max"
let fs = function FS -> "ss" | FD -> "sd"

(* [fn] names the function, to keep the labels of different functions apart *)
let show fn (i : insn) =
  match i with
  (* the documented choice for a 64-bit constant (gas would write the first as 48 C7, 7 bytes) *)
  | Mov (Q, Reg d, Imm v) when Int64.compare v 0L >= 0 && Int64.compare v 0xFFFFFFFFL <= 0 -> sprintf "mov %s, %Ld" (rn L d) v
  | Mov (Q, Reg d, Imm v) when Int64.compare v 0L < 0 && Int64.compare v (-0x80000000L) >= 0 -> sprintf "mov %s, %Ld" (rn Q d) v
  | Mov (Q, Reg d, Imm v) -> sprintf "movabs %s, %Ld" (rn Q d) v
  | Mov (sz, d, s) -> sprintf "mov %s, %s" (op sz d) (op sz s)
  (* into a 64-bit register the encoder writes the 32-bit form, as the spec allows *)
  | Movzx (dsz, d, ssz, s) -> sprintf "movzx %s, %s" (rn (if dsz = Q then L else dsz) d) (op ssz s)
  | Movsx (dsz, d, ssz, s) -> sprintf "%s %s, %s" (if ssz = L then "movsxd" else "movsx") (rn dsz d) (op ssz s)
  | Lea (sz, d, m) -> sprintf "lea %s, %s" (rn sz d) (mem_s m)
  | Alu (o, sz, d, s) -> sprintf "%s %s, %s" (alu_s o) (op sz d) (op sz s)
  | Test (sz, a, b) -> sprintf "test %s, %s" (op sz a) (op sz b)
  | Imul (sz, d, s) -> sprintf "imul %s, %s" (rn sz d) (op sz s)
  | Imul3 (sz, d, s, v) -> sprintf "imul %s, %s, %d" (rn sz d) (op sz s) v
  | Mul1 (sz, x) -> "mul " ^ op sz x
  | Imul1 (sz, x) -> "imul " ^ op sz x
  | Div (sz, x) -> "div " ^ op sz x
  | Idiv (sz, x) -> "idiv " ^ op sz x
  | Cwd sz -> (match sz with W -> "cwd" | L -> "cdq" | Q -> "cqo" | B -> failwith "show: cwd B")
  | Neg (sz, x) -> "neg " ^ op sz x
  | Not (sz, x) -> "not " ^ op sz x
  | Sh (o, sz, x) -> sprintf "%s %s, cl" (sh_s o) (op sz x)
  | ShImm (o, sz, x, n) -> sprintf "%s %s, %d" (sh_s o) (op sz x) n
  | Setcc (c, x) -> sprintf "set%s %s" (cc_s c) (op B x)
  | Cmov (c, sz, d, s) -> sprintf "cmov%s %s, %s" (cc_s c) (rn sz d) (op sz s)
  | Bsr (sz, d, s) -> sprintf "bsr %s, %s" (rn sz d) (op sz s)
  | Bsf (sz, d, s) -> sprintf "bsf %s, %s" (rn sz d) (op sz s)
  | Popcnt (sz, d, s) -> sprintf "popcnt %s, %s" (rn sz d) (op sz s)
  | LockXadd (sz, m, r) -> sprintf "lock xadd %s, %s" (op sz (Mem m)) (rn sz r)
  | Jmp l -> sprintf "jmp .L%s_%d" fn l
  | Jcc (c, l) -> sprintf "j%s .L%s_%d" (cc_s c) fn l
  | JmpInd x -> "jmp " ^ op Q x
  | Call s -> sprintf "call %s@PLT" s
  | CallInd x -> "call " ^ op Q x
  | Ret -> "ret"
  | Push r -> "push " ^ r64.(r)
  | Pop r -> "pop " ^ r64.(r)
  | Ud2 -> "ud2"
  | Label l -> sprintf ".L%s_%d:" fn l
  | Align n -> sprintf ".balign %d" n
  | MovGot (r, s) -> sprintf "mov %s, QWORD PTR [rip + %s@GOTPCREL]" r64.(r) s
  | Fmov (_, Reg d, Reg s) -> sprintf "movaps %s, %s" (rn Q d) (rn Q s)
  | Fmov (f, d, s) -> sprintf "mov%s %s, %s" (fs f) (fo f d) (fo f s)
  | Fop (o, f, d, s) -> sprintf "%s%s %s, %s" (fop_s o) (fs f) (rn Q d) (fo f s)
  | Fcmp (f, d, s) -> sprintf "ucomi%s %s, %s" (fs f) (rn Q d) (fo f s)
  | Cvtsi2f (f, isz, d, s) -> sprintf "cvtsi2%s %s, %s" (fs f) (rn Q d) (op isz s)
  | Cvttf2si (f, isz, d, s) -> sprintf "cvtt%s2si %s, %s" (fs f) (rn isz d) (fo f s)
  | Cvtf2f (f, d, s) -> sprintf "%s %s, %s" (match f with FS -> "cvtss2sd" | FD -> "cvtsd2ss") (rn Q d) (fo f s)
  | MovXG (sz, x, g) -> sprintf "%s %s, %s" (if sz = Q then "movq" else "movd") (rn Q x) (rn sz g)
  | MovGX (sz, g, x) -> sprintf "%s %s, %s" (if sz = Q then "movq" else "movd") (rn sz g) (rn Q x)
  | Fxor (f, d, s) -> sprintf "xor%s %s, %s" (match f with FS -> "ps" | FD -> "pd") (rn Q d) (op_p "XMMWORD" Q s)
  | Fand (f, d, s) -> sprintf "and%s %s, %s" (match f with FS -> "ps" | FD -> "pd") (rn Q d) (op_p "XMMWORD" Q s)
  | Vmov (Reg d, Reg s) -> sprintf "movdqa %s, %s" (rn Q d) (rn Q s)
  | Vmov (d, s) -> sprintf "movdqu %s, %s" (op_p "XMMWORD" Q d) (op_p "XMMWORD" Q s)
  | Vop (o, d, s) ->
      sprintf "%s %s, %s" (match o with PCmpEqB -> "pcmpeqb" | PAnd -> "pand" | PUnpcklBW -> "punpcklbw" | PUnpcklWD -> "punpcklwd") (rn Q d) (op_p "XMMWORD" Q s)
  | Pshufd (d, s, k) -> sprintf "pshufd %s, %s, %d" (rn Q d) (op_p "XMMWORD" Q s) k
  | Pmovmskb (d, s) -> sprintf "pmovmskb %s, %s" (rn L d) (rn Q s)
  | RepMovsb -> "rep movsb"
  | RepStosb -> "rep stosb"

(* ---- running gas ---- *)

(* what as made: the bytes of a section by its name, and the relocations in it *)
let read_obj (s : string) =
  let u16 s o = String.get_uint16_le s o
  and u32 s o = Int32.to_int (String.get_int32_le s o) land 0xFFFFFFFF
  and u64 s o = Int64.to_int (String.get_int64_le s o) in
  let shoff = u64 s 0x28 and shnum = u16 s 0x3C in
  let sh i field = shoff + 64 * i + field in
  let data i = if u32 s (sh i 4) = 8 then "" else String.sub s (u64 s (sh i 0x18)) (u64 s (sh i 0x20)) in
  let str tab o = String.sub tab o (String.index_from tab o '\000' - o) in
  let names = data (u16 s 0x3E) in
  let by_name = Hashtbl.create 64 in
  for i = 0 to shnum - 1 do Hashtbl.replace by_name (str names (u32 s (sh i 0))) i done;
  let section name = match Hashtbl.find_opt by_name name with Some i -> data i | None -> "" in
  let relocs name =
    match Hashtbl.find_opt by_name (".rela" ^ name) with
    | None -> []
    | Some i ->
      let r = data i and symtab = u32 s (sh i 0x28) in
      let syms = data symtab and strs = data (u32 s (sh symtab 0x28)) in
      List.init (String.length r / 24) (fun k ->
          let kind = match u32 r (24 * k + 8) with
            | 1 -> R_ABS64 | 2 -> R_PC32 | 4 -> R_PLT32 | 42 -> R_GOTPCRELX
            | t -> failwith (sprintf "an unexpected relocation from as: type %d" t) in
          { r_offset = u64 r (24 * k); r_kind = kind; r_sym = str strs (u32 syms (24 * u32 r (24 * k + 12))); r_addend = u64 r (24 * k + 16) }) in
  section, relocs

(* assembles the text [body] writes *)
let gas name (body : Buffer.t -> unit) =
  let b = Buffer.create 65536 in
  Buffer.add_string b ".intel_syntax noprefix\n.text\n";
  body b;
  let f ext = Filename.quote (in_dir (name ^ ext)) in
  write (in_dir (name ^ ".s")) (Buffer.contents b);
  must "as --64 %s -o %s" (f ".s") (f ".o");
  read_obj (read (in_dir (name ^ ".o")))

let reloc_s r =
  sprintf "%x %s %s%+d" r.r_offset
    (match r.r_kind with R_PC32 -> "PC32" | R_PLT32 -> "PLT32" | R_GOTPCRELX -> "GOTPCRELX" | R_ABS64 -> "ABS64")
    r.r_sym r.r_addend

let by_offset = List.sort (fun a b -> compare a.r_offset b.r_offset)

(* the first relocation that differs, if any *)
let rec reloc_diff ours theirs =
  match ours, theirs with
  | [], [] -> ""
  | a :: x, b :: y -> if a = b then reloc_diff x y else sprintf "ours %s, as %s" (reloc_s a) (reloc_s b)
  | a :: _, [] -> "only ours: " ^ reloc_s a
  | [], b :: _ -> "only as: " ^ reloc_s b

(* ---- 1. every instruction form ---- *)

let mk base index scale disp = { base; index; scale; disp; sym = None }
let mb base disp = mk base (-1) 1 disp
let rip s disp = { base = -1; index = -1; scale = 1; disp; sym = Some s }

let all16 = List.init 16 Fun.id
let some = [ rax; rcx; rbx; rsp; rbp; rsi; rdi; r8; r12; r13; r15 ]
let few = [ rax; rbx; rsp; rsi; r9; r13 ]
let xmms = List.map xmm [ 0; 1; 7; 8; 9; 15 ]
let sizes = [ B; W; L; Q ]
let wlq = [ W; L; Q ]
let ccs = [ O; NO; B_; AE; E; NE; BE; A; S; NS; P; NP; LT; GE; LE; G ]

let mems_full =
  List.concat_map (fun b ->
      List.map (mb b) [ 0; 8; -8; 127; -128; 128; -129; 0x12345678; -0x80000000; 0x7FFFFFFF ]) all16
  @ List.concat_map (fun b ->
      List.concat_map (fun i ->
          List.concat_map (fun s -> List.map (mk b i s) [ 0; 16; -200 ]) [ 1; 2; 4; 8 ])
        [ rax; rcx; rbp; r9; r12; r13; r15 ]) [ rax; rsp; rbp; r9; r12; r13 ]
  @ List.concat_map (fun i ->
      List.concat_map (fun s -> List.map (mk (-1) i s) [ 0; 64; -100000 ]) [ 1; 2; 4; 8 ]) [ rax; rbp; r9; r12; r13 ]
  @ List.map (mk (-1) (-1) 1) [ 0; 0x1234; -16; 0x7FFFFFFF ]
  @ List.map (rip "ext_var") [ 0; 16; -16; 0x1000 ]

let mems_few =
  [ mb rax 0; mb rsp 0; mb rbp 0; mb r12 8; mb r13 0; mb rbx (-129); mk rsi rdi 4 16; mk r8 r9 8 0;
    mk rbp r15 2 0; mk (-1) r14 8 4; mk (-1) (-1) 1 0x1234; rip "ext_var" 0; rip "ext_var" (-12) ]

let imms = function
  | B -> [ 0L; 1L; -1L; 127L; 128L; 255L; -128L ]
  | W -> [ 0L; 1L; -1L; 127L; 128L; -128L; -129L; 0x7FFFL; 0x8000L; 0xFFFFL; 0xFF80L; 0xFF7FL; -0x8000L ]
  | L -> [ 0L; 1L; -1L; 127L; 128L; 255L; -128L; -129L; 1000L; 0x7FFFFFFFL; 0x80000000L; 0xFFFFFFFFL; 0xFFFFFF80L; 0xFFFFFF7FL; -0x80000000L ]
  | Q -> [ 0L; 1L; -1L; 127L; 128L; 255L; -128L; -129L; 1000L; 0x7FFFFFFFL; -0x80000000L ]
let imms64 = imms Q @ [ 0x80000000L; 0xFFFFFFFFL; 0x100000000L; -0x80000001L; 0x123456789ABCDEF0L; Int64.min_int; Int64.max_int ]

let cases () : insn list =
  let acc = ref [] in
  let add i = acc := i :: !acc in
  let rot = ref 0 in
  let next () = incr rot; !rot land 15 in                     (* each register in turn *)
  let regs l = List.map (fun r -> Reg r) l in
  let mems l = List.map (fun m -> Mem m) l in
  let each l f = List.iter f l in
  let rm_some = regs some @ mems mems_few and rm_all = regs all16 @ mems mems_few in
  (* mov *)
  each sizes (fun sz ->
      each all16 (fun d -> each all16 (fun s -> add (Mov (sz, Reg d, Reg s))));
      each mems_full (fun m -> add (Mov (sz, Reg (next ()), Mem m)); add (Mov (sz, Mem m, Reg (next ()))));
      each all16 (fun d -> each (if sz = Q then imms64 else imms sz) (fun v -> add (Mov (sz, Reg d, Imm v))));
      each mems_few (fun m -> each (imms sz) (fun v -> add (Mov (sz, Mem m, Imm v)))));
  (* extensions *)
  each [ W, B; L, B; Q, B; L, W; Q, W ] (fun (d, s) ->
      each few (fun r -> each rm_all (fun x -> add (Movzx (d, r, s, x)); add (Movsx (d, r, s, x)))));
  each few (fun r -> each rm_all (fun x -> add (Movsx (Q, r, L, x))));
  each [ L; Q ] (fun sz -> each mems_full (fun m -> add (Lea (sz, next (), m))));
  (* arithmetic *)
  each [ Add; Or; Adc; Sbb; And; Sub; Xor; Cmp ] (fun o ->
      each sizes (fun sz ->
          each some (fun d -> each some (fun s -> add (Alu (o, sz, Reg d, Reg s))));
          each few (fun r -> each mems_few (fun m -> add (Alu (o, sz, Reg r, Mem m)); add (Alu (o, sz, Mem m, Reg r))));
          each rm_some (fun x -> each (imms sz) (fun v -> add (Alu (o, sz, x, Imm v))))));
  each mems_full (fun m ->
      add (Alu (Add, L, Reg (next ()), Mem m)); add (Alu (Cmp, Q, Mem m, Imm 1000L)); add (Alu (Sub, B, Mem m, Reg (next ()))));
  each sizes (fun sz ->
      each some (fun a -> each some (fun b -> add (Test (sz, Reg a, Reg b))));
      each few (fun r -> each mems_few (fun m -> add (Test (sz, Mem m, Reg r)); add (Test (sz, Reg r, Mem m))));
      each rm_some (fun x -> each (imms sz) (fun v -> add (Test (sz, x, Imm v)))));
  each wlq (fun sz ->
      each few (fun d ->
          each rm_some (fun x ->
              add (Imul (sz, d, x));
              each (imms sz) (fun v -> add (Imul3 (sz, d, x, Int64.to_int v))))));
  each sizes (fun sz ->
      each rm_all (fun x ->
          add (Mul1 (sz, x)); add (Imul1 (sz, x)); add (Div (sz, x)); add (Idiv (sz, x)); add (Neg (sz, x)); add (Not (sz, x));
          each [ Shl; Shr; Sar; Rol; Ror ] (fun o ->
              add (Sh (o, sz, x));
              each [ 0; 1; 2; 7; 31; 63 ] (fun n -> add (ShImm (o, sz, x, n))))));
  each wlq (fun sz -> add (Cwd sz));
  (* conditions and bits *)
  each ccs (fun c ->
      each rm_all (fun x -> add (Setcc (c, x)));
      each wlq (fun sz -> each few (fun d -> each (regs few @ mems mems_few) (fun x -> add (Cmov (c, sz, d, x))))));
  each wlq (fun sz ->
      each few (fun d -> each rm_all (fun x -> add (Bsr (sz, d, x)); add (Bsf (sz, d, x)); add (Popcnt (sz, d, x)))));
  each sizes (fun sz -> each mems_few (fun m -> each all16 (fun r -> add (LockXadd (sz, m, r)))));
  (* control and stack *)
  each (regs all16 @ mems mems_full) (fun x -> add (JmpInd x); add (CallInd x));
  each all16 (fun r -> add (Push r); add (Pop r); add (MovGot (r, "ext_var")); add (MovGot (r, "ext_fn")));
  add (Call "ext_fn"); add Ret; add Ud2; add RepMovsb; add RepStosb;
  (* SSE2 *)
  let all_x = List.init 16 xmm in
  let xm = regs xmms @ mems mems_few in
  each [ FS; FD ] (fun f ->
      each all_x (fun d -> each all_x (fun s -> add (Fmov (f, Reg d, Reg s))));
      each mems_full (fun m -> add (Fmov (f, Reg (xmm (next ())), Mem m)); add (Fmov (f, Mem m, Reg (xmm (next ())))));
      each xmms (fun d ->
          each xm (fun x ->
              each [ FAdd; FSub; FMul; FDiv; FSqrt; FMin; FMax ] (fun o -> add (Fop (o, f, d, x)));
              add (Fcmp (f, d, x)); add (Cvtf2f (f, d, x)); add (Fxor (f, d, x)); add (Fand (f, d, x)));
          each [ L; Q ] (fun isz -> each rm_some (fun x -> add (Cvtsi2f (f, isz, d, x)))));
      each [ L; Q ] (fun isz -> each some (fun d -> each xm (fun x -> add (Cvttf2si (f, isz, d, x))))));
  each [ L; Q ] (fun sz -> each all_x (fun x -> each all16 (fun g -> add (MovXG (sz, x, g)); add (MovGX (sz, g, x)))));
  (* whole registers *)
  each all_x (fun d -> each all_x (fun s -> add (Vmov (Reg d, Reg s))));
  each mems_full (fun m -> add (Vmov (Reg (xmm (next ())), Mem m)); add (Vmov (Mem m, Reg (xmm (next ())))));
  each xmms (fun d ->
      each xm (fun x ->
          each [ PCmpEqB; PAnd; PUnpcklBW; PUnpcklWD ] (fun o -> add (Vop (o, d, x)));
          each [ 0; 0x1B; 0xFF ] (fun k -> add (Pshufd (d, x, k)))));
  each all16 (fun g -> each all_x (fun x -> add (Pmovmskb (g, x))));
  List.rev !acc

let test_forms () =
  let cases = Array.of_list (cases ()) in
  let n = Array.length cases in
  (* a mark before each instruction, and their offsets in a section of their own *)
  let section, relocs =
    gas "forms" (fun b ->
        Array.iteri (fun k i -> bprintf b ".Lm%d: %s\n" k (show "" i)) cases;
        bprintf b ".Lm%d:\n.section .offs,\"\",@progbits\n" n;
        for k = 0 to n do bprintf b ".long .Lm%d - .Lm0\n" k done) in
  let text = section ".text" and theirs = relocs ".text" in
  let offs = Array.init (n + 1) (fun k -> Int32.to_int (String.get_int32_le (section ".offs") (4 * k))) in
  (* one instruction at a time *)
  let wrong = ref 0 in
  Array.iteri (fun k i ->
      let want = String.sub text offs.(k) (offs.(k + 1) - offs.(k)) in
      let got = try Bytes.to_string (fst (assemble [ i ])) with Failure m -> m in
      if got <> want then begin
        incr wrong;
        if !wrong <= 25 then printf "  %s\n    as:   %s\n    ours: %s\n" (show "" i) (hex want) (if String.length got > 20 then got else hex got)
      end) cases;
  report (sprintf "%d instruction forms, one at a time, against as" n) (!wrong = 0) (if !wrong = 0 then "" else sprintf "%d differ" !wrong);
  (* all of them as one function: the same bytes, and the relocations *)
  let all, ours = try assemble (Array.to_list cases) with Failure m -> (printf "  %s\n" m; Bytes.empty, []) in
  report "the same forms as one function" (Bytes.to_string all = text) "";
  let d = reloc_diff ours (by_offset theirs) in
  report (sprintf "their %d relocations" (List.length theirs)) (d = "" && theirs <> []) d

(* a few encodings written out by hand: the choices the comparison with as takes on trust *)
let test_fixed () =
  let s = "sym" in
  let pc32 at addend = [ { r_offset = at; r_kind = R_PC32; r_sym = s; r_addend = addend } ] in
  let fixed = [
    Mov (Q, Reg rax, Imm 5L), "b8 05 00 00 00", [];                                  (* mov eax, 5 *)
    Mov (Q, Reg r9, Imm 0xFFFFFFFFL), "41 b9 ff ff ff ff", [];
    Mov (Q, Reg rax, Imm (-1L)), "48 c7 c0 ff ff ff ff", [];
    Mov (Q, Reg rax, Imm 0x100000000L), "48 b8 00 00 00 00 01 00 00 00", [];
    Mov (L, Reg rax, Imm 0x100000005L), "b8 05 00 00 00", [];                        (* the low 32 bits *)
    Mov (L, Reg rax, Imm (-1L)), "b8 ff ff ff ff", [];
    Movzx (Q, rax, B, Reg rsi), "40 0f b6 c6", [];                                   (* movzx eax, sil *)
    Movsx (Q, rax, L, Reg rcx), "48 63 c1", [];
    Alu (Add, L, Reg rcx, Imm 0xFFFFFFFFL), "83 c1 ff", [];
    MovGot (rax, s), "48 8b 05 00 00 00 00", [ { r_offset = 3; r_kind = R_GOTPCRELX; r_sym = s; r_addend = -4 } ];
    MovGot (r9, s), "4c 8b 0d 00 00 00 00", [ { r_offset = 3; r_kind = R_GOTPCRELX; r_sym = s; r_addend = -4 } ];
    Call s, "e8 00 00 00 00", [ { r_offset = 1; r_kind = R_PLT32; r_sym = s; r_addend = -4 } ];
    Mov (L, Reg rax, Mem (rip s 8)), "8b 05 00 00 00 00", pc32 2 4;
    Alu (Cmp, L, Mem (rip s 0), Imm 100000L), "81 3d 00 00 00 00 a0 86 01 00", pc32 2 (-8);
    Alu (Cmp, L, Mem (rip s 0), Imm 5L), "83 3d 00 00 00 00 05", pc32 2 (-5);
    Mov (Q, Mem (rip s 0), Imm 1L), "48 c7 05 00 00 00 00 01 00 00 00", pc32 3 (-8);
    Mov (W, Mem (rip s 0), Imm 1L), "66 c7 05 00 00 00 00 01 00", pc32 3 (-6);
    Imul3 (Q, rax, Mem (rip s 16), 1000), "48 69 05 00 00 00 00 e8 03 00 00", pc32 3 8;
    Fmov (FD, Reg (xmm 9), Mem (rip s 0)), "f2 44 0f 10 0d 00 00 00 00", pc32 5 (-4);
  ] in
  let wrong = List.filter (fun (i, want, rl) ->
      let code, got = assemble [ i ] in
      let ok = hex (Bytes.to_string code) = want && got = rl in
      if not ok then printf "  %s: %s\n" (show "" i) (hex (Bytes.to_string code));
      not ok) fixed in
  report (sprintf "%d encodings and relocations written out by hand" (List.length fixed)) (wrong = []) ""

(* ---- 2. jumps, labels, alignment ---- *)

(* Lays the function out again from the instruction list and the bytes alone: the address of
   every label, then every jump must land on its label and every Align on a multiple. *)
let alone = Hashtbl.create 64
let bytes_alone i =
  match Hashtbl.find_opt alone i with
  | Some b -> b
  | None -> let b = fst (assemble [ i ]) in Hashtbl.add alone i b; b

let check_layout (insns : insn list) (code : Bytes.t) =
  let labels = Hashtbl.create 16 and jumps = ref [] in
  let at = ref 0 in
  let u8 k = Bytes.get_uint8 code k in
  let i32 k = Int32.to_int (Bytes.get_int32_le code k) in
  List.iter (fun i ->
      match i with
      | Label l -> Hashtbl.replace labels l !at
      | Align n ->
        (* the padding is nops, or a jump over nops *)
        while !at mod n <> 0 do
          at := !at + (match u8 !at with 0xEB -> 2 + u8 (!at + 1) | 0xE9 -> 5 + i32 (!at + 1) | _ -> 1)
        done
      | Jmp l | Jcc (_, l) ->
        let op = u8 !at in
        let size, dist =
          if op = 0xEB || op land 0xF0 = 0x70 then 2, Bytes.get_int8 code (!at + 1)
          else if op = 0xE9 then 5, i32 (!at + 1)
          else if op = 0x0F then 6, i32 (!at + 2)
          else failwith (sprintf "no jump at %#x" !at) in
        let right = match i, size with
          | Jcc (c, _), 2 -> op = 0x70 + Enc.cc_n c
          | Jcc (c, _), _ -> op = 0x0F && u8 (!at + 1) = 0x80 + Enc.cc_n c
          | _ -> op = 0xEB || op = 0xE9 in
        if not right then failwith (sprintf "the wrong jump at %#x" !at);
        jumps := (!at + size + dist, l) :: !jumps;
        at := !at + size
      | _ ->
        let b = bytes_alone i in
        if Bytes.sub code !at (Bytes.length b) <> b then failwith (sprintf "other bytes at %#x" !at);
        at := !at + Bytes.length b) insns;
  if !at <> Bytes.length code then failwith "the length";
  List.iter (fun (target, l) ->
      if Hashtbl.find labels l <> target then failwith (sprintf "a jump to label %d lands at %#x" l target)) !jumps

let filler rs =
  match Random.State.int rs 14 with
  | 0 | 1 -> Ret
  | 2 -> Push rbx
  | 3 | 4 -> Mov (L, Reg rax, Reg rcx)
  | 5 -> Mov (Q, Reg r9, Reg rdx)
  | 6 -> Alu (Add, Q, Reg rsp, Imm 8L)
  | 7 -> Mov (L, Reg rax, Imm 77L)
  | 8 -> Lea (Q, rdx, mb rsp 0x400)
  | 9 -> Mov (Q, Reg rax, Imm 0x1122334455667788L)
  | 10 -> Call "ext_fn"
  | 11 -> Mov (L, Reg rax, Mem (rip "ext_var" 4))
  | 12 -> Alu (Cmp, L, Mem (rip "ext_var" 0), Imm 100000L)
  | _ -> MovGot (rax, "ext_var")

(* [near]: jumps go to a label at most that many labels away, as in real code, which is where
   the two forms of a jump meet; 0 for anywhere *)
let random_fn rs len ~jumps ~aligns ~max_align ~near =
  let nlabels = 1 + len / 6 in
  let labels_at = Array.make (len + 1) [] in
  for l = 0 to nlabels - 1 do
    let p = if near > 0 then min len (l * 6 + Random.State.int rs 6) else Random.State.int rs (len + 1) in
    labels_at.(p) <- Label l :: labels_at.(p)
  done;
  let item p =
    let x = Random.State.float rs 1.0 in
    if x < jumps then begin
      let l = if near > 0 then max 0 (min (nlabels - 1) (p / 6 - near + Random.State.int rs (2 * near + 1))) else Random.State.int rs nlabels in
      if Random.State.bool rs then Jmp l else Jcc (List.nth ccs (Random.State.int rs 16), l)
    end else if x < jumps +. aligns then Align (1 lsl (1 + Random.State.int rs max_align))
    else filler rs in
  let acc = ref [] in
  for p = 0 to len do
    acc := List.rev_append labels_at.(p) !acc;
    if p < len then acc := item p :: !acc
  done;
  List.rev !acc

let rets n = List.init n (fun _ -> Ret)

(* forward and backward jumps over exactly [n] bytes, on both sides of the short form's reach *)
let boundary_fns () =
  List.concat_map (fun n ->
      List.concat_map (fun (j : int -> insn) ->
          [ [ j 0 ] @ rets n @ [ Label 0; Ret ];
            [ Label 0 ] @ rets n @ [ j 0; Ret ];
            [ j 0 ] @ rets (n - 20) @ [ Align 16 ] @ rets 9 @ [ Label 0; Ret ];
            [ Label 0 ] @ rets (n - 20) @ [ Align 16; Ret; Ret; Ret ] @ [ j 0 ];
            (* a jump over an alignment that another jump, growing, moves *)
            [ j 0; Jmp 1 ] @ rets (n - 10) @ [ Align 8; Label 0 ] @ rets 130 @ [ Label 1; Ret ];
            [ j 0; Ret; Jmp 1 ] @ rets (n - 100) @ [ Align 32; Ret; Align 64; Label 0 ] @ rets 130 @ [ Label 1; Ret ] ])
        [ (fun l -> Jmp l); (fun l -> Jcc (NE, l)) ]) (List.init 30 (fun k -> 112 + k))

(* Jump k reaches its label with nothing to spare, and jump k + 1 lies inside its reach. With
   [over] = 1 the last one does not reach: it grows, then so does the one before, and so on. *)
let chain k over =
  List.concat_map Fun.id
    (List.init k (fun i -> [ Jcc (E, i) ] @ rets 60 @ (if i > 0 then [ Label (i - 1) ] else []) @ rets 5)
     @ [ rets (62 + over) @ [ Label (k - 1); Ret ] ])

let is_jump = function Jmp _ | Jcc _ -> true | _ -> false

let test_jumps () =
  let rs = Random.State.make [| 20261227 |] in
  let fns =
    boundary_fns ()
    @ List.concat_map (fun (len, count) ->
        List.init count (fun k ->
            let jumps = [| 0.05; 0.15; 0.3; 0.5 |].(k mod 4) and aligns = [| 0.; 0.02; 0.1 |].(k mod 3) in
            random_fn rs len ~jumps ~aligns ~max_align:(if k mod 5 = 0 then 8 else 5) ~near:([| 0; 3; 8 |].(k / 2 mod 3))))
      [ 5, 60; 30, 200; 120, 200; 600, 80; 3000, 16; 20000, 3 ]
    @ List.concat_map (fun k -> [ chain k 0; chain k 1 ]) [ 1; 2; 3; 8; 12; 40; 300 ] in
  let fns = Array.of_list fns in
  let n = Array.length fns in
  (* a section for each function: as lays out a section as a whole, and one function growing
     would otherwise change what it does to the next *)
  let section, relocs =
    gas "jumps" (fun b ->
        Array.iteri (fun k f ->
            bprintf b ".section .text.f%d,\"ax\",@progbits\n" k;
            List.iter (fun i -> bprintf b "%s\n" (show (string_of_int k) i)) f) fns) in
  let count p l = List.length (List.filter p l) in
  let has_align = List.exists (function Align _ -> true | _ -> false) in
  let jumps = Array.fold_left (fun a f -> a + count is_jump f) 0 fns in
  let size f = List.fold_left (fun a i -> a + (if is_jump i then 2 else match i with Label _ | Align _ -> 0 | _ -> Bytes.length (bytes_alone i))) 0 f in
  (* [plain]: the usual passes, which are those of as; otherwise only the other kind, which
     must give the same where no alignment makes the outcome depend on the order *)
  let round plain =
    plain_passes := if plain then 16 else 0;
    let wrong = ref 0 and unsound = ref 0 and compared = ref 0 and long = ref 0 and nrel = ref 0 and rdiff = ref "" in
    Array.iteri (fun k f ->
        let name = sprintf ".text.f%d" k in
        let want = section name in
        let code, rl = assemble f in
        (try check_layout f code with Failure m | Invalid_argument m -> incr unsound; printf "  function %d: %s\n" k m);
        if not (has_align f) then long := !long + (Bytes.length code - size f) / 3;
        if plain || not (has_align f) then begin
          incr compared;
          let ours = Bytes.to_string code in
          if ours <> want then begin
            incr wrong;
            if !wrong <= 10 then begin
              let d = ref 0 in
              while !d < String.length ours && !d < String.length want && ours.[!d] = want.[!d] do incr d done;
              let cut s = String.sub s !d (min 12 (String.length s - !d)) in
              printf "  function %d (%d instructions): %d bytes, as has %d; at %#x ours %s, as %s\n" k (List.length f)
                (String.length ours) (String.length want) !d (hex (cut ours)) (hex (cut want));
              write (in_dir (sprintf "fn%d.ours" k)) ours;
              write (in_dir (sprintf "fn%d.as" k)) want;
              write (in_dir (sprintf "fn%d.s" k)) (String.concat "\n" (List.map (show (string_of_int k)) f) ^ "\n")
            end
          end else begin
            let theirs = by_offset (relocs name) in
            nrel := !nrel + List.length theirs;
            if !rdiff = "" then rdiff := reloc_diff rl theirs
          end
        end) fns;
    let which = if plain then "" else ", the other passes" in
    report (sprintf "%d functions, %d jumps%s: all land on their labels" n jumps which) (!unsound = 0) (sprintf "at least %d long" !long);
    report (sprintf "%d of them against as: the same bytes" !compared) (!wrong = 0) (if !wrong = 0 then "" else sprintf "%d differ" !wrong);
    report (sprintf "their %d relocations" !nrel) (!rdiff = "" && !nrel > 0) !rdiff in
  round true;
  round false;
  plain_passes := 16;
  (* longer chains than as is given: checked on their own, and they must not take a pass for
     every jump (some seconds for the longest, against a few hundredths) *)
  let spent = ref 0. in
  let ok = List.for_all (fun (k, over) ->
      let f = chain k over in
      let t = Sys.time () in
      let code, _ = assemble f in
      spent := !spent +. Sys.time () -. t;
      (try check_layout f code; Bytes.length code = size f + (if over = 1 then 4 * k else 0)
       with Failure m -> printf "  chain %d: %s\n" k m; false)) [ 5000, 0; 5000, 1; 40000, 0; 40000, 1 ] in
  report "chains of up to 40000 jumps that push each other" (ok && !spent < 3.) (sprintf "%.2f s" !spent)

(* ---- what the encoder must refuse ---- *)

let test_refused () =
  let bad = [
    "a virtual register", [ Mov (Q, Reg 32, Reg rax) ];
    "a virtual register as a base", [ Mov (Q, Reg rax, Mem (mb 40 0)) ];
    "a virtual register as an index", [ Lea (Q, rax, mk rax 33 1 0) ];
    "a virtual xmm register", [ Fop (FAdd, FD, 32, Reg (xmm 0)) ];
    "an xmm register in an integer instruction", [ Alu (Add, Q, Reg (xmm 1), Reg rax) ];
    "a general register in an SSE instruction", [ Fop (FAdd, FD, rax, Reg (xmm 0)) ];
    "an xmm register as a base", [ Mov (Q, Reg rax, Mem (mb (xmm 2) 0)) ];
    "rsp as an index", [ Mov (Q, Reg rax, Mem (mk rax rsp 1 0)) ];
    "a scale of 3", [ Mov (Q, Reg rax, Mem (mk rax rcx 3 0)) ];
    "a displacement past 32 bits", [ Mov (Q, Reg rax, Mem (mb rax 0x100000000)) ];
    "two memory operands", [ Mov (Q, Mem (mb rax 0), Mem (mb rcx 0)) ];
    "an immediate destination", [ Alu (Add, Q, Imm 1L, Reg rax) ];
    "a 64-bit immediate into memory", [ Mov (Q, Mem (mb rax 0), Imm 0x100000000L) ];
    "add r64, an unsigned 32-bit immediate", [ Alu (Add, Q, Reg rax, Imm 0x80000000L) ];
    "add r32, a 33-bit immediate", [ Alu (Add, L, Reg rax, Imm 0x100000000L) ];
    "test r8, 256", [ Test (B, Reg rax, Imm 256L) ];
    "imul r64, r64, a 33-bit immediate", [ Imul3 (Q, rax, Reg rax, 0x100000000) ];
    "an 8-bit imul", [ Imul (B, rax, Reg rcx) ];
    "an 8-bit cmov", [ Cmov (E, B, rax, Reg rcx) ];
    "a 16-bit lea", [ Lea (W, rax, mb rax 0) ];
    "movzx from 32 bits", [ Movzx (Q, rax, L, Reg rcx) ];
    "cvtsi2sd from 16 bits", [ Cvtsi2f (FD, W, xmm 0, Reg rax) ];
    "fmov between memories", [ Fmov (FD, Mem (mb rax 0), Mem (mb rcx 0)) ];
    "setcc of an immediate", [ Setcc (E, Imm 1L) ];
    "a shift count of 256", [ ShImm (Shl, Q, Reg rax, 256) ];
    "a jump to an undefined label", [ Jmp 7; Label 1; Ret ];
    "a label defined twice", [ Label 1; Ret; Label 1; Jmp 1 ];
    "[rip + sym] with a base", [ Mov (Q, Reg rax, Mem { (rip "x" 0) with base = rax }) ];
  ] in
  let kept = List.filter (fun (name, f) ->
      match assemble f with
      | _ -> printf "  accepted: %s\n" name; false
      | exception Failure m -> String.length m > 5 && String.sub m 0 5 = "x86: "
      | exception e -> printf "  %s: %s\n" name (Printexc.to_string e); false) bad in
  report (sprintf "%d invalid forms refused with Failure" (List.length bad)) (List.length kept = List.length bad) ""

(* ---- 3. an object file, linked and run ---- *)

let c_main = {|#include <stdio.h>
long c_global = 12345;
long c_twice(long x) { return 2 * x; }
extern long stn_test_add(long, long), stn_test_call(long), stn_test_got(void), stn_test_got_fn(long);
extern long stn_test_got_own(void), stn_test_ro(void), stn_test_ro2(void), stn_test_cmp(void);
extern long stn_test_ind(long, long, long), stn_test_count(void), stn_test_sum(long);
extern long stn_test_u32(void), stn_test_neg(void), stn_test_big(void), stn_test_zx(long), stn_test_far(long);
extern double stn_test_pi(void), stn_test_fadd(double, double), stn_test_half(long);
extern long stn_data_val, *stn_ptr;
#ifdef WITH_RO_TABLE
extern long (*const stn_ro_table[2])(long, long);
#endif
static int bad;
#define CHECK(e, v) do { long got = (long)(e), want = (long)(v); \
  if (got != want) { printf("FAIL %s: got %ld, want %ld\n", #e, got, want); bad = 1; } } while (0)
int main(void) {
  CHECK(stn_test_add(40, 2), 42);
  CHECK(stn_test_call(20), 41);
  CHECK(stn_test_got(), 12345);
  CHECK(stn_test_got_fn(21), 42);
  CHECK(stn_test_got_own(), 0x1122334455667788);
  CHECK(stn_test_ro(), 0x0123456789abcdef);
  CHECK(stn_test_ro2(), -77);
  CHECK(stn_test_cmp(), 1);
  CHECK(stn_test_ind(0, 50, 8), 42);
  CHECK(stn_test_ind(1, 50, 8), 58);
  CHECK(stn_test_ind(2, 50, 8), 100);
  CHECK(stn_test_count(), 0);
  CHECK(stn_test_count(), 1);
  CHECK(stn_test_count(), 2);
  CHECK(stn_test_sum(0), 0);
  CHECK(stn_test_sum(100), 5050);
  CHECK(stn_test_u32(), 4294967295);
  CHECK(stn_test_neg(), -2);
  CHECK(stn_test_big(), 0x123456789abcdef0);
  CHECK(stn_test_zx(0x7fffffffffffff80), 0x80);
  CHECK(stn_test_far(1), 111);
  CHECK(stn_test_far(0), 222);
  CHECK(stn_test_pi() == 3.25, 1);
  CHECK(stn_test_fadd(1.5, 2.25) == 3.75, 1);
  CHECK(stn_test_half(7) == 3.5, 1);
  CHECK(stn_data_val, 0x1122334455667788);
  CHECK(*stn_ptr, -77);
#ifdef WITH_RO_TABLE
  CHECK(stn_ro_table[0](40, 2), 42);
  CHECK(stn_ro_table[1](50, 8), 42);
#endif
  puts(bad ? "FAILED" : "ALL OK");
  return bad;
}
|}

(* puts functions and data one after the other and keeps their symbols and relocations *)
type builder = { buf : Buffer.t; sec : Elf.section; align : int; mutable syms : Elf.symbol list; mutable rels : (Elf.section * reloc) list }

let builder sec align = { buf = Buffer.create 256; sec; align; syms = []; rels = [] }

let place b ?(global = true) ?(func = false) name (bytes : Bytes.t) (rl : reloc list) =
  while Buffer.length b.buf mod b.align <> 0 do Buffer.add_char b.buf (if b.sec = Elf.Text then '\xCC' else '\000') done;
  let at = Buffer.length b.buf in
  Buffer.add_bytes b.buf bytes;
  b.syms <- { Elf.s_name = name; s_section = b.sec; s_offset = at; s_size = Bytes.length bytes; s_global = global; s_func = func } :: b.syms;
  b.rels <- List.rev_append (List.map (fun r -> b.sec, { r with r_offset = r.r_offset + at }) rl) b.rels

let fn b ?global name insns = let code, rl = assemble insns in place b ?global ~func:true name code rl
let quad v = let b = Bytes.create 8 in Bytes.set_int64_le b 0 v; b
let quads l = Bytes.concat Bytes.empty (List.map quad l)
let abs64 at sym addend = { r_offset = at; r_kind = R_ABS64; r_sym = sym; r_addend = addend }

let test_objects () : Elf.obj * Elf.obj =
  let t = builder Elf.Text 16 and ro = builder Elf.Rodata 8 and da = builder Elf.Data 8 in
  let ripm s d = Mem (rip s d) in
  fn t "stn_test_add" [ Lea (Q, rax, mk rdi rsi 1 0); Ret ];
  fn t ~global:false "local_sub" [ Mov (Q, Reg rax, Reg rdi); Alu (Sub, Q, Reg rax, Reg rsi); Ret ];
  fn t "stn_test_call" [ Push rbp; Call "c_twice"; Alu (Add, Q, Reg rax, Imm 1L); Pop rbp; Ret ];
  fn t "stn_test_got" [ MovGot (rax, "c_global"); Mov (Q, Reg rax, Mem (mb rax 0)); Ret ];
  fn t "stn_test_got_fn" [ MovGot (r11, "c_twice"); Push rbp; CallInd (Reg r11); Pop rbp; Ret ];
  fn t "stn_test_got_own" [ MovGot (r9, "stn_data_val"); Mov (Q, Reg rax, Mem (mb r9 0)); Ret ];
  fn t "stn_test_ro" [ Mov (Q, Reg rax, ripm "k_long" 0); Ret ];
  fn t "stn_test_ro2" [ Mov (Q, Reg rax, ripm "k_arr" 8); Ret ];
  (* immediates after the displacement: the addend has to count them *)
  fn t "stn_test_cmp" [ Alu (Cmp, L, ripm "k_int" 0, Imm 100000L); Setcc (E, Reg rax); Movzx (L, rax, B, Reg rax);
                        Alu (Cmp, B, ripm "k_int" 0, Imm 0xA0L); Setcc (E, Reg rcx); Movzx (L, rcx, B, Reg rcx);
                        Alu (And, L, Reg rax, Reg rcx);
                        Imul3 (L, rcx, ripm "k_int" 0, 3); Alu (Cmp, L, Reg rcx, Imm 300000L); Setcc (E, Reg rcx);
                        Movzx (L, rcx, B, Reg rcx); Alu (And, L, Reg rax, Reg rcx); Ret ];
  fn t "stn_test_ind" [ Mov (Q, Reg rax, Reg rdi); Mov (Q, Reg rdi, Reg rsi); Mov (Q, Reg rsi, Reg rdx);
                        Lea (Q, r11, rip "stn_table" 0); Push rbp; CallInd (Mem (mk r11 rax 8 0)); Pop rbp; Ret ];
  fn t "stn_test_count" [ Mov (L, Reg rax, Imm 1L); LockXadd (Q, rip "counter" 0, rax); Ret ];
  fn t "stn_test_sum" [ Alu (Xor, L, Reg rax, Reg rax); Test (Q, Reg rdi, Reg rdi); Jcc (E, 1); Align 16; Label 0;
                        Alu (Add, Q, Reg rax, Reg rdi); Alu (Sub, Q, Reg rdi, Imm 1L); Jcc (NE, 0); Label 1; Ret ];
  fn t "stn_test_u32" [ Mov (Q, Reg rax, Imm (-1L)); Mov (Q, Reg rax, Imm 0xFFFFFFFFL); Ret ];
  fn t "stn_test_neg" [ Mov (Q, Reg rax, Imm (-2L)); Ret ];
  fn t "stn_test_big" [ Mov (Q, Reg rax, Imm 0x123456789ABCDEF0L); Ret ];
  fn t "stn_test_zx" [ Mov (Q, Reg rax, Imm (-1L)); Movzx (Q, rax, B, Reg rdi); Ret ];
  (* long jumps, and relocations after them that have to move *)
  fn t "stn_test_far" ([ Test (Q, Reg rdi, Reg rdi); Jcc (E, 0); Jmp 1 ] @ List.init 200 (fun _ -> Ud2)
                       @ [ Label 1; Mov (L, Reg rax, ripm "k_111" 0); Ret; Label 0; Mov (L, Reg rax, ripm "k_111" 4); Ret ]);
  fn t "stn_test_pi" [ Fmov (FD, Reg (xmm 0), ripm "k_pi" 0); Ret ];
  fn t "stn_test_fadd" [ Fop (FAdd, FD, xmm 0, Reg (xmm 1)); Ret ];
  fn t "stn_test_half" [ Cvtsi2f (FD, Q, xmm 0, Reg rdi); Fop (FMul, FD, xmm 0, ripm "k_half" 0); Ret ];
  place ro ~global:false "k_long" (quad 0x0123456789ABCDEFL) [];
  place ro ~global:false "k_arr" (quads [ 5L; -77L ]) [];
  place ro ~global:false "k_int" (quad 100000L) [];
  place ro ~global:false "k_111" (quad 0x000000DE0000006FL) [];
  place ro ~global:false "k_pi" (quad (Int64.bits_of_float 3.25)) [];
  place ro ~global:false "k_half" (quad (Int64.bits_of_float 0.5)) [];
  place da "stn_data_val" (quad 0x1122334455667788L) [];
  place da "stn_table" (quads [ 0L; 0L; 0L ]) [ abs64 0 "local_sub" 0; abs64 8 "stn_test_add" 0; abs64 16 "c_twice" 0 ];
  place da "stn_ptr" (quad 0L) [ abs64 0 "k_arr" 8 ];
  let obj t ro da bss_size bss_syms =
    { Elf.text = Buffer.to_bytes t.buf; rodata = Buffer.to_bytes ro.buf; data = Buffer.to_bytes da.buf; bss_size;
      symbols = List.rev t.syms @ List.rev ro.syms @ List.rev da.syms @ bss_syms;
      relocs = List.rev t.rels @ List.rev ro.rels @ List.rev da.rels } in
  let first = obj t ro da 16 [ { Elf.s_name = "counter"; s_section = Elf.Bss; s_offset = 8; s_size = 8; s_global = false; s_func = false } ] in
  (* Addresses in .rodata make the linker patch read-only pages in a position-independent
     program, so they are in an object of their own, linked only where addresses are fixed. *)
  let t = builder Elf.Text 16 and ro = builder Elf.Rodata 8 and da = builder Elf.Data 8 in
  fn t ~global:false "local_sub2" [ Mov (Q, Reg rax, Reg rdi); Alu (Sub, Q, Reg rax, Reg rsi); Ret ];
  place ro "stn_ro_table" (quads [ 0L; 0L ]) [ abs64 0 "stn_test_add" 0; abs64 8 "local_sub2" 0 ];
  first, obj t ro da 0 []

let test_elf () =
  let o1, o2 = test_objects () in
  let f name = Filename.quote (in_dir name) in
  write (in_dir "t1.o") (Elf.write o1);
  write (in_dir "t2.o") (Elf.write o2);
  write (in_dir "main.c") c_main;
  let quiet name = let s = read (in_dir name) in if s <> "" then printf "  %s" s; s = "" in
  let has hay needle =
    let n = String.length needle in
    let rec go i = i + n <= String.length hay && (String.sub hay i n = needle || go (i + 1)) in
    go 0 in
  List.iter (fun o ->
      let ok = run "readelf -a -W %s > %s 2> %s" (f o) (f "readelf.out") (f "readelf.err") in
      let out = read (in_dir "readelf.out") in
      report (sprintf "readelf -a %s: nothing to complain about" o)
        (ok && quiet "readelf.err" && not (has out "Warning") && not (has out "<corrupt") && not (has out "bad symbol") && has out ".note.GNU-stack") "";
      report (sprintf "ld -r %s" o) (run "ld -r %s -o %s 2> %s" (f o) (f "r.o") (f "ld.err") && quiet "ld.err") "";
      report (sprintf "objdump -dr %s" o) (run "objdump -dr %s > %s 2> %s" (f o) (f "objdump.out") (f "objdump.err") && quiet "objdump.err") "") [ "t1.o"; "t2.o" ];
  let link name cc flags objs =
    let exe = "t_" ^ name in
    let linked = run "%s %s %s %s -o %s 2> %s" cc flags (f "main.c") (String.concat " " (List.map f objs)) (f exe) (f "link.err") && quiet "link.err" in
    let ran = linked && run "%s > %s 2>&1" (f exe) (f "run.out") in
    let out = if linked then (try read (in_dir "run.out") with Sys_error _ -> "") else "" in
    if linked && out <> "ALL OK\n" then print_string out;
    (* the stack must not have been made executable *)
    let stack = linked && run "readelf -lW %s | grep -q 'GNU_STACK.* RW  '" (f exe) in
    report (sprintf "%s %s: linked and run" cc flags) (ran && out = "ALL OK\n" && stack)
      (if not linked then "link failed" else if not stack then "executable stack" else "") in
  link "pie" "gcc" "-O1 -pie -fPIE" [ "t1.o" ];
  link "nopie" "gcc" "-O1 -no-pie -DWITH_RO_TABLE" [ "t1.o"; "t2.o" ];
  if run "echo 'int main(void){return 0;}' | gcc -static -x c - -o %s 2> /dev/null" (f "static_probe") then
    link "static" "gcc" "-O1 -static -DWITH_RO_TABLE" [ "t1.o"; "t2.o" ]
  else printf "%-56s skipped (no static libc)\n" "gcc -static";
  if run "command -v clang > /dev/null" then begin
    link "clang_pie" "clang" "-O1 -pie -fPIE" [ "t1.o" ];
    link "clang_nopie" "clang" "-O1 -no-pie -DWITH_RO_TABLE" [ "t1.o"; "t2.o" ]
  end;
  if run "command -v ld.lld > /dev/null" then link "lld" "clang" "-O1 -fuse-ld=lld -pie -fPIE" [ "t1.o" ]

(* ---- timing ---- *)

let bench () =
  let rs = Random.State.make [| 7 |] in
  let time name (count, unit_) f =
    Gc.full_major ();
    let a0 = Gc.allocated_bytes () and t0 = Sys.time () in
    let reps = ref 0 in
    while Sys.time () -. t0 < 0.5 do ignore (Sys.opaque_identity (f ())); incr reps done;
    let dt = (Sys.time () -. t0) /. float !reps and alloc = (Gc.allocated_bytes () -. a0) /. float !reps in
    printf "%-46s %8.2f ms  %6.1f ns/%s  %6.1f bytes allocated/%s\n%!" name (dt *. 1e3) (dt *. 1e9 /. float count) unit_ (alloc /. float count) unit_ in
  let n = 100_000 in
  let straight = List.init n (fun _ -> filler rs) in
  time "100k instructions, no jumps" (n, "insn") (fun () -> assemble straight);
  let mixed = random_fn rs n ~jumps:0.15 ~aligns:0.01 ~max_align:4 ~near:8 in
  let code, rl = assemble mixed in
  printf "  (%d instructions, %d bytes, %d relocations, %d jumps)\n" (List.length mixed) (Bytes.length code) (List.length rl) (List.length (List.filter is_jump mixed));
  time "100k instructions, 15% jumps to labels nearby" (List.length mixed, "insn") (fun () -> assemble mixed);
  let wild = random_fn rs n ~jumps:0.15 ~aligns:0.01 ~max_align:4 ~near:0 in
  time "100k instructions, 15% jumps to anywhere" (List.length wild, "insn") (fun () -> assemble wild);
  let small = List.init 2000 (fun _ -> random_fn rs 50 ~jumps:0.15 ~aligns:0.01 ~max_align:4 ~near:4) in
  time "2000 functions of 50 instructions" (List.fold_left (fun a f -> a + List.length f) 0 small, "insn") (fun () -> List.iter (fun f -> ignore (assemble f)) small);
  let ch = chain 40000 1 in
  time "a chain of 40k jumps that push each other" (List.length ch, "insn") (fun () -> assemble ch);
  (* an object of 8 MB of code, 20k functions, 200k relocations *)
  let symbols = List.init 20_000 (fun k ->
      { Elf.s_name = sprintf "stn_function_number_%d" k; s_section = Elf.Text; s_offset = k * 400; s_size = 400; s_global = k land 1 = 0; s_func = true }) in
  let relocs = List.init 200_000 (fun k ->
      Elf.Text, { r_offset = k * 40; r_kind = R_PLT32; r_sym = sprintf "stn_function_number_%d" (k * 7 mod 25_000); r_addend = -4 }) in
  let o = { Elf.text = Bytes.make (8 lsl 20) '\x90'; rodata = Bytes.make (1 lsl 20) 'x'; data = Bytes.make (1 lsl 16) 'y'; bss_size = 4096; symbols; relocs } in
  printf "  (object file: %d bytes)\n" (String.length (Elf.write o));
  time "Elf.write: 9 MB, 20k symbols, 200k relocations" (200_000, "reloc") (fun () -> Elf.write o)

let () =
  let keep = Sys.getenv_opt "STN_ASM_KEEP" <> None in
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "bench" then bench ()
  else begin
    test_forms ();
    test_fixed ();
    test_jumps ();
    test_refused ();
    test_elf ();
    if !failures = 0 then print_endline "all passed" else printf "%d checks FAILED\n" !failures
  end;
  if keep then printf "files kept in %s\n" dir else ignore (Sys.command ("rm -rf " ^ Filename.quote dir));
  exit (if !failures = 0 then 0 else 1)
