(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Machine code before its registers are chosen: x86-64 instructions over virtual registers. *)

open X86

(* An instruction with what it reads and writes beyond its own operands (a call's argument and
   clobbered registers, a return's result registers), how often it is expected to run, and whether it
   must stay even when it turns out to move a register to itself (a 32-bit move that is there
   to clear the upper half). *)
type mi = { mutable ins : insn; xuse : int list; xdef : int list; freq : float; keep : bool }

(* Bases that stand for places in the frame until the frame is laid out. *)
let slot_base s = -100 - s           (* a stack slot of the function *)
let incoming_base = -2               (* the arguments the caller left on the stack *)
let is_slot_base b = b <= -100
let slot_of_base b = -100 - b

let no_mem = { base = -1; index = -1; scale = 1; disp = 0; sym = None }

let mem_regs m = (if m.base >= 0 then [ m.base ] else []) @ (if m.index >= 0 then [ m.index ] else [])
let opnd_uses = function Reg r -> [ r ] | Mem m -> mem_regs m | Imm _ -> []

(* the registers an instruction reads and those it writes *)
let du (i : insn) : int list * int list =
  match i with
  | Mov (_, Reg d, s) -> (opnd_uses s, [ d ])
  | Mov (_, d, s) -> (opnd_uses d @ opnd_uses s, [])
  | Movzx (_, d, _, s) | Movsx (_, d, _, s) -> (opnd_uses s, [ d ])
  | Lea (_, d, m) -> (mem_regs m, [ d ])
  | Alu (Cmp, _, a, b) -> (opnd_uses a @ opnd_uses b, [])
  | Alu (Xor, _, Reg d, Reg s) when d = s -> ([], [ d ])
  | Alu (_, _, Reg d, s) -> (d :: opnd_uses s, [ d ])
  | Alu (_, _, d, s) -> (opnd_uses d @ opnd_uses s, [])
  | Test (_, a, b) -> (opnd_uses a @ opnd_uses b, [])
  | Imul (_, d, s) -> (d :: opnd_uses s, [ d ])
  | Imul3 (_, d, s, _) -> (opnd_uses s, [ d ])
  | Mul1 (_, s) | Imul1 (_, s) -> (rax :: opnd_uses s, [ rax; rdx ])
  | Div (_, s) | Idiv (_, s) -> (rax :: rdx :: opnd_uses s, [ rax; rdx ])
  | Cwd _ -> ([ rax ], [ rdx ])
  | Neg (_, Reg d) | Not (_, Reg d) | ShImm (_, _, Reg d, _) -> ([ d ], [ d ])
  | Neg (_, o) | Not (_, o) | ShImm (_, _, o, _) -> (opnd_uses o, [])
  | Sh (_, _, Reg d) -> ([ d; rcx ], [ d ])
  | Sh (_, _, o) -> (rcx :: opnd_uses o, [])
  | Setcc (_, Reg d) -> ([], [ d ])
  | Setcc (_, o) -> (opnd_uses o, [])
  | Cmov (_, _, d, s) -> (d :: opnd_uses s, [ d ])
  | Bsr (_, d, s) | Bsf (_, d, s) | Popcnt (_, d, s) -> (opnd_uses s, [ d ])
  | LockXadd (_, m, r) -> (r :: mem_regs m, [ r ])
  | Jmp _ | Jcc _ | Label _ | Align _ | Ud2 | Call _ | Ret -> ([], [])
  | JmpInd o | CallInd o -> (opnd_uses o, [])
  | Push r -> ([ r ], [])
  | Pop r -> ([], [ r ])
  | MovGot (d, _) -> ([], [ d ])
  | Fmov (_, Reg d, s) -> (opnd_uses s, [ d ])
  | Fmov (_, d, s) -> (opnd_uses d @ opnd_uses s, [])
  | Fop (FSqrt, _, d, s) -> (opnd_uses s, [ d ])
  | Fop (_, _, d, s) -> (d :: opnd_uses s, [ d ])
  | Fcmp (_, a, s) -> (a :: opnd_uses s, [])
  | Cvtsi2f (_, _, d, s) | Cvttf2si (_, _, d, s) | Cvtf2f (_, d, s) -> (opnd_uses s, [ d ])
  | MovXG (_, d, s) | MovGX (_, d, s) -> ([ s ], [ d ])
  | Fxor (_, d, Reg s) when d = s -> ([], [ d ])
  | Fxor (_, d, s) | Fand (_, d, s) -> (d :: opnd_uses s, [ d ])
  | Vmov (Reg d, s) -> (opnd_uses s, [ d ])
  | Vmov (d, s) -> (opnd_uses d @ opnd_uses s, [])
  | Vop (_, d, s) -> (d :: opnd_uses s, [ d ])
  | Pshufd (d, s, _) -> (opnd_uses s, [ d ])
  | Pmovmskb (d, s) -> ([ s ], [ d ])
  | RepMovsb -> ([ rdi; rsi; rcx ], [ rdi; rsi; rcx ])
  | RepStosb -> ([ rdi; rcx; rax ], [ rdi; rcx ])

let map_mem g m = { m with base = (if m.base >= 0 then g m.base else m.base); index = (if m.index >= 0 then g m.index else m.index) }
let map_opnd g = function Reg r -> Reg (g r) | Mem m -> Mem (map_mem g m) | o -> o

(* every register of an instruction through g *)
let map_regs (g : int -> int) (i : insn) : insn =
  let o = map_opnd g in
  match i with
  | Mov (s, a, b) -> Mov (s, o a, o b)
  | Movzx (s, d, t, a) -> Movzx (s, g d, t, o a)
  | Movsx (s, d, t, a) -> Movsx (s, g d, t, o a)
  | Lea (s, d, m) -> Lea (s, g d, map_mem g m)
  | Alu (k, s, a, b) -> Alu (k, s, o a, o b)
  | Test (s, a, b) -> Test (s, o a, o b)
  | Imul (s, d, a) -> Imul (s, g d, o a)
  | Imul3 (s, d, a, k) -> Imul3 (s, g d, o a, k)
  | Mul1 (s, a) -> Mul1 (s, o a)
  | Imul1 (s, a) -> Imul1 (s, o a)
  | Div (s, a) -> Div (s, o a)
  | Idiv (s, a) -> Idiv (s, o a)
  | Neg (s, a) -> Neg (s, o a)
  | Not (s, a) -> Not (s, o a)
  | Sh (k, s, a) -> Sh (k, s, o a)
  | ShImm (k, s, a, n) -> ShImm (k, s, o a, n)
  | Setcc (c, a) -> Setcc (c, o a)
  | Cmov (c, s, d, a) -> Cmov (c, s, g d, o a)
  | Bsr (s, d, a) -> Bsr (s, g d, o a)
  | Bsf (s, d, a) -> Bsf (s, g d, o a)
  | Popcnt (s, d, a) -> Popcnt (s, g d, o a)
  | LockXadd (s, m, r) -> LockXadd (s, map_mem g m, g r)
  | JmpInd a -> JmpInd (o a)
  | CallInd a -> CallInd (o a)
  | Push r -> Push (g r)
  | Pop r -> Pop (g r)
  | MovGot (d, s) -> MovGot (g d, s)
  | Fmov (z, a, b) -> Fmov (z, o a, o b)
  | Fop (k, z, d, a) -> Fop (k, z, g d, o a)
  | Fcmp (z, d, a) -> Fcmp (z, g d, o a)
  | Cvtsi2f (z, s, d, a) -> Cvtsi2f (z, s, g d, o a)
  | Cvttf2si (z, s, d, a) -> Cvttf2si (z, s, g d, o a)
  | Cvtf2f (z, d, a) -> Cvtf2f (z, g d, o a)
  | MovXG (s, d, r) -> MovXG (s, g d, g r)
  | MovGX (s, d, r) -> MovGX (s, g d, g r)
  | Fxor (z, d, a) -> Fxor (z, g d, o a)
  | Fand (z, d, a) -> Fand (z, g d, o a)
  | Vmov (a, b) -> Vmov (o a, o b)
  | Vop (k, d, a) -> Vop (k, g d, o a)
  | Pshufd (d, a, k) -> Pshufd (g d, o a, k)
  | Pmovmskb (d, s) -> Pmovmskb (g d, g s)
  | Jmp _ | Jcc _ | Label _ | Align _ | Ud2 | Call _ | Ret | Cwd _ | RepMovsb | RepStosb -> i

(* whether removing an instruction whose results nobody reads changes nothing else *)
let removable (i : insn) : bool =
  match i with
  | Mov (_, Reg _, _) | Movzx _ | Movsx _ | Lea _ | Imul3 _ | Setcc (_, Reg _) | Bsr _ | Bsf _ | Popcnt _ | MovGot _
  | Fmov (_, Reg _, _) | Cvtsi2f _ | Cvttf2si _ | Cvtf2f _ | MovXG _ | MovGX _ -> true
  | Alu ((Add | Sub | And | Or | Xor), _, Reg _, _) | Imul _ | Neg (_, Reg _) | Not (_, Reg _) | ShImm (_, _, Reg _, _)
  | Fop _ | Fxor _ | Fand _ | Cmov _ | Vmov (Reg _, _) | Vop _ | Pshufd _ | Pmovmskb _ -> true
  | _ -> false

let caller_saved = [ rax; rcx; rdx; rsi; rdi; r8; r9; r10; r11 ] @ List.init 16 xmm
let callee_saved = [ rbx; r12; r13; r14; r15; rbp ]
let int_arg_regs = [| rdi; rsi; rdx; rcx; r8; r9 |]

(* where the System V rules put each argument: a register, or an offset in the argument area *)
type shape = SVal of bool | SGroup of bool list | SByval of int * int    (* float?; size, alignment *)
type loc = LReg of int | LStack of int

(* the places of each argument, the bytes of stack the call needs, and how many vector registers it uses *)
let assign (shapes : shape list) : loc list list * int * int =
  let nint = ref 0 and nsse = ref 0 and off = ref 0 in
  let stack () = let o = !off in off := o + 8; LStack o in
  let one fl =
    if fl then (if !nsse < 8 then begin incr nsse; LReg (xmm (!nsse - 1)) end else stack ())
    else if !nint < 6 then begin incr nint; LReg int_arg_regs.(!nint - 1) end
    else stack () in
  let locs =
    List.map (function
        | SVal fl -> [ one fl ]
        | SGroup l ->
            let ni = List.length (List.filter not l) and ns = List.length (List.filter (fun x -> x) l) in
            if !nint + ni <= 6 && !nsse + ns <= 8 then List.map one l else List.map (fun _ -> stack ()) l
        | SByval (size, align) ->
            let a = if align >= 16 then 16 else 8 in
            off := (!off + a - 1) / a * a;
            let o = !off in
            off := o + ((size + 7) / 8 * 8);
            [ LStack o ]) shapes in
  (locs, (!off + 15) / 16 * 16, !nsse)
