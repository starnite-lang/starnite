(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The verifier of the SSA form (section 11.7, pipeline step 1): what every pass may assume of
   a function and must leave true of it. Run after each pass when STN_NATIVE_VERIFY is set, as
   the tests of the backend do; a function that fails stops the compiler, naming the pass.

   - every register has one definition, and it is of the register's type;
   - a use is reached only through its definition: the definition is earlier in the same
     block, or in a block that dominates the use; what a phi takes from a predecessor is
     defined by the end of that predecessor;
   - a phi has one value for each predecessor of its block and for nothing else;
   - every jump goes to a block of the function that is not dead;
   - an instruction that makes two results is an overflow check or a call. *)

open Ir

exception Broken of string

let enabled = lazy (Sys.getenv_opt "STN_NATIVE_VERIFY" <> None)

let check (pass : string) (f : func) =
  let fail fmt = Printf.ksprintf (fun m -> raise (Broken (Printf.sprintf "%s, after %s: %s" f.name pass m))) fmt in
  compute_preds f;
  let cfg = Cfg.compute f in
  let n = f.vty.len in
  let defblk = Array.make n (-1) and defpos = Array.make n (-1) in
  let define v b pos =
    if v < 0 || v >= n then fail "v%d is not a register of the function" v;
    if defblk.(v) >= 0 then fail "v%d is defined twice" v;
    defblk.(v) <- b; defpos.(v) <- pos in
  let params = List.concat_map (function PVal (_, v) -> [ v ] | PGroup l -> List.map snd l | PByval (v, _, _) -> [ v ]) f.params in
  List.iter (fun v -> define v 0 (-2)) params;
  iter_blocks f (fun b ->
      List.iter (fun p ->
          define p.pdst b.bid (-1);
          if get f.vty p.pdst <> p.pty then fail "the phi v%d is not of its register's type" p.pdst) b.phis;
      List.iteri (fun k i ->
          if i.dst >= 0 then begin
            define i.dst b.bid k;
            if get f.vty i.dst <> i.ty then fail "v%d is not of its instruction's type" i.dst
          end;
          if i.dst2 >= 0 then begin
            (match i.op with Ovf _ | Call _ -> () | _ -> fail "v%d is a second result of an instruction that makes one" i.dst2);
            define i.dst2 b.bid k
          end) b.body);
  let target b t =
    if t < 0 || t >= f.nblocks then fail "b%d jumps to b%d, which is not a block" b t;
    if f.blocks.(t).dead then fail "b%d jumps to b%d, which is dead" b t in
  (* a use at position pos of block b (a block's end is past all its instructions) *)
  let use b pos (o : operand) =
    match o with
    | V v ->
        if v < 0 || v >= n then fail "b%d uses v%d, which is not a register" b v;
        (* a register nothing defines holds anything at all: what is left of a variable read before it is written *)
        if defblk.(v) >= 0 then begin
          let d = defblk.(v) in
          if d = b then (if defpos.(v) >= pos then fail "b%d uses v%d before its definition" b v)
          else if not (Cfg.dominates cfg d b) then fail "b%d uses v%d, whose definition in b%d does not dominate it" b v d
        end
    | A (s, _) -> if s < 0 || s >= f.slots.len then fail "b%d uses slot%d, which is not a slot" b s
    | _ -> () in
  iter_blocks f (fun b ->
      List.iter (fun p ->
          let from = List.sort compare (List.map fst p.pargs) in
          if from <> List.sort_uniq compare b.preds then fail "the phi v%d of b%d does not have one value for each predecessor" p.pdst b.bid;
          List.iter (fun (pr, o) -> use pr max_int o) p.pargs) b.phis;
      List.iteri (fun k i -> List.iter (use b.bid k) (op_operands i.op)) b.body;
      List.iter (use b.bid max_int) (term_operands b.term);
      List.iter (target b.bid) (succs b.term))

let run pass f = if Lazy.force enabled then check pass f
