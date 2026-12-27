(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Inlining (section 11.7): the body of a small function in place of a call of it. The runtime's
   header is made of small functions (a count raised, a bound checked, the length of a string),
   and cgen writes each function of the program to be inlined into its entry, so most of what
   the other passes can do starts here. Functions are taken callees first, so a body that is
   copied has already had its own calls inlined. *)

open Ir

(* whether every use of the register is a load in the entry block, before anything is written:
   a struct argument read that way can be read from the caller's own copy *)
let reads_only_at_entry (callee : func) (v : int) : bool =
  let total = ref 0 in
  let use = function V x when x = v -> incr total | _ -> () in
  iter_blocks callee (fun b ->
      List.iter (fun p -> List.iter (fun (_, o) -> use o) p.pargs) b.phis;
      List.iter (fun i -> List.iter use (op_operands i.op)) b.body;
      List.iter use (term_operands b.term));
  let entry = ref 0 in
  let rec scan = function
    | { op = Load (V x, _) } :: rest when x = v -> incr entry; scan rest
    | i :: rest when pure i.op && not (List.mem (V v) (op_operands i.op)) -> scan rest
    | _ -> () in
  scan callee.blocks.(0).body;
  !total = !entry

(* puts the callee's body where the call is: b's instructions are those before the call, the call
   and those after it. Answers the block the instructions after the call now live in. *)
let inline_call (caller : func) (b : block) (before : instr list) (call_i : instr) (c : call) (after : instr list) (callee : func) : block =
  compute_preds callee;
  let vmap = Array.make callee.vty.len (-1) in
  let pmap : operand option array = Array.make callee.vty.len None in
  let slot_base = caller.slots.len in
  for s = 0 to callee.slots.len - 1 do push caller.slots (get callee.slots s) done;
  let bmap = Array.make callee.nblocks (-1) in
  iter_blocks callee (fun cb -> bmap.(cb.bid) <- (new_block caller).bid);
  let cont = new_block caller in
  let mv x = (if vmap.(x) < 0 then vmap.(x) <- fresh caller (get callee.vty x)); vmap.(x) in
  let mo = function
    | V x -> (match pmap.(x) with Some o -> o | None -> V (mv x))
    | A (s, o) -> A (s + slot_base, o)
    | o -> o in
  let pre = ref [] in
  List.iter2 (fun p a ->
      match p, a with
      | PVal (_, v), AVal (_, o) -> pmap.(v) <- Some o
      | PGroup ps, AGroup xs -> List.iter2 (fun (_, v) (_, o) -> pmap.(v) <- Some o) ps xs
      | PByval (v, size, align), AByval (addr, _, _) ->
          if reads_only_at_entry callee v then pmap.(v) <- Some addr
          else begin
            let s = new_slot caller size align in
            pre := { op = Memcpy (A (s, 0), addr, size); dst = -1; dst2 = -1; ty = I64 } :: !pre;
            pmap.(v) <- Some (A (s, 0))
          end
      | _ -> failwith "inline: an argument that does not fit its parameter") callee.params c.args;
  let rets = ref [] in
  iter_blocks callee (fun cb ->
      let nb = caller.blocks.(bmap.(cb.bid)) in
      nb.phis <- List.map (fun p -> { pdst = mv p.pdst; pty = p.pty; pargs = List.map (fun (pr, o) -> (bmap.(pr), mo o)) p.pargs }) cb.phis;
      nb.body <- List.map (fun i ->
          { op = map_op mo i.op; dst = (if i.dst >= 0 then mv i.dst else -1); dst2 = (if i.dst2 >= 0 then mv i.dst2 else -1); ty = i.ty }) cb.body;
      nb.term <- (match cb.term with
          | Jmp x -> Jmp bmap.(x)
          | Br (cnd, x, y, h) -> Br (mo cnd, bmap.(x), bmap.(y), h)
          | Switch (cnd, cases, d) -> Switch (mo cnd, List.map (fun (k, x) -> (k, bmap.(x))) cases, bmap.(d))
          | Ret l -> rets := (nb.bid, List.map (fun (_, o) -> mo o) l) :: !rets; Jmp cont.bid
          | Unreachable -> Unreachable));
  let dsts = List.filteri (fun k _ -> k < List.length c.rets) [ call_i.dst; call_i.dst2 ] in
  let results =
    match !rets with
    | [] -> []
    | [ (_, vals) ] -> List.concat (List.mapi (fun k d -> if d >= 0 then [ { op = Mov (List.nth vals k); dst = d; dst2 = -1; ty = List.nth c.rets k } ] else []) dsts)
    | many ->
        cont.phis <- List.concat (List.mapi (fun k d ->
            if d >= 0 then [ { pdst = d; pty = List.nth c.rets k; pargs = List.map (fun (bid, vals) -> (bid, List.nth vals k)) many } ] else []) dsts);
        [] in
  cont.body <- results @ after;
  cont.term <- b.term;
  Opt.retarget_phis caller cont ~from:b.bid ~to_:cont.bid;
  b.body <- before @ List.rev !pre;
  b.term <- Jmp bmap.(0);
  cont

(* Inlines into f the calls that [pick] takes; says whether there were any. The bodies that are
   put in are not looked through again. *)
let run (f : func) (pick : string -> func option) : bool =
  let any = ref false in
  let work = ref [] in
  iter_blocks f (fun b -> work := b :: !work);
  let budget = ref 40000 in
  while !work <> [] do
    match !work with
    | b :: rest ->
        work := rest;
        let rec scan before = function
          | [] -> ()
          | ({ op = Call ({ callee = Direct name } as c) } as i) :: after when !budget > 0 -> (
              match pick name with
              | Some callee ->
                  budget := !budget - Opt.size callee;
                  let cont = inline_call f b (List.rev before) i c after callee in
                  any := true;
                  work := cont :: !work
              | None -> scan (i :: before) after)
          | i :: after -> scan (i :: before) after in
        scan [] b.body
    | [] -> ()
  done;
  if !any then compute_preds f;
  !any
