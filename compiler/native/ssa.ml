(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Stack slots into registers (section 11.7: SSA form, and scalar replacement of aggregates).

   A slot whose address is only ever the place of a load or a store never needs to be memory.
   Each run of its bytes that is always read and written whole becomes a variable, and the
   variables become registers with phis where paths meet (semi-pruned SSA: a phi only for a
   variable some block reads before writing). A struct held in a slot comes apart this way,
   one variable a field, because the lowering copies structs a scalar at a time. Runs of bytes
   that are read in overlapping pieces stay in the slot. Run again after inlining, it does the
   same for the slots the inlined code brought. *)

open Ir

type var = { vslot : int; voff : int; vsize : int; mutable vt : ty; mutable global : bool; mutable defs : int list }

let run (f : func) =
  compute_preds f;
  let nslots = f.slots.len in
  if nslots > 0 then begin
    let escaped = Array.make nslots false in
    let parts : (int * int * int, var) Hashtbl.t = Hashtbl.create 64 in
    let by_slot = Array.make nslots [] in
    let esc = function A (s, _) -> escaped.(s) <- true | _ -> () in
    let note s off ty =
      let key = (s, off, size_of ty) in
      if not (Hashtbl.mem parts key) then begin
        let v = { vslot = s; voff = off; vsize = size_of ty; vt = ty; global = false; defs = [] } in
        Hashtbl.replace parts key v;
        by_slot.(s) <- v :: by_slot.(s)
      end in
    iter_blocks f (fun b ->
        List.iter (fun p -> List.iter (fun (_, o) -> esc o) p.pargs) b.phis;
        List.iter (fun i ->
            match i.op with
            | Load (A (s, o), off) -> note s (o + off) i.ty
            | Store (t, A (s, o), off, v) -> note s (o + off) t; esc v
            | op -> List.iter esc (op_operands op)) b.body;
        List.iter esc (term_operands b.term));
    (* the variables: runs of bytes of a slot that never escapes, each read and written whole *)
    let vars = ref [] and nvars = ref 0 in
    let index : (int * int * int, int) Hashtbl.t = Hashtbl.create 64 in
    let whole = Array.make nslots true in
    for s = 0 to nslots - 1 do
      if escaped.(s) then whole.(s) <- false
      else begin
        let l = List.sort (fun a b -> compare (a.voff, a.vsize) (b.voff, b.vsize)) by_slot.(s) in
        let arr = Array.of_list l in
        let n = Array.length arr in
        let bad = Array.make n false in
        (* sorted by offset: a run overlaps a later one exactly while the later one starts inside it *)
        for i = 0 to n - 1 do
          let j = ref (i + 1) in
          while !j < n && arr.(!j).voff < arr.(i).voff + arr.(i).vsize do
            bad.(i) <- true; bad.(!j) <- true; incr j
          done
        done;
        Array.iteri (fun i v ->
            if bad.(i) then whole.(s) <- false
            else begin
              Hashtbl.replace index (v.vslot, v.voff, v.vsize) !nvars;
              vars := v :: !vars;
              incr nvars
            end) arr
      end
    done;
    let vars = Array.of_list (List.rev !vars) in
    let nvars = !nvars in
    if nvars > 0 then begin
      let var_of s off ty = Hashtbl.find_opt index (s, off, size_of ty) in
      (* where each is written, and whether any block reads it before writing it *)
      let stamp = Array.make nvars (-1) in
      iter_blocks f (fun b ->
          List.iter (fun i ->
              match i.op with
              | Load (A (s, o), off) -> (
                  match var_of s (o + off) i.ty with
                  | Some x -> if stamp.(x) <> b.bid then vars.(x).global <- true
                  | None -> ())
              | Store (t, A (s, o), off, _) -> (
                  match var_of s (o + off) t with
                  | Some x -> if stamp.(x) <> b.bid then begin stamp.(x) <- b.bid; vars.(x).defs <- b.bid :: vars.(x).defs end
                  | None -> ())
              | _ -> ()) b.body);
      let cfg = Cfg.compute f in
      let df = Cfg.frontiers f cfg in
      let new_phis : (int * phi) list array = Array.make f.nblocks [] in
      let has = Array.make f.nblocks (-1) in
      Array.iteri (fun x v ->
          if v.global then begin
            let work = ref v.defs in
            let queued = Hashtbl.create 8 in
            List.iter (fun b -> Hashtbl.replace queued b ()) v.defs;
            while !work <> [] do
              match !work with
              | b :: rest ->
                  work := rest;
                  if cfg.Cfg.num.(b) >= 0 then
                    List.iter (fun d ->
                        if has.(d) <> x then begin
                          has.(d) <- x;
                          new_phis.(d) <- (x, { pdst = fresh f v.vt; pty = v.vt; pargs = [] }) :: new_phis.(d);
                          if not (Hashtbl.mem queued d) then begin Hashtbl.replace queued d (); work := d :: !work end
                        end) df.(b)
              | [] -> ()
            done
          end) vars;
      (* rename, walking the dominator tree *)
      let undef t = if is_float t then F 0.0 else C 0L in
      let cur = Array.map (fun v -> undef v.vt) vars in
      let subst : operand option array ref = ref (Array.make f.vty.len None) in
      let set_subst d o =
        if d >= Array.length !subst then begin
          let a = Array.make (max (d + 1) (2 * Array.length !subst)) None in
          Array.blit !subst 0 a 0 (Array.length !subst);
          subst := a
        end;
        !subst.(d) <- Some o in
      let operand_ty store_ty = function
        | V n -> get f.vty n
        | C _ -> store_ty
        | F _ -> if size_of store_ty = 4 then F32 else F64
        | G _ | A _ -> I64 in
      let visit b saved =
        let blk = f.blocks.(b) in
        List.iter (fun (x, p) -> saved := (x, cur.(x)) :: !saved; cur.(x) <- V p.pdst) new_phis.(b);
        blk.body <- List.filter (fun i ->
            match i.op with
            | Load (A (s, o), off) -> (
                match var_of s (o + off) i.ty with
                | Some x ->
                    let v = cur.(x) and vt = vars.(x).vt in
                    if vt = i.ty then begin set_subst i.dst v; false end
                    else begin
                      (match Fold.conv Bits vt i.ty v with
                       | Some c -> set_subst i.dst c; i.op <- Nop
                       | None -> i.op <- Conv (Bits, vt, v));
                      i.op <> Nop
                    end
                | None -> true)
            | Store (t, A (s, o), off, v) -> (
                match var_of s (o + off) t with
                | Some x ->
                    let vt = vars.(x).vt in
                    let ot = operand_ty t v in
                    saved := (x, cur.(x)) :: !saved;
                    let conv c =
                      match Fold.conv c ot vt v with
                      | Some k -> cur.(x) <- k; false
                      | None ->
                          let d = fresh f vt in
                          i.op <- Conv (c, ot, v);
                          i.dst <- d;
                          cur.(x) <- V d;
                          true in
                    (* the instruction turns into the conversion: it is a new record, since its type differs *)
                    if ot = vt then begin cur.(x) <- v; false end
                    else if size_of ot > size_of vt then conv Trunc
                    else if size_of ot = size_of vt then conv Bits
                    else conv Zext
                | None -> true)
            | _ -> true) blk.body;
        List.iter (fun s -> List.iter (fun (x, p) -> p.pargs <- (b, cur.(x)) :: p.pargs) new_phis.(s)) (succs blk.term) in
      (* a store that became a conversion keeps its record but needs the conversion's type: rebuild those *)
      let fix_types () =
        iter_blocks f (fun b ->
            b.body <- List.map (fun i ->
                match i.op with
                | Conv _ when i.dst >= 0 && get f.vty i.dst <> i.ty -> { i with ty = get f.vty i.dst }
                | _ -> i) b.body) in
      let stack = ref [ `Enter 0 ] in
      while !stack <> [] do
        match !stack with
        | `Enter b :: rest ->
            let saved = ref [] in
            visit b saved;
            stack := List.fold_left (fun acc c -> `Enter c :: acc) (`Leave !saved :: rest) cfg.Cfg.children.(b)
        | `Leave saved :: rest ->
            List.iter (fun (x, o) -> cur.(x) <- o) saved;
            stack := rest
        | [] -> ()
      done;
      fix_types ();
      let rec resolve o =
        match o with
        | V n when n < Array.length !subst -> (match !subst.(n) with Some o' -> let r = resolve o' in !subst.(n) <- Some r; r | None -> o)
        | o -> o in
      iter_blocks f (fun b ->
          b.phis <- List.map snd new_phis.(b.bid) @ b.phis;
          List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> (pr, resolve o)) p.pargs) b.phis;
          List.iter (fun i -> i.op <- map_op resolve i.op) b.body;
          b.term <- map_term resolve b.term);
      for s = 0 to nslots - 1 do
        if whole.(s) then f.slots.arr.(s) <- { ssize = 0; salign = 1 }
      done
    end
  end
