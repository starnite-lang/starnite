(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The order of the passes over a program (section 11.7, pipeline step 2). *)

open Ir

let callees (f : func) : string list =
  let l = ref [] in
  iter_blocks f (fun b -> List.iter (fun i -> match i.op with Call { callee = Direct n } -> l := n :: !l | _ -> ()) b.body);
  !l

(* Every function optimized, callees before their callers, and the functions still needed
   afterwards, in their first order. *)
let optimize ~(inline : bool) (funcs : func list) (data_refs : string list) : func list =
  let by_name = Hashtbl.create 256 in
  List.iter (fun f -> Hashtbl.replace by_name f.name f) funcs;
  let state = Hashtbl.create 256 in      (* 1 while its callees are being done, 2 when it is done *)
  let sizes = Hashtbl.create 256 in
  let rec visit (f : func) =
    if not (Hashtbl.mem state f.name) then begin
      Hashtbl.replace state f.name 1;
      Ssa.run f;
      Opt.simplify f;
      if inline then begin
        let pick name =
          match Hashtbl.find_opt by_name name with
          | Some g when Hashtbl.find_opt state name = Some 2 && not g.noinline && not g.variadic ->
              let size = Hashtbl.find sizes name in
              if g.always_inline || size <= (if g.inline_hint then 60 else 25) then Some g else None
          | _ -> None in
        (* Inlining shows what a call through a pointer calls, when the pointer came out of a
           struct the caller had just filled in, and that call can then be inlined in its turn. *)
        let again = ref true and turns = ref 0 in
        while !again && !turns < 3 do
          incr turns;
          List.iter (fun n -> match Hashtbl.find_opt by_name n with Some g -> visit g | None -> ()) (callees f);
          let inlined = Inline.run f pick in
          if inlined then begin
            Ssa.run f;
            Opt.simplify f
          end;
          let numbered = Gvn.run f in
          if numbered then Opt.simplify f;
          again := inlined || numbered
        done;
        let rounds = ref 0 in
        while !rounds < 3 && Range.run f do incr rounds; Opt.simplify f done
      end;
      let rounds = ref 0 in
      while !rounds < 4 && Opt.ifconv f do incr rounds; Opt.simplify f done;
      Hashtbl.replace sizes f.name (Opt.size f);
      Hashtbl.replace state f.name 2
    end in
  List.iter visit funcs;
  (* what is still reached from main and from the data *)
  let needed = Hashtbl.create 256 in
  let rec need name =
    if not (Hashtbl.mem needed name) then begin
      Hashtbl.replace needed name ();
      match Hashtbl.find_opt by_name name with
      | Some f ->
          let sym = function G (s, _) -> need s | _ -> () in
          iter_blocks f (fun b ->
              List.iter (fun p -> List.iter (fun (_, o) -> sym o) p.pargs) b.phis;
              List.iter (fun i ->
                  (match i.op with Call { callee = Direct n } -> need n | _ -> ());
                  List.iter sym (op_operands i.op)) b.body;
              List.iter sym (term_operands b.term))
      | None -> ()
    end in
  List.iter (fun f -> if not f.static then need f.name) funcs;
  List.iter need data_refs;
  List.filter (fun f -> Hashtbl.mem needed f.name) funcs
