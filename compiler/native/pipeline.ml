(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The order of the passes over a program (section 11.7, pipeline step 2). *)

open Ir

let callees (f : func) : string list =
  let l = ref [] in
  iter_blocks f (fun b -> List.iter (fun i -> match i.op with Call { callee = Direct n } -> l := n :: !l | _ -> ()) b.body);
  !l

(* A function only this program calls, whose every call passes the same constant for a
   parameter, is compiled for that constant: a loop bound that the program fixed in one place is
   then a number where the loop is. Done once the callers are in their final form, and twice
   over, since a function so fixed may pass the constant on. *)
let specialize (funcs : func list) (data_refs : string list) =
  for _ = 1 to 2 do
    let taken = Hashtbl.create 64 in
    List.iter (fun s -> Hashtbl.replace taken s ()) data_refs;
    let sites : (string, arg list list) Hashtbl.t = Hashtbl.create 64 in
    let sym = function G (s, _) -> Hashtbl.replace taken s () | _ -> () in
    List.iter (fun f ->
        iter_blocks f (fun b ->
            List.iter (fun p -> List.iter (fun (_, o) -> sym o) p.pargs) b.phis;
            List.iter (fun i ->
                (match i.op with
                 | Call { callee = Direct n; args } -> Hashtbl.replace sites n (args :: (try Hashtbl.find sites n with Not_found -> []))
                 | _ -> ());
                List.iter sym (op_operands i.op)) b.body;
            List.iter sym (term_operands b.term))) funcs;
    List.iter (fun f ->
        if f.static && not f.variadic && not (Hashtbl.mem taken f.name) then
          match Hashtbl.find_opt sites f.name with
          | Some (first :: rest) when List.length first = List.length f.params ->
              let subst = Hashtbl.create 4 in
              List.iteri (fun k p ->
                  match p, List.nth first k with
                  | PVal (_, v), AVal (_, ((C _ | F _) as c)) when List.for_all (fun args -> List.length args = List.length first && List.nth args k = List.nth first k) rest ->
                      Hashtbl.replace subst v c
                  | _ -> ()) f.params;
              (* only parameters that are still read: a second turn must find nothing new to do *)
              let used = ref false in
              let g = function V x when Hashtbl.mem subst x -> used := true; Hashtbl.find subst x | o -> o in
              if Hashtbl.length subst > 0 then begin
                iter_blocks f (fun b ->
                    List.iter (fun p -> p.pargs <- List.map (fun (pr, o) -> (pr, g o)) p.pargs) b.phis;
                    List.iter (fun i -> i.op <- map_op g i.op) b.body;
                    b.term <- map_term g b.term);
                if !used then begin
                  (Opt.simplify f; Verify.run "simplify" f);
                  if Gvn.run f then (Opt.simplify f; Verify.run "simplify" f);
                  let rounds = ref 0 in
                  while !rounds < 3 && (let r = Range.run f in Verify.run "ranges" f; r) do incr rounds; (Opt.simplify f; Verify.run "simplify" f) done;
                  let rounds = ref 0 in
                  while !rounds < 4 && (let r = Opt.ifconv f in Verify.run "if conversion" f; r) do incr rounds; (Opt.simplify f; Verify.run "simplify" f) done
                end
              end
          | _ -> ()) funcs
  done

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
      Ssa.run f; Verify.run "ssa" f;
      (Opt.simplify f; Verify.run "simplify" f);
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
          Verify.run "inline" f;
          if inlined then begin
            Ssa.run f; Verify.run "ssa" f;
            (Opt.simplify f; Verify.run "simplify" f)
          end;
          let numbered = Gvn.run f in
          Verify.run "value numbering" f;
          if numbered then (Opt.simplify f; Verify.run "simplify" f);
          again := inlined || numbered
        done;
        let rounds = ref 0 in
        while !rounds < 3 && (let r = Range.run f in Verify.run "ranges" f; r) do incr rounds; (Opt.simplify f; Verify.run "simplify" f) done
      end;
      let rounds = ref 0 in
      while !rounds < 4 && (let r = Opt.ifconv f in Verify.run "if conversion" f; r) do incr rounds; (Opt.simplify f; Verify.run "simplify" f) done;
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
  let kept = List.filter (fun f -> Hashtbl.mem needed f.name) funcs in
  if inline then specialize kept data_refs;
  kept
