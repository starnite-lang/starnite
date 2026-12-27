(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The capability summary of a version of a package (section 3.8.4): what each exported function
   can do beyond computing, the trusted functions of the package, and the foreign libraries it
   links. A function that does nothing of the kind is left out, so the summary of a pure
   package is empty.

   The effects recorded are the ones that give authority: `io` and its sub-effects, and from
   milestone 4 the effects a program declares. The errors a function can fail with are part
   of its signature (section 3.8.5), not of what it is able to do. *)

type t = {
  fns : (string * string list) list;   (* exported function, as module.name -> its effects, sorted *)
  trusted : string list;
  links : string list;
}

let empty = { fns = []; trusted = []; links = [] }

let is_pure c = c.fns = [] && c.trusted = [] && c.links = []

let normal c =
  { fns = List.sort compare (List.filter_map (fun (f, es) -> if es = [] then None else Some (f, List.sort_uniq compare es)) c.fns);
    trusted = List.sort_uniq compare c.trusted; links = List.sort_uniq compare c.links }

(* `io` holds every sub-effect; an effect is covered by itself or by what holds it *)
let covers (have : string list) (e : string) =
  List.mem e have || (String.length e > 3 && String.sub e 0 3 = "io." && List.mem "io" have)

(* What the new summary can do that the old one cannot, for the functions [reached] says the
   build uses: one line each. *)
let widenings ?(reached = fun _ -> true) ~(old : t) (now : t) : string list =
  let fn_lines =
    List.concat_map (fun (f, es) ->
        if not (reached f) then []
        else
          let before = try List.assoc f old.fns with Not_found -> [] in
          List.filter_map (fun e -> if covers before e then None else Some (Printf.sprintf "%s gains effect %s" f e)) es) now.fns in
  let more what before after = List.filter_map (fun x -> if List.mem x before then None else Some (Printf.sprintf "gains %s %s" what x)) after in
  fn_lines @ more "trusted function" old.trusted now.trusted @ more "linked library" old.links now.links

let narrowings ~(old : t) (now : t) : string list = widenings ~old:now old |> List.map (fun l ->
    (* the same lines, read the other way *)
    let swap a b s =
      match String.split_on_char ' ' s with
      | ws -> String.concat " " (List.map (fun w -> if w = a then b else w) ws) in
    swap "gains" "loses" l)

(* ---------- as lines of text, for the registry ---------- *)

let clean s = String.for_all (fun c -> c > ' ' && c <> '\127') s

let to_text (c : t) : string =
  let c = normal c in
  let b = Buffer.create 256 in
  List.iter (fun (f, es) -> Printf.bprintf b "fn\t%s\t%s\n" f (String.concat "," es)) c.fns;
  List.iter (fun t -> Printf.bprintf b "trusted\t%s\n" t) c.trusted;
  List.iter (fun l -> Printf.bprintf b "link\t%s\n" l) c.links;
  Buffer.contents b

let of_text (s : string) : (t, string) result =
  let fns = ref [] and trusted = ref [] and links = ref [] and bad = ref None in
  List.iter (fun line ->
      if line <> "" then
        match String.split_on_char '\t' line with
        | [ "fn"; f; es ] when clean f && es <> "" -> fns := (f, String.split_on_char ',' es) :: !fns
        | [ "trusted"; t ] when clean t -> trusted := t :: !trusted
        | [ "link"; l ] when clean l -> links := l :: !links
        | _ -> if !bad = None then bad := Some line) (String.split_on_char '\n' s);
  match !bad with
  | Some l -> Error (Printf.sprintf "not a line of a capability summary: %s" (String.escaped l))
  | None -> Ok (normal { fns = !fns; trusted = !trusted; links = !links })

(* one word for `starnite deps` (section 18.5) *)
let describe (c : t) : string =
  let parts =
    (if c.trusted <> [] then [ Printf.sprintf "trusted (%d function%s)" (List.length c.trusted) (if List.length c.trusted = 1 then "" else "s") ] else [])
    @ (if c.links <> [] then [ "links " ^ String.concat ", " c.links ] else [])
    @ (let effects = List.sort_uniq compare (List.concat_map snd c.fns) in
       if effects <> [] then [ "performs " ^ String.concat ", " effects ] else []) in
  if parts = [] then "pure" else String.concat ", " parts
