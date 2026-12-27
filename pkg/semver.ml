(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Versions and the constraints of a manifest (section 3.8.2). *)

type t = { major : int; minor : int; patch : int; pre : string list }

let to_string v =
  Printf.sprintf "%d.%d.%d%s" v.major v.minor v.patch (if v.pre = [] then "" else "-" ^ String.concat "." v.pre)

let is_digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s

(* a number of a version: no sign, no leading zero, small enough to compare as an int *)
let number s = if is_digits s && String.length s <= 9 && (s = "0" || s.[0] <> '0') then Some (int_of_string s) else None

let ident_ok s = s <> "" && String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '-') s

(* [parts] is how many of major.minor.patch were written: "2.1" has two *)
let parse_partial (s : string) : (t * int) option =
  (* build metadata says nothing about precedence, and is dropped *)
  let s = match String.index_opt s '+' with Some i -> String.sub s 0 i | None -> s in
  let core, pre =
    match String.index_opt s '-' with
    | Some i -> (String.sub s 0 i, Some (String.sub s (i + 1) (String.length s - i - 1)))
    | None -> (s, None) in
  let pre = match pre with None -> Some [] | Some p -> let ids = String.split_on_char '.' p in if List.for_all ident_ok ids then Some ids else None in
  match List.map number (String.split_on_char '.' core), pre with
  | [ Some a ], Some [] -> Some ({ major = a; minor = 0; patch = 0; pre = [] }, 1)
  | [ Some a; Some b ], Some [] -> Some ({ major = a; minor = b; patch = 0; pre = [] }, 2)
  | [ Some a; Some b; Some c ], Some pre -> Some ({ major = a; minor = b; patch = c; pre }, 3)
  | _ -> None

(* major.minor.patch and nothing more, which is what nearly every version is: read in place *)
let parse_plain (s : string) (off : int) (len : int) : t option =
  let stop = off + len in
  let pos = ref off and ok = ref true in
  let num () =
    let start = !pos and acc = ref 0 in
    while !pos < stop && (let c = String.unsafe_get s !pos in c >= '0' && c <= '9') do
      acc := (!acc * 10) + (Char.code (String.unsafe_get s !pos) - 48);
      incr pos
    done;
    let n = !pos - start in
    if n = 0 || n > 9 || (n > 1 && String.unsafe_get s start = '0') then ok := false;
    !acc in
  let dot () = if !pos < stop && String.unsafe_get s !pos = '.' then incr pos else ok := false in
  if off < 0 || len < 0 || stop > String.length s then None
  else begin
    let a = num () in
    dot ();
    let b = num () in
    dot ();
    let c = num () in
    if !ok && !pos = stop then Some { major = a; minor = b; patch = c; pre = [] } else None
  end

let parse s =
  match parse_plain s 0 (String.length s) with
  | Some v -> Some v
  | None -> (match parse_partial s with Some (v, 3) -> Some v | _ -> None)

let compare_ident a b =
  match number a, number b with
  | Some x, Some y -> compare x y
  | Some _, None -> -1
  | None, Some _ -> 1
  | None, None -> compare a b

(* precedence, as semantic versioning orders versions: a pre-release comes before its release *)
let compare a b =
  let c = compare a.major b.major in
  if c <> 0 then c else
  let c = compare a.minor b.minor in
  if c <> 0 then c else
  let c = compare a.patch b.patch in
  if c <> 0 then c else
  match a.pre, b.pre with
  | [], [] -> 0
  | [], _ -> 1
  | _, [] -> -1
  | x, y ->
      let rec go x y = match x, y with
        | [], [] -> 0 | [], _ -> -1 | _, [] -> 1
        | i :: x, j :: y -> let c = compare_ident i j in if c <> 0 then c else go x y in
      go x y

let equal a b = compare a b = 0

(* Versions of one class can stand in for each other; versions of two classes are two packages
   (section 3.8.2, rule 2). Before 1.0 the minor number is the breaking one. *)
let compat v = if v.major > 0 then (v.major, 0) else (0, v.minor)

let compat_name v = if v.major > 0 then string_of_int v.major else Printf.sprintf "0.%d" v.minor

type cmp = Ge of t | Gt of t | Lt of t | Le of t | Eq of t

type constr = { text : string; parts : cmp list }

let next_breaking v = if v.major > 0 then { major = v.major + 1; minor = 0; patch = 0; pre = [] } else { major = 0; minor = v.minor + 1; patch = 0; pre = [] }

let parse_constraint (text : string) : (constr, string) result =
  let one s =
    let s = String.trim s in
    let op, rest =
      let n = String.length s in
      if n >= 2 && String.sub s 0 2 = ">=" then (">=", String.sub s 2 (n - 2))
      else if n >= 2 && String.sub s 0 2 = "<=" then ("<=", String.sub s 2 (n - 2))
      else if n >= 1 && s.[0] = '>' then (">", String.sub s 1 (n - 1))
      else if n >= 1 && s.[0] = '<' then ("<", String.sub s 1 (n - 1))
      else if n >= 1 && s.[0] = '=' then ("=", String.sub s 1 (n - 1))
      else if n >= 1 && s.[0] = '^' then ("", String.sub s 1 (n - 1))
      else ("", s) in
    match parse_partial (String.trim rest) with
    | None -> Error (Printf.sprintf "'%s' is not a version" (String.trim rest))
    | Some (v, n) -> (
        match op with
        | ">=" -> Ok [ Ge v ]
        | ">" -> Ok [ Gt v ]
        | "<" -> Ok [ Lt v ]
        | "<=" -> Ok [ Le v ]
        | "=" -> if n = 3 then Ok [ Eq v ] else Error (Printf.sprintf "'=%s' needs all of major.minor.patch" (String.trim rest))
        (* "2.1": at least 2.1.0, below the next breaking version; a bare "0" allows all of 0.x *)
        | _ -> Ok [ Ge v; Lt (if n = 1 && v.major = 0 then { major = 1; minor = 0; patch = 0; pre = [] } else next_breaking v) ])
  in
  if String.trim text = "" then Error "a version constraint is empty"
  else
    let rec all acc = function
      | [] -> Ok { text; parts = List.concat (List.rev acc) }
      | s :: rest -> (match one s with Ok p -> all (p :: acc) rest | Error e -> Error e) in
    all [] (String.split_on_char ',' text)

let holds v = function
  | Ge x -> compare v x >= 0
  | Gt x -> compare v x > 0
  | Lt x -> compare v x < 0
  | Le x -> compare v x <= 0
  | Eq x -> compare v x = 0

(* A pre-release is taken only when the constraint names a pre-release of the same
   major.minor.patch: "2.1" never picks 2.2.0-rc.1. *)
let satisfies (c : constr) (v : t) : bool =
  List.for_all (holds v) c.parts
  && (v.pre = []
      || List.exists (fun p -> match p with
          | Ge x | Gt x | Lt x | Le x | Eq x -> x.pre <> [] && x.major = v.major && x.minor = v.minor && x.patch = v.patch) c.parts)

(* Is the version between the bounds, whatever it is? An advisory that covers everything below
   1.3.0 covers 1.3.0-rc.1 too, which no dependency would be given unasked. *)
let in_range (c : constr) (v : t) : bool = List.for_all (holds v) c.parts

(* the constraint a manifest gets for "at least this version": the version itself, caret form *)
let caret_of (v : t) : constr = { text = to_string v; parts = [ Ge v; Lt (next_breaking { v with pre = [] }) ] }

let exact (v : t) : constr = { text = "=" ^ to_string v; parts = [ Eq v ] }
