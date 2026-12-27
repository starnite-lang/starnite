(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The manifest of a package, starnite.toml (section 3.8.1). *)

let file_name = "starnite.toml"

type source =
  | Registry of string            (* the registry's name; "default" when none is written *)
  | Path of string                (* as written, relative to the manifest *)
  | Git of string * string        (* url, rev *)

type dep = {
  name : string;
  req : Semver.constr option;     (* none for a path or git dependency written without a version *)
  source : source;
  effects : string list option;   (* the allow-list; None allows every effect *)
  trusted_deny : bool;
  policy_exempt : bool;
  line : int;
}

type policy = { min_coverage : int option; min_mutation : int option; effect_coverage : bool }

let no_policy = { min_coverage = None; min_mutation = None; effect_coverage = false }

type t = {
  file : string;                  (* where it was read from *)
  dir : string;
  name : string;
  version : Semver.t;
  license : string;
  description : string;
  repository : string;
  deps : dep list;
  dev_deps : dep list;
  policy : policy;
  grants : (Toml.table * int) option;
  registries : (string * string) list;
}

(* A package name is lowercase letters, digits and `_`, and is a module name too, so it starts
   with a letter. `core` is the prelude. *)
let name_ok n =
  n <> "" && String.length n <= 64
  && (n.[0] >= 'a' && n.[0] <= 'z')
  && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_') n
  && n <> "core"

let io_tags = [ "io"; "io.fs"; "io.net"; "io.env"; "io.proc"; "io.clock"; "io.rand"; "io.console" ]

let source_text = function
  | Registry r -> "registry+" ^ r
  | Path p -> "path+" ^ p
  | Git (u, r) -> "git+" ^ u ^ "#" ^ r

let parse_dep ~file (name : string) (v : Toml.value) line : dep =
  let bad fmt = Diag.fail ~file ~line "E1100" fmt in
  if not (name_ok name) then bad "'%s' is not a package name: lowercase letters, digits and '_', starting with a letter" name;
  let constr s = match Semver.parse_constraint s with Ok c -> c | Error e -> bad "dependency '%s': %s" name e in
  match v with
  | Toml.String s -> { name; req = Some (constr s); source = Registry "default"; effects = None; trusted_deny = false; policy_exempt = false; line }
  | Toml.Table t ->
      let str k = match Toml.get t k with
        | Some (Toml.String s) -> Some s
        | Some _ -> bad "dependency '%s': %s is a string" name k
        | None -> None in
      List.iter (fun (k, _, l) ->
          if not (List.mem k [ "version"; "registry"; "path"; "git"; "rev"; "effects"; "trusted"; "policy" ]) then
            Diag.fail ~file ~line:l "E1100" "dependency '%s': unknown key '%s'" name k) t;
      let req = Option.map constr (str "version") in
      let source =
        match str "path", str "git", str "registry" with
        | Some p, None, None -> if p = "" then bad "dependency '%s': path is empty" name else Path p
        | None, Some u, None -> (
            match str "rev" with
            | Some r when r <> "" && String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) r && String.length r >= 7 && String.length r <= 64 -> Git (u, r)
            | Some r -> bad "dependency '%s': rev '%s' is not a commit: 7 to 64 hexadecimal digits" name r
            | None -> bad "dependency '%s': a git dependency names its commit with rev" name)
        | None, None, r ->
            if req = None then bad "dependency '%s' has no version" name;
            Registry (Option.value r ~default:"default")
        | _ -> bad "dependency '%s' names more than one of path, git and registry" name in
      if str "rev" <> None && str "git" = None then bad "dependency '%s': rev goes with git" name;
      let effects =
        match Toml.get t "effects" with
        | None -> None
        | Some (Toml.Array vs) ->
            Some (List.map (function
                | Toml.String s ->
                    (* an effect is an io tag or, with milestone 4, an effect of the program's own *)
                    if String.length s >= 2 && String.sub s 0 2 = "io" && not (List.mem s io_tags) then bad "dependency '%s': '%s' is not an I/O sub-effect" name s;
                    s
                | _ -> bad "dependency '%s': effects is a list of names" name) vs)
        | Some _ -> bad "dependency '%s': effects is a list of names" name in
      let trusted_deny = match str "trusted" with None -> false | Some "deny" -> true | Some o -> bad "dependency '%s': trusted = \"%s\"; the only value is \"deny\"" name o in
      let policy_exempt = match str "policy" with None -> false | Some "exempt" -> true | Some o -> bad "dependency '%s': policy = \"%s\"; the only value is \"exempt\"" name o in
      { name; req; source; effects; trusted_deny; policy_exempt; line }
  | _ -> bad "dependency '%s' is a version in quotes or a table" name

(* [grants] (section 7.5): its keys and the form of each. What it grants is enforced by the root
   I/O handler, which arrives with milestone 4; a table that is wrong is refused now. *)
let check_grants ~file (t : Toml.table) =
  let bad line fmt = Diag.fail ~file ~line "E1121" fmt in
  let strings what line = function
    | Toml.Array vs -> List.iter (function Toml.String _ -> () | _ -> bad line "[grants] %s is a list of strings" what) vs
    | _ -> bad line "[grants] %s is a list of strings" what in
  let sub what keys line = function
    | Toml.Table s -> List.iter (fun (k, v, l) -> if List.mem k keys then strings (what ^ "." ^ k) l v else bad l "[grants] %s has no key '%s'; its keys are %s" what k (String.concat ", " keys)) s
    | _ -> bad line "[grants] %s is a table: %s = { %s = [...] }" what what (List.hd keys) in
  List.iter (fun (k, v, l) ->
      match k with
      | "fs" -> sub "fs" [ "read"; "write" ] l v
      | "net" -> sub "net" [ "connect"; "listen" ] l v
      | "env" -> strings "env" l v
      | "proc" -> strings "proc" l v
      | "console" -> (match v with Toml.Bool _ -> () | _ -> bad l "[grants] console is true or false")
      | _ -> bad l "[grants] has no key '%s'; its keys are fs, net, env, proc and console" k) t

let parse ~(file : string) (text : string) : t =
  let root = try Toml.parse text with Toml.Error (line, m) -> Diag.fail ~file ~line "E1100" "%s" m in
  let bad ?(line = 0) fmt = Diag.fail ~file ~line "E1100" fmt in
  List.iter (fun (k, _, l) ->
      if not (List.mem k [ "package"; "dependencies"; "dev-dependencies"; "policy"; "grants"; "registries" ]) then
        bad ~line:l "unknown table [%s]; a manifest has package, dependencies, dev-dependencies, policy, grants and registries" k) root;
  let table k = match Toml.get root k with
    | Some (Toml.Table t) -> t
    | Some _ -> bad ~line:(Toml.line_of root k) "%s is a table" k
    | None -> [] in
  let pkg = table "package" in
  if Toml.get root "package" = None then bad "a manifest starts with a [package] table";
  List.iter (fun (k, _, l) ->
      if not (List.mem k [ "name"; "version"; "license"; "description"; "repository" ]) then bad ~line:l "[package] has no key '%s'" k) pkg;
  let str ?(need = false) k = match Toml.get pkg k with
    | Some (Toml.String s) -> s
    | Some _ -> bad ~line:(Toml.line_of pkg k) "[package] %s is a string" k
    | None -> if need then bad ~line:(Toml.line_of root "package") "[package] has no %s" k else "" in
  let name = str ~need:true "name" in
  if not (name_ok name) then bad ~line:(Toml.line_of pkg "name") "'%s' is not a package name: lowercase letters, digits and '_', starting with a letter" name;
  let version = match Semver.parse (str ~need:true "version") with
    | Some v -> v
    | None -> bad ~line:(Toml.line_of pkg "version") "'%s' is not a version: major.minor.patch" (str "version") in
  let deps_of k =
    let t = table k in
    List.map (fun (n, v, l) ->
        if n = name then bad ~line:l "the package depends on itself";
        parse_dep ~file n v l) t in
  let deps = deps_of "dependencies" in
  let dev_deps = deps_of "dev-dependencies" in
  List.iter (fun (d : dep) -> if List.exists (fun (e : dep) -> e.name = d.name) deps then bad ~line:d.line "'%s' is in dependencies and in dev-dependencies" d.name) dev_deps;
  let policy =
    match Toml.get (table "policy") "dependencies" with
    | None -> if table "policy" <> [] then bad ~line:(Toml.line_of root "policy") "[policy] has only dependencies.* keys" else no_policy
    | Some (Toml.Table p) ->
        let pct k = match Toml.get p k with
          | Some (Toml.Int n) when n >= 0 && n <= 100 -> Some n
          | Some _ -> bad ~line:(Toml.line_of p k) "[policy] dependencies.%s is a percentage, 0 to 100" k
          | None -> None in
        List.iter (fun (k, _, l) -> if not (List.mem k [ "min-coverage"; "min-mutation"; "effect-coverage" ]) then bad ~line:l "[policy] has no key dependencies.%s" k) p;
        { min_coverage = pct "min-coverage"; min_mutation = pct "min-mutation";
          effect_coverage = (match Toml.get p "effect-coverage" with Some (Toml.Bool b) -> b | None -> false | Some _ -> bad ~line:(Toml.line_of p "effect-coverage") "[policy] dependencies.effect-coverage is true or false") }
    | Some _ -> bad ~line:(Toml.line_of root "policy") "[policy] dependencies is a table" in
  let grants = match Toml.get root "grants" with
    | Some (Toml.Table g) -> check_grants ~file g; Some (g, Toml.line_of root "grants")
    | Some _ -> Diag.fail ~file ~line:(Toml.line_of root "grants") "E1121" "[grants] is a table"
    | None -> None in
  let registries = List.map (fun (k, v, l) -> match v with
      | Toml.String s when s <> "" -> (k, s)
      | _ -> bad ~line:l "[registries] %s is where the registry is, in quotes" k) (table "registries") in
  { file; dir = Filename.dirname file; name; version; license = str "license"; description = str "description";
    repository = str "repository"; deps; dev_deps; policy; grants; registries }

let read (file : string) : t =
  let text = try Fsutil.read_file file with Sys_error m -> Diag.fail ~file "E1100" "the manifest cannot be read: %s" m in
  parse ~file text

(* the manifest of the package a file belongs to: the nearest starnite.toml at or above it *)
let find_above (start : string) : string option =
  let rec up d n =
    let f = Filename.concat d file_name in
    if Sys.file_exists f && not (Sys.is_directory f) then Some f
    else
      let parent = Filename.dirname d in
      if parent = d || n > 64 then None else up parent (n + 1) in
  up (Fsutil.canonical start) 0

(* What the resolution of a manifest depends on, as one line of text: a lock made for the same
   line is still the lock of this manifest. *)
let dep_line (d : dep) =
  Printf.sprintf "%s %s %s" d.name (match d.req with Some c -> String.trim c.Semver.text | None -> "*") (source_text d.source)

let fingerprint (m : t) : string =
  let lines l = List.sort compare (List.map dep_line l) in
  let opt = function Some n -> string_of_int n | None -> "-" in
  (* the bar and who is exempt from it: a lock made under another bar is checked again *)
  let policy = Printf.sprintf "--policy %s %s %b %s" (opt m.policy.min_coverage) (opt m.policy.min_mutation) m.policy.effect_coverage
      (String.concat " " (List.sort compare (List.filter_map (fun (d : dep) -> if d.policy_exempt then Some d.name else None) (m.deps @ m.dev_deps)))) in
  Sha256.string (String.concat "\n" (lines m.deps @ [ "--dev" ] @ lines m.dev_deps @ [ "--registries" ] @ List.sort compare (List.map (fun (k, v) -> k ^ " " ^ v) m.registries)
                                     @ (if m.policy = no_policy then [] else [ policy ])))

(* ---------- editing (starnite add, starnite remove) ---------- *)

(* The text of a manifest is the user's: an edit changes the lines of one dependency and leaves
   every other byte as it was. *)

let section_bounds (lines : string array) (section : string) : (int * int) option =
  let header l = let t = String.trim l in String.length t >= 2 && t.[0] = '[' in
  let is_section l = let t = String.trim l in
    match String.index_opt t '#' with
    | Some i -> String.trim (String.sub t 0 i) = "[" ^ section ^ "]"
    | None -> t = "[" ^ section ^ "]" in
  let n = Array.length lines in
  let rec find i = if i >= n then None else if is_section lines.(i) then Some i else find (i + 1) in
  match find 0 with
  | None -> None
  | Some h ->
      let rec stop i = if i >= n || header lines.(i) then i else stop (i + 1) in
      Some (h, stop (h + 1))

(* the line of [section] that gives the key [name], if it is written on one line there *)
let key_line (lines : string array) (h, stop) (name : string) : int option =
  let rec go i =
    if i >= stop then None
    else
      let t = String.trim lines.(i) in
      let n = String.length name in
      let is_key =
        (String.length t > n && String.sub t 0 n = name && (let r = String.trim (String.sub t n (String.length t - n)) in r <> "" && r.[0] = '='))
        || (String.length t > n + 2 && t.[0] = '"' && String.sub t 1 n = name && t.[n + 1] = '"') in
      if is_key then Some i else go (i + 1) in
  go (h + 1)

let set_dep (text : string) ~(section : string) (name : string) (entry : string) : string =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let line = Printf.sprintf "%s = %s" name entry in
  match section_bounds lines section with
  | None ->
      let text = if text = "" || text.[String.length text - 1] = '\n' then text else text ^ "\n" in
      Printf.sprintf "%s\n[%s]\n%s\n" text section line
  | Some (h, stop) -> (
      match key_line lines (h, stop) name with
      | Some i -> lines.(i) <- line; String.concat "\n" (Array.to_list lines)
      | None ->
          (* after the last line of the section that says something *)
          let rec last i = if i <= h then h else if String.trim lines.(i) = "" then last (i - 1) else i in
          let at = last (stop - 1) in
          let l = Array.to_list lines in
          String.concat "\n" (List.concat (List.mapi (fun i x -> if i = at then [ x; line ] else [ x ]) l)))

let remove_dep (text : string) ~(section : string) (name : string) : string option =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  match section_bounds lines section with
  | None -> None
  | Some b -> (
      match key_line lines b name with
      | None -> None
      | Some i -> Some (String.concat "\n" (List.filteri (fun j _ -> j <> i) (Array.to_list lines))))
