(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* starnite.lock (section 3.8.3): for every package of the build its exact version, its source,
   the SHA-256 of its archive and its capability summary. It is written sorted, one value to a
   line, so that a change to it reads well in review; what is empty is left out. *)

let file_name = "starnite.lock"

type entry = {
  name : string;
  version : Semver.t;
  source : Manifest.source;
  checksum : string;                    (* 64 hexadecimal digits; empty for a path dependency *)
  deps : (string * Semver.t) list;
  dev : bool;                           (* reached only through dev-dependencies *)
  caps : Caps.t;
  accepted : string list;               (* widenings that were accepted, with who and when *)
  manifest : string;                    (* for a path dependency: the fingerprint of its manifest *)
}

type t = { fingerprint : string; packages : entry list }

let empty = { fingerprint = ""; packages = [] }

let compare_entry a b = let c = compare a.name b.name in if c <> 0 then c else Semver.compare a.version b.version

let to_text (l : t) : string =
  let b = Buffer.create 1024 in
  Buffer.add_string b "# Written by starnite; commit it, and do not edit it by hand (section 3.8.3).\nversion = 1\n";
  Printf.bprintf b "manifest = \"%s\"\n" l.fingerprint;
  let strings key = function
    | [] -> ()
    | [ x ] -> Printf.bprintf b "%s = [%s]\n" key (Toml.quote x)
    | xs ->
        Printf.bprintf b "%s = [\n" key;
        List.iter (fun x -> Printf.bprintf b "  %s,\n" (Toml.quote x)) xs;
        Buffer.add_string b "]\n" in
  List.iter (fun e ->
      Buffer.add_string b "\n[[package]]\n";
      Printf.bprintf b "name = \"%s\"\n" e.name;
      Printf.bprintf b "version = \"%s\"\n" (Semver.to_string e.version);
      Printf.bprintf b "source = %s\n" (Toml.quote (Manifest.source_text e.source));
      if e.checksum <> "" then Printf.bprintf b "checksum = \"%s\"\n" e.checksum;
      if e.manifest <> "" then Printf.bprintf b "manifest = \"%s\"\n" e.manifest;
      if e.dev then Buffer.add_string b "dev = true\n";
      strings "dependencies" (List.map (fun (n, v) -> n ^ " " ^ Semver.to_string v) e.deps);
      strings "effects" (List.map (fun (f, es) -> f ^ ": " ^ String.concat ", " es) e.caps.Caps.fns);
      strings "trusted" e.caps.Caps.trusted;
      strings "links" e.caps.Caps.links;
      strings "accepted" e.accepted) (List.sort compare_entry l.packages);
  Buffer.contents b

let is_hex64 s = String.length s = 64 && String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) s

let parse_source ~bad (s : string) : Manifest.source =
  let after p = String.sub s (String.length p) (String.length s - String.length p) in
  let starts p = String.length s > String.length p && String.sub s 0 (String.length p) = p in
  if starts "registry+" then Manifest.Registry (after "registry+")
  else if starts "path+" then Manifest.Path (after "path+")
  else if starts "git+" then
    let r = after "git+" in
    match String.rindex_opt r '#' with
    | Some i when i > 0 && i < String.length r - 1 -> Manifest.Git (String.sub r 0 i, String.sub r (i + 1) (String.length r - i - 1))
    | _ -> bad (Printf.sprintf "'%s' is not a source" s)
  else bad (Printf.sprintf "'%s' is not a source" s)

let parse ~(file : string) (text : string) : t =
  let root = try Toml.parse text with Toml.Error (line, m) -> Diag.fail ~file ~line "E1100" "%s" m in
  let fail_at line fmt = Diag.fail ~file ~line ~help:"delete starnite.lock to have it written again" "E1100" fmt in
  (match Toml.get root "version" with
   | Some (Toml.Int 1) -> ()
   | Some (Toml.Int n) -> fail_at (Toml.line_of root "version") "this lock file is of version %d, which this starnite does not read" n
   | _ -> fail_at 0 "the lock file does not say which version it is");
  let fingerprint = match Toml.get root "manifest" with Some (Toml.String s) -> s | _ -> "" in
  let packages =
    match Toml.get root "package" with
    | None -> []
    | Some (Toml.Array ps) ->
        List.map (function
            | Toml.Table t ->
                let line = match t with (_, _, l) :: _ -> l | [] -> 0 in
                let bad m = fail_at line "%s" m in
                let str k = match Toml.get t k with Some (Toml.String s) -> s | Some _ -> bad (k ^ " is a string") | None -> "" in
                let strs k = match Toml.get t k with
                  | Some (Toml.Array vs) -> List.map (function Toml.String s -> s | _ -> bad (k ^ " is a list of strings")) vs
                  | Some _ -> bad (k ^ " is a list of strings")
                  | None -> [] in
                let name = str "name" in
                if not (Manifest.name_ok name) then bad (Printf.sprintf "'%s' is not a package name" name);
                let version = match Semver.parse (str "version") with Some v -> v | None -> bad (Printf.sprintf "%s: '%s' is not a version" name (str "version")) in
                let source = parse_source ~bad (str "source") in
                let checksum = str "checksum" in
                (match source with
                 | Manifest.Path _ -> ()
                 | _ -> if not (is_hex64 checksum) then bad (Printf.sprintf "%s %s has no checksum" name (str "version")));
                let deps = List.map (fun d ->
                    match String.index_opt d ' ' with
                    | Some i -> (
                        match Semver.parse (String.sub d (i + 1) (String.length d - i - 1)) with
                        | Some v -> (String.sub d 0 i, v)
                        | None -> bad (Printf.sprintf "'%s' is not a package and a version" d))
                    | None -> bad (Printf.sprintf "'%s' is not a package and a version" d)) (strs "dependencies") in
                let fns = List.map (fun l ->
                    match String.index_opt l ':' with
                    | Some i -> (String.sub l 0 i, List.filter (fun e -> e <> "") (List.map String.trim (String.split_on_char ',' (String.sub l (i + 1) (String.length l - i - 1)))))
                    | None -> bad (Printf.sprintf "'%s' is not a function and its effects" l)) (strs "effects") in
                { name; version; source; checksum; deps; dev = (Toml.get t "dev" = Some (Toml.Bool true));
                  caps = Caps.normal { Caps.fns; trusted = strs "trusted"; links = strs "links" };
                  accepted = strs "accepted"; manifest = str "manifest" }
            | _ -> fail_at 0 "package is an array of tables") ps
    | Some _ -> fail_at 0 "package is an array of tables" in
  { fingerprint; packages }

let read (file : string) : t option =
  if not (Sys.file_exists file) then None
  else Some (parse ~file (try Fsutil.read_file file with Sys_error m -> Diag.fail ~file "E1100" "the lock file cannot be read: %s" m))

let find (l : t) name (v : Semver.t) = List.find_opt (fun e -> e.name = name && Semver.equal e.version v) l.packages

(* true when the file was written: a lock that says the same is left as it is *)
let write (file : string) (l : t) : bool =
  let text = to_text l in
  let old = try Some (Fsutil.read_file file) with Sys_error _ -> None in
  if old = Some text then false else begin Fsutil.write_atomic file text; true end
