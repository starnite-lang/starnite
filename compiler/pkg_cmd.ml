(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The package commands of `starnite` (section 3.8.6), and what a registry does with an upload
   (sections 3.8.5 and 3.8.7, stage 1). *)

open Stnpkg
open Pkg_build

let commands = [ "new"; "init"; "add"; "remove"; "update"; "tree"; "deps"; "fetch"; "vendor"; "publish"; "yank"; "audit"; "verify"; "registry" ]

let handles c = List.mem c commands

let usage =
  {|package commands (section 3.8.6):
  new <name>              create a package directory with starnite.toml, main.stn and a test
  init                    do the same in the current directory
  add <pkg>[@<version>]   add a dependency to the manifest and the lock
                          (--dev, --path <dir>, --git <url> --rev <commit>, --registry <name>)
  remove <pkg>            remove it from both
  update [<pkg>...]       move to the newest allowed versions (--accept records a widening)
  tree [--why <pkg>]      print the dependency graph, or why a package is present
  deps                    what each dependency can do: pure, effects, trusted code
  fetch                   put the source of every locked package in the cache
  vendor                  copy dependency sources into vendor/
  publish                 publish the package (--registry <name>, --dry-run; --archive <file>
                          takes an archive made elsewhere, whose tests run only with --run-tests)
  yank <version>          hide a published version from new resolutions (--undo)
  audit                   list locked versions with security advisories
  verify                  check every locked package against its checksum and the registry's log
  registry init <dir>     make an empty registry in a directory

options: --locked  fail if starnite.lock would change      --offline  use only the cache
         --accept  record a widening of capabilities        --as <name>  who accepts or publishes
|}

type opts = {
  mutable accept : bool; mutable dev : bool; mutable why : string option; mutable reg : string option; mutable path : string option;
  mutable git : string option; mutable rev : string option; mutable archive : string option; mutable dry : bool; mutable undo : bool;
  mutable run_tests : bool;
}

let fail_usage fmt = Printf.ksprintf (fun m -> prerr_endline ("error: " ^ m); prerr_string usage; exit 2) fmt

let parse_args (args : string list) : opts * string list =
  let o = { accept = false; dev = false; why = None; reg = None; path = None; git = None; rev = None; archive = None; dry = false; undo = false; run_tests = false } in
  let rec go acc = function
    | "--accept" :: r -> o.accept <- true; go acc r
    | "--dev" :: r -> o.dev <- true; go acc r
    | "--locked" :: r -> locked := true; go acc r
    | "--offline" :: r -> offline := true; go acc r
    | "--quiet" :: r -> quiet := true; go acc r
    | "--dry-run" :: r -> o.dry <- true; go acc r
    | "--undo" :: r -> o.undo <- true; go acc r
    | "--run-tests" :: r -> o.run_tests <- true; go acc r
    | "--why" :: x :: r -> o.why <- Some x; go acc r
    | "--registry" :: x :: r -> o.reg <- Some x; go acc r
    | "--path" :: x :: r -> o.path <- Some x; go acc r
    | "--git" :: x :: r -> o.git <- Some x; go acc r
    | "--rev" :: x :: r -> o.rev <- Some x; go acc r
    | "--archive" :: x :: r -> o.archive <- Some x; go acc r
    | "--as" :: x :: r -> as_name := Some x; go acc r
    | x :: _ when String.length x > 1 && x.[0] = '-' -> fail_usage "unknown option %s" x
    | x :: r -> go (x :: acc) r
    | [] -> List.rev acc in
  let pos = go [] args in
  (o, pos)

let root_manifest () : Manifest.t =
  match Manifest.find_above (Sys.getcwd ()) with
  | Some f -> Manifest.read f
  | None -> Diag.fail "E1100" "there is no %s in this directory or above it" Manifest.file_name ~help:"`starnite init` makes one here"

(* ---------- new, init ---------- *)

let scaffold (dir : string) (name : string) =
  if not (Manifest.name_ok name) then
    Diag.fail "E1100" "'%s' is not a package name: lowercase letters, digits and '_', starting with a letter" name;
  let mf = Filename.concat dir Manifest.file_name in
  if Sys.file_exists mf then Diag.fail ~file:mf "E1100" "there is a package here already";
  Fsutil.mkdirs dir;
  Fsutil.write_atomic mf (Printf.sprintf "[package]\nname = \"%s\"\nversion = \"0.1.0\"\n\n[dependencies]\n" name);
  let main = Filename.concat dir "main.stn" in
  if not (Sys.file_exists main) then
    Fsutil.write_atomic main
      "fn greeting(name: Str) -> Str:\n    f\"Hello, {name}!\"\n\nfn main() ! io:\n    print(greeting(\"world\"))\n\ntest \"greeting names who it greets\":\n    assert greeting(\"world\") == \"Hello, world!\"\n"

(* ---------- printing what a relock did ---------- *)

let report_moves (r : relocked) (before : Lockfile.entry list) =
  List.iter (fun (old, (e : Lockfile.entry)) ->
      match old with
      | Some (o : Lockfile.entry) -> Printf.printf "%s %s -> %s\n" e.name (Semver.to_string o.version) (Semver.to_string e.version)
      | None -> Printf.printf "+ %s %s\n" e.name (Semver.to_string e.version)) r.moved;
  List.iter (fun (o : Lockfile.entry) ->
      if not (List.exists (fun (e : Lockfile.entry) -> e.name = o.name && Semver.compat e.version = Semver.compat o.version) r.lock.packages) then
        Printf.printf "- %s %s\n" o.name (Semver.to_string o.version)) before

let old_entries (root : Manifest.t) = match Lockfile.read (lock_path root) with Some l -> l.packages | None -> []

(* ---------- add, remove, update ---------- *)

let add (o : opts) (spec : string) =
  let root = root_manifest () in
  let name, wanted = match String.index_opt spec '@' with
    | Some i -> (String.sub spec 0 i, Some (String.sub spec (i + 1) (String.length spec - i - 1)))
    | None -> (spec, None) in
  if not (Manifest.name_ok name) then Diag.fail "E1100" "'%s' is not a package name" name;
  if name = root.name then Diag.fail "E1100" "a package cannot depend on itself";
  let q = Toml.quote in
  (* what the manifest already says of this dependency beyond where it comes from stays said:
     adding a package again to move its version must not take its allow-list away *)
  let kept =
    match List.find_opt (fun (d : Manifest.dep) -> d.name = name) (root.deps @ root.dev_deps) with
    | Some d ->
        (match d.effects with Some es -> [ Printf.sprintf "effects = [%s]" (String.concat ", " (List.map q es)) ] | None -> [])
        @ (if d.trusted_deny then [ "trusted = \"deny\"" ] else [])
        @ (if d.policy_exempt then [ "policy = \"exempt\"" ] else [])
    | None -> [] in
  let table fields = "{ " ^ String.concat ", " (fields @ kept) ^ " }" in
  let entry =
    match o.path, o.git with
    | Some p, None -> table [ "path = " ^ q p ]
    | None, Some u -> (
        match o.rev with
        | Some r -> table [ "git = " ^ q u; "rev = " ^ q r ]
        | None -> Diag.fail "E1100" "a git dependency names its commit: --rev <commit>")
    | Some _, Some _ -> Diag.fail "E1100" "--path and --git are two sources; give one"
    | None, None ->
        let reg = Option.value o.reg ~default:"default" in
        let version =
          match wanted with
          | Some w -> (match Semver.parse_constraint w with Ok _ -> w | Error e -> Diag.fail "E1100" "%s" e)
          | None -> (
              (* the newest version there is becomes the least this package asks for *)
              let all = Registry.versions (registry root reg) name in
              if all = [] then Diag.fail "E1103" "there is no package '%s' in the registry '%s'" name reg;
              match List.rev (List.filter (fun (i : Registry.info) -> (not (Registry.hidden i)) && i.version.pre = []) all) with
              | i :: _ -> Semver.to_string i.version
              | [] -> Diag.fail "E1103" "every version of '%s' is yanked or a pre-release; name one with %s@<version>" name name) in
        if reg = "default" && kept = [] then q version
        else table ([ "version = " ^ q version ] @ (if reg = "default" then [] else [ "registry = " ^ q reg ])) in
  let section = if o.dev then "dev-dependencies" else "dependencies" in
  let other = if o.dev then "dependencies" else "dev-dependencies" in
  let text = Fsutil.read_file root.file in
  let text = match Manifest.remove_dep text ~section:other name with Some t -> t | None -> text in
  let text = Manifest.set_dep text ~section name entry in
  let root' = Manifest.parse ~file:root.file text in
  let before = old_entries root in
  let r = relock ~write:false root' ~mode:Keep ~accept:o.accept in
  Fsutil.write_atomic root.file text;
  ignore (Lockfile.write (lock_path root) r.lock);
  (match List.find_opt (fun (e : Lockfile.entry) -> e.name = name) r.lock.packages with
   | Some e -> Printf.printf "added %s %s to %s\n" name (Semver.to_string e.version) section
   | None -> ());
  report_moves { r with moved = List.filter (fun (_, (e : Lockfile.entry)) -> e.name <> name) r.moved } before

let remove (name : string) =
  let root = root_manifest () in
  let text = Fsutil.read_file root.file in
  let text' = match Manifest.remove_dep text ~section:"dependencies" name, Manifest.remove_dep text ~section:"dev-dependencies" name with
    | Some t, _ | None, Some t -> t
    | None, None ->
        if List.exists (fun (d : Manifest.dep) -> d.name = name) (root.deps @ root.dev_deps) then
          Diag.fail ~file:root.file "E1100" "the dependency '%s' is not written on one line of its own; take it out of the manifest by hand" name
        else Diag.fail "E1103" "'%s' is not a dependency of %s" name root.name in
  let root' = Manifest.parse ~file:root.file text' in
  let before = old_entries root in
  let r = relock ~write:false root' ~mode:Keep ~accept:true in
  Fsutil.write_atomic root.file text';
  if r.lock.packages = [] && not (Sys.file_exists (lock_path root)) then () else ignore (Lockfile.write (lock_path root) r.lock);
  Printf.printf "removed %s\n" name;
  report_moves r before

let update (o : opts) (names : string list) =
  let root = root_manifest () in
  let before = old_entries root in
  let r = relock root ~mode:(Update (if names = [] then None else Some names)) ~accept:o.accept in
  if r.moved = [] && not r.changed then print_endline "everything is at its newest allowed version"
  else report_moves r before

(* ---------- tree, deps ---------- *)

let tree (o : opts) =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let find n v = List.find_opt (fun (e : Lockfile.entry) -> e.name = n && Semver.equal e.version v) lock.packages in
  (* the locked version a requirement of the root means: the one of its name that meets it *)
  let direct = List.filter_map (fun (d : Manifest.dep) ->
      let named = List.filter (fun (e : Lockfile.entry) -> e.name = d.name) lock.packages in
      let meets (e : Lockfile.entry) = match d.req with Some c -> Semver.satisfies c e.version | None -> true in
      Option.map (fun (e : Lockfile.entry) -> (d, e)) (match List.find_opt meets named with Some e -> Some e | None -> (match named with e :: _ -> Some e | [] -> None))) (root.deps @ root.dev_deps) in
  match o.why with
  | Some target ->
      if not (List.exists (fun (e : Lockfile.entry) -> e.name = target) lock.packages) then Diag.fail "E1103" "%s is not a package of this build" target;
      (* One line for each package that requires it: the shortest way from the root to that
         package, then the package asked about. Every way there is would be a list as long as
         the graph is tangled. *)
      let way : (string, string list) Hashtbl.t = Hashtbl.create 64 in
      let queue = Queue.create () in
      List.iter (fun (_, (e : Lockfile.entry)) ->
          if not (Hashtbl.mem way (entry_text e)) then begin Hashtbl.replace way (entry_text e) [ entry_text e; root.name ]; Queue.add e queue end) direct;
      while not (Queue.is_empty queue) do
        let e = Queue.pop queue in
        let here = Hashtbl.find way (entry_text e) in
        List.iter (fun (n, v) ->
            match find n v with
            | Some d when not (Hashtbl.mem way (entry_text d)) -> Hashtbl.replace way (entry_text d) (entry_text d :: here); Queue.add d queue
            | _ -> ()) e.deps
      done;
      let lines = ref [] in
      List.iter (fun (_, (e : Lockfile.entry)) -> if e.name = target then lines := [ root.name; entry_text e ] :: !lines) direct;
      List.iter (fun (e : Lockfile.entry) ->
          match Hashtbl.find_opt way (entry_text e) with
          | Some here when e.name <> target ->
              List.iter (fun (n, v) -> match find n v with
                  | Some d when d.name = target -> lines := List.rev (entry_text d :: here) :: !lines
                  | _ -> ()) e.deps
          | _ -> ()) lock.packages;
      List.iter (fun chain -> print_endline (String.concat " -> " chain)) (List.sort_uniq compare !lines)
  | None ->
      Printf.printf "%s %s\n" root.name (Semver.to_string root.version);
      let shown = Hashtbl.create 16 in
      let rec show indent (e : Lockfile.entry) tag =
        let again = Hashtbl.mem shown (entry_text e) in
        Printf.printf "%s%s%s%s\n" indent (entry_text e) tag (if again && e.deps <> [] then " (*)" else "");
        if not again then begin
          Hashtbl.replace shown (entry_text e) ();
          List.iter (fun (n, v) -> Option.iter (fun d -> show (indent ^ "  ") d "") (find n v)) e.deps
        end in
      List.iter (fun ((d : Manifest.dep), e) ->
          show "  " e (if List.exists (fun (x : Manifest.dep) -> x.name = d.name) root.dev_deps then " (dev)" else "")) direct

let deps () =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let find n v = List.find_opt (fun (e : Lockfile.entry) -> e.name = n && Semver.equal e.version v) lock.packages in
  let width = List.fold_left (fun w e -> max w (String.length (entry_text e))) 0 lock.packages in
  List.iter (fun (e : Lockfile.entry) ->
      (* trusted code under a package marks the package, and says where the code really is *)
      let via = ref [] and seen = Hashtbl.create 8 in
      let rec under (x : Lockfile.entry) =
        if not (Hashtbl.mem seen x.name) then begin
          Hashtbl.replace seen x.name ();
          if x.name <> e.name && (x.caps.Caps.trusted <> [] || x.caps.Caps.links <> []) then via := entry_text x :: !via;
          List.iter (fun (n, v) -> Option.iter under (find n v)) x.deps
        end in
      under e;
      let own = match e.source with Manifest.Path _ -> "local source, not summarized" | _ -> Caps.describe e.caps in
      Printf.printf "%-*s  %s%s\n" width (entry_text e) (if !via <> [] && Caps.is_pure e.caps then "trusted" else own)
        (if e.dev then "  (dev)" else "");
      List.iter (fun v -> Printf.printf "  via %s\n" v) (List.sort compare !via)) lock.packages;
  if lock.packages = [] then print_endline "no dependencies"

(* ---------- fetch, vendor ---------- *)

let fetch () =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let ws = workspace root lock in
  locate_all ws;
  Printf.printf "%d package%s in place\n" (Hashtbl.length ws.pkgs) (if Hashtbl.length ws.pkgs = 1 then "" else "s")

let copy_tree src dst =
  List.iter (fun (rel, _) -> Fsutil.mkdirs (Filename.dirname (Filename.concat dst rel)); Fsutil.write_file (Filename.concat dst rel) (Fsutil.read_file (Filename.concat src rel))) (Fsutil.walk src)

(* where the source of a locked package is outside vendor/ *)
let cached (root : Manifest.t) (e : Lockfile.entry) : string =
  match e.source with
  | Manifest.Registry reg -> Store.fetch ~offline:!offline (registry root reg) e.name e.version e.checksum
  | Manifest.Git (url, rev) -> Store.git_checkout ~offline:!offline url rev
  | Manifest.Path p -> absolute root.dir p

let vendor () =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let vdir = vendor_dir root in
  let wanted = List.filter (fun (e : Lockfile.entry) -> match e.source with Manifest.Path _ -> false | _ -> true) lock.packages in
  let copied = ref 0 in
  List.iter (fun (e : Lockfile.entry) ->
      let dst = vendored root e in
      if not (Fsutil.is_dir dst) then begin
        let src = cached root e in
        let tmp = Fsutil.temp_beside dst in
        copy_tree src tmp;
        Sys.rename tmp dst;
        incr copied
      end) wanted;
  Fsutil.mkdirs vdir;
  (* what the lock no longer has is taken out, so vendor/ holds the build and nothing else *)
  let keep = List.map (fun e -> Filename.basename (vendored root e)) wanted in
  Array.iter (fun n -> if not (List.mem n keep) then Fsutil.rm_rf (Filename.concat vdir n)) (try Sys.readdir vdir with Sys_error _ -> [||]);
  Printf.printf "vendor/ holds %d package%s (%d copied)\n" (List.length wanted) (if List.length wanted = 1 then "" else "s") !copied

(* ---------- what a registry does with an upload ---------- *)

let valid_utf8 (s : string) : bool =
  let n = String.length s in
  let rec go i =
    if i >= n then true
    else
      let c = Char.code (String.unsafe_get s i) in
      let cont k = i + k < n && Char.code s.[i + k] land 0xC0 = 0x80 in
      (* the second byte is held to the range that leaves out overlong forms, the surrogates and
         what lies past U+10FFFF *)
      let second lo hi = i + 1 < n && (let d = Char.code s.[i + 1] in d >= lo && d <= hi) in
      if c = 0 then false
      else if c < 0x80 then go (i + 1)
      else if c >= 0xC2 && c <= 0xDF && cont 1 then go (i + 2)
      else if c = 0xE0 && second 0xA0 0xBF && cont 2 then go (i + 3)
      else if c = 0xED && second 0x80 0x9F && cont 2 then go (i + 3)
      else if ((c >= 0xE1 && c <= 0xEC) || c = 0xEE || c = 0xEF) && cont 1 && cont 2 then go (i + 3)
      else if c = 0xF0 && second 0x90 0xBF && cont 2 && cont 3 then go (i + 4)
      else if c = 0xF4 && second 0x80 0x8F && cont 2 && cont 3 then go (i + 4)
      else if c >= 0xF1 && c <= 0xF3 && cont 1 && cont 2 && cont 3 then go (i + 4)
      else false in
  go 0

(* bits per character of a string, by how often each byte occurs in it *)
let entropy (s : string) : float =
  let n = String.length s in
  if n = 0 then 0.0
  else begin
    let counts = Array.make 256 0 in
    String.iter (fun c -> counts.(Char.code c) <- counts.(Char.code c) + 1) s;
    Array.fold_left (fun acc c -> if c = 0 then acc else let p = float_of_int c /. float_of_int n in acc -. (p *. log p /. log 2.0)) 0.0 counts
  end

(* the longest run of characters with no blank in it, and the longest line *)
let longest_runs (s : string) : string * int =
  let best = ref "" and line = ref 0 and start = ref 0 and line_start = ref 0 in
  let n = String.length s in
  for i = 0 to n do
    let c = if i < n then s.[i] else '\n' in
    if c = ' ' || c = '\n' || c = '\t' then begin
      if i - !start > String.length !best then best := String.sub s !start (i - !start);
      start := i + 1
    end;
    if c = '\n' then begin
      if i - !line_start > !line then line := i - !line_start;
      line_start := i + 1
    end
  done;
  (!best, !line)

let edit_distance_le1 (a : string) (b : string) : bool =
  let la = String.length a and lb = String.length b in
  if a = b then false
  else if abs (la - lb) > 1 then false
  else begin
    (* skip what is the same at both ends; what is left differs by at most one edit *)
    let p = ref 0 in
    while !p < la && !p < lb && a.[!p] = b.[!p] do incr p done;
    let s = ref 0 in
    while !s < la - !p && !s < lb - !p && a.[la - 1 - !s] = b.[lb - 1 - !s] do incr s done;
    max (la - !p - !s) (lb - !p - !s) <= 1
  end

type review = { status : string; score : int; reasons : string list; widened : string list }

(* Automated review, stage 1 (section 3.8.7): deterministic checks and plain anomaly scores
   against the package's own history, and the fixed table that turns them into a status. No
   model is asked anything. *)
let review (r : Registry.t) ~(name : string) ~(entries : Tar.entry list) ~(caps : Caps.t) ~(deps : string list) ~(first : bool) ~(prev : Registry.info option) : review =
  let score = ref 0 and reasons = ref [] in
  let add n why = score := !score + n; reasons := why :: !reasons in
  let size = List.fold_left (fun a (e : Tar.entry) -> a + String.length e.data) 0 entries in
  List.iter (fun (e : Tar.entry) ->
      if Filename.extension e.path = ".stn" then begin
        let run, line = longest_runs e.data in
        if String.length run >= 120 && entropy run >= 4.0 then add 50 (Printf.sprintf "%s holds %d characters in a row that read as encoded data" e.path (String.length run));
        if line > 1000 then add 30 (Printf.sprintf "%s has a line of %d characters" e.path line)
      end) entries;
  let widened =
    match prev with
    | None ->
        if first && List.exists (fun other -> edit_distance_le1 name other) (Registry.names r) then
          add 60 (Printf.sprintf "the name is one edit away from %s" (String.concat ", " (List.filter (edit_distance_le1 name) (Registry.names r))));
        (* every earlier version is in quarantine: there is nothing cleared to compare with, and
           what this one can do is new *)
        if first then [] else Caps.widenings ~old:Caps.empty caps
    | Some p ->
        let before = Registry.caps r name p.version in
        (match Fsutil.read_file (Registry.archive_path r name p.version) with
         | gz -> (
             match Gzip.decompress gz with
             | Ok tar -> if String.length tar > 4096 && size > 4 * String.length tar then add 20 "the source is more than four times the size of the version before it"
             | Error _ -> ())
         | exception Sys_error _ -> ());
        let fresh = List.filter (fun d -> not (List.mem_assoc d (Lazy.force p.deps))) deps in
        if fresh <> [] then add (min 30 (10 * List.length fresh)) (Printf.sprintf "new dependencies: %s" (String.concat ", " fresh));
        Caps.widenings ~old:before caps in
  let level = if !score >= 80 then `Very_high else if !score >= 50 then `High else `Low in
  let status =
    match level, widened <> [] with
    | `Very_high, _ -> "quarantined"
    | `High, true -> "quarantined"
    | `High, false -> "queued"
    | `Low, true -> "flagged"
    | `Low, false -> "published" in
  { status; score = !score; reasons = List.rev !reasons; widened }

let has_tests (entries : Tar.entry list) : string list =
  List.filter_map (fun (e : Tar.entry) ->
      if Filename.extension e.path = ".stn" && List.exists (fun l -> String.length l > 6 && String.sub l 0 6 = "test \"") (String.split_on_char '\n' e.data)
      then Some e.path else None) entries

(* The registry's side of `starnite publish`: everything is worked out again from the archive,
   and nothing the uploader says is taken on trust. *)
let accept_upload ?(run_tests = true) (r : Registry.t) ~(gz : string) ~(claimed : Caps.t option) : Registry.info * review =
  let tar = match Gzip.decompress ~max_size:(2 * Store.max_total) gz with Ok t -> t | Error m -> Diag.fail "E1109" "the archive cannot be read: %s" m in
  let entries = match Tar.unpack ~max_size:Store.max_total ~max_entries:Store.max_files tar with Ok e -> e | Error m -> Diag.fail "E1109" "the archive cannot be read: %s" m in
  if not (Tar.is_canonical tar) then
    Diag.fail "E1109" "the archive is not in the canonical form: files only, sorted by name, with no dates or owners"
      ~help:"`starnite publish` writes it that way";
  List.iter (fun (e : Tar.entry) ->
      if not (Store.packaged e.path ~dir:false) || List.exists (fun d -> d = "vendor" || d = "target" || (d <> "" && d.[0] = '.')) (String.split_on_char '/' e.path) then
        Diag.fail "E1109" "the archive holds %s, which is not a file a package is made of" e.path
          ~help:"a package holds .stn, .toml, .md, .txt and .snap files, and its licence and readme";
      if not (valid_utf8 e.data) then Diag.fail "E1109" "%s is not text: a package holds source only, never binaries" e.path;
      if String.length e.data > Store.max_file then Diag.fail "E1109" "%s is too large" e.path) entries;
  let mtext = match List.find_opt (fun (e : Tar.entry) -> e.path = Manifest.file_name) entries with
    | Some e -> e.data
    | None -> Diag.fail "E1109" "the archive has no %s" Manifest.file_name in
  let m0 = Manifest.parse ~file:Manifest.file_name mtext in
  let name = m0.name and version = m0.version in
  let what = Printf.sprintf "%s %s" name (Semver.to_string version) in
  if m0.license = "" then Diag.fail "E1108" "%s names no license in its manifest" what;
  List.iter (fun (d : Manifest.dep) ->
      match d.source with
      | Manifest.Registry "default" -> ()
      | s -> Diag.fail "E1108" "%s depends on %s from %s; a package of a registry depends only on packages of that registry" what d.name (Manifest.source_text s)) m0.deps;
  if m0.grants <> None && not (List.exists (fun (e : Tar.entry) -> e.path = "main.stn") entries) then
    Diag.fail "E1120" "[grants] is for the manifest of an application, and %s has no main.stn" what;
  let existing = Registry.versions r name in
  if List.exists (fun (i : Registry.info) -> Semver.equal i.version version) existing then
    Diag.fail "E1108" "%s is already published, and a published version is never changed" what;
  let checksum = Sha256.string tar in
  (* build it where nothing but the archive and the registry can be seen *)
  let work = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "starnite-publish-%d-%s" (Unix.getpid ()) (String.sub checksum 0 12)) in
  Fsutil.rm_rf work;
  Fun.protect ~finally:(fun () -> Fsutil.rm_rf work) (fun () ->
      Store.extract entries work;
      let m = { (Manifest.read (Filename.concat work Manifest.file_name)) with registries = [ ("default", r.root) ]; dev_deps = [] } in
      (* with no lock, resolution gives the lowest versions the manifest allows: the build that
         must still work (section 3.8.5) *)
      let saved_locked = !locked in
      locked := false;
      let rl = Fun.protect ~finally:(fun () -> locked := saved_locked) (fun () -> relock ~write:false m ~mode:Keep ~accept:true) in
      let prog, imported =
        try
          let p, i = check_root ~strict:true m rl.lock ~with_dev:false in
          Cgen.check p;
          (p, i)
        with
        | Syntax.Error (code, l, msg) ->
            Diag.fail "E1108" "%s does not build with the lowest versions its manifest allows" what
              ~notes:[ Printf.sprintf "%s: %s (%s:%d:%d)" code msg (match Fsutil.relative_to ~base:(Fsutil.canonical work) l.file with Some f -> f | None -> l.file) l.line l.col ]
        | Syntax.Unsupported (msg, _) -> Diag.fail "E1108" "%s does not build: not supported yet: %s" what msg in
      let caps = caps_of prog name in
      (match claimed with
       | Some c when Caps.to_text c <> Caps.to_text caps ->
           Diag.fail "E1108" "the capability summary sent with %s is not the one its source gives" what
             ~notes:(List.map (fun l -> "the source: " ^ l) (Caps.widenings ~old:c caps) @ List.map (fun l -> "the upload: " ^ l) (Caps.widenings ~old:caps c))
       | _ -> ());
      let api = api_of ~dir:(Fsutil.canonical work) prog imported name in
      (* tests run on the registry's side, each file a program of its own (section 3.8.5) *)
      let tests = has_tests entries in
      if (not (Caps.is_pure caps)) && tests = [] then
        Diag.fail "E1114" "%s performs %s and has no tests" what (String.concat ", " (List.sort_uniq compare (List.concat_map snd caps.Caps.fns)))
          ~help:"a package with an effect is published with tests that reach it";
      Unix.putenv "STARNITE_REGISTRY" r.root;
      (* A test is a program, and a program can read and write files. Until tests can be run with
         recording I/O handlers (section 3.8.4, with milestone 4) there is no sandbox to run a
         stranger's tests in: the tests of an archive made elsewhere are run only when asked. *)
      if tests <> [] && not run_tests then
        note "note: the tests of %s were not run: an archive made elsewhere is run only with --run-tests, since there is no sandbox yet" what;
      if run_tests then List.iter (fun t ->
          let status, out = Fsutil.capture ~cwd:work [ Sys.executable_name; "test"; t ] in
          if status <> 0 then
            Diag.fail "E1108" "the tests of %s fail in %s" what t
              ~notes:(List.filter (fun l -> String.length l >= 4 && String.sub l 0 4 = "FAIL") (String.split_on_char '\n' out))) tests;
      (* semantic versioning: against the version just below, among those it can stand in for *)
      let same_class = List.filter (fun (i : Registry.info) -> Semver.compat i.version = Semver.compat version && Semver.compare i.version version < 0 && not (List.mem "quarantined" i.flags)) existing in
      let prev = match List.rev same_class with p :: _ -> Some p | [] -> None in
      (match prev with
       | Some p -> (
           match Registry.api r name p.version with
           | Some old ->
               let breaks = breaking_changes ~old api in
               if breaks <> [] then
                 Diag.fail "E1112" "%s breaks what %s %s exports, and its version says it does not" what name (Semver.to_string p.version) ~notes:breaks
                   ~help:(Printf.sprintf "publish it as %s" (Semver.to_string (Semver.next_breaking version)))
           | None -> ())
       | None -> ());
      (* what the review compares with: the last version below this one that is not held in
         quarantine, so that sending a refused upload again as the next version changes nothing *)
      let below = match List.rev (List.filter (fun (i : Registry.info) -> Semver.compare i.version version < 0 && not (List.mem "quarantined" i.flags)) existing) with p :: _ -> Some p | [] -> None in
      let deps = List.map (fun (d : Manifest.dep) -> (d.name, Option.get d.req)) m0.deps in
      let rv = review r ~name ~entries ~caps ~deps:(List.map fst deps) ~first:(existing = []) ~prev:below in
      let flags = match rv.status with "published" -> [] | s -> [ s ] in
      let info = { Registry.version; checksum; size = String.length gz; flags; deps = Lazy.from_val deps } in
      let meta =
        [ ("review", rv.status); ("score", string_of_int rv.score); ("tests", string_of_int (List.length tests)); ("tests-run", string_of_bool (run_tests && tests <> [])) ]
        @ List.map (fun x -> ("reason", x)) rv.reasons @ List.map (fun x -> ("widened", x)) rv.widened in
      Registry.add r ~name ~info ~archive:gz ~caps ~api ~meta ~who:(who ()) ~date:(today ());
      (info, rv))

(* ---------- publish, yank ---------- *)

let human_size n = if n < 1024 then Printf.sprintf "%d B" n else if n < 1024 * 1024 then Printf.sprintf "%.1f KiB" (float_of_int n /. 1024.0) else Printf.sprintf "%.1f MiB" (float_of_int n /. 1048576.0)

let publish (o : opts) =
  let reg_of (m : Manifest.t option) =
    let name = Option.value o.reg ~default:"default" in
    match m with
    | Some m -> registry m name
    | None -> (
        match Sys.getenv_opt "STARNITE_REGISTRY" with
        | Some loc when name = "default" && loc <> "" -> Registry.open_ ~name loc
        | _ -> Registry.open_ ~name name) in
  let gz, claimed, r, label =
    match o.archive with
    | Some file ->
        (* an archive made elsewhere, as it would reach a registry over a network *)
        let m = Option.map Manifest.read (Manifest.find_above (Sys.getcwd ())) in
        (Fsutil.read_file file, None, reg_of m, file)
    | None ->
        let root = root_manifest () in
        let entries, skipped = Store.package_files root.dir in
        let tar = Store.pack_entries entries in
        let gz = Gzip.compress tar in
        let what = Printf.sprintf "%s %s" root.name (Semver.to_string root.version) in
        Printf.printf "packaged %s: %d file%s, %s (%s compressed)\n" what (List.length entries) (if List.length entries = 1 then "" else "s")
          (human_size (String.length tar)) (human_size (String.length gz));
        if skipped <> [] then
          note "note: left out, as not part of a package: %s%s" (String.concat ", " (List.filteri (fun i _ -> i < 8) skipped)) (if List.length skipped > 8 then ", ..." else "");
        if o.dry then begin
          List.iter (fun (e : Tar.entry) -> Printf.printf "  %s\n" e.path) entries;
          print_endline "nothing was published (--dry-run)";
          exit 0
        end;
        (gz, None, reg_of (Some root), what) in
  ignore claimed;
  let info, rv = accept_upload ~run_tests:(o.archive = None || o.run_tests) r ~gz ~claimed:None in
  ignore label;
  (match rv.status with
   | "published" -> Printf.printf "published %s to the registry '%s'\n" (Semver.to_string info.version) r.name
   | "flagged" -> Printf.printf "published %s to the registry '%s', flagged: it can do more than the version before it\n" (Semver.to_string info.version) r.name
   | "queued" -> Printf.printf "published %s to the registry '%s', and queued for review\n" (Semver.to_string info.version) r.name
   | _ -> Printf.printf "%s is held in quarantine by the registry '%s': it cannot be resolved until reviewers clear it\n" (Semver.to_string info.version) r.name);
  List.iter (fun l -> Printf.printf "  %s\n" l) (rv.widened @ rv.reasons);
  Printf.printf "checksum %s\n" info.checksum

let yank (o : opts) (spec : string) =
  let root = Option.map Manifest.read (Manifest.find_above (Sys.getcwd ())) in
  let name, v = match String.index_opt spec '@', root with
    | Some i, _ -> (String.sub spec 0 i, String.sub spec (i + 1) (String.length spec - i - 1))
    | None, Some m -> (m.name, spec)
    | None, None -> Diag.fail "E1100" "say which package: starnite yank <package>@<version>" in
  let version = match Semver.parse v with Some v -> v | None -> Diag.fail "E1100" "'%s' is not a version" v in
  let rname = Option.value o.reg ~default:"default" in
  let r = match root with
    | Some m -> registry m rname
    | None -> (match Sys.getenv_opt "STARNITE_REGISTRY" with Some loc when loc <> "" -> Registry.open_ ~name:rname loc | _ -> Diag.fail "E1115" "no registry is known by the name '%s'" rname) in
  Registry.set_flag r ~name ~version ~flag:"yanked" ~on:(not o.undo) ~who:(who ()) ~date:(today ());
  Printf.printf "%s %s %s: %s\n" name (Semver.to_string version) (if o.undo then "is no longer yanked" else "is yanked")
    (if o.undo then "new resolutions can choose it again" else "new resolutions pass it over, and lock files that have it still build")

(* ---------- audit, verify ---------- *)

let audit () =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let found = ref 0 in
  let by_registry = Hashtbl.create 2 in
  List.iter (fun (e : Lockfile.entry) ->
      match e.source with
      | Manifest.Registry reg ->
          let advs = match Hashtbl.find_opt by_registry reg with Some a -> a | None -> let a = Registry.advisories (registry root reg) in Hashtbl.replace by_registry reg a; a in
          List.iter (fun (a : Registry.advisory) ->
              if a.apkg = e.name && Semver.in_range a.arange e.version then begin
                incr found;
                Printf.printf "%s  %s  %s\n  affects %s\n" (entry_text e) a.aid a.asummary (String.trim a.arange.text)
              end) advs
      | _ -> ()) lock.packages;
  if !found = 0 then Printf.printf "no advisories for the %d locked package%s\n" (List.length lock.packages) (if List.length lock.packages = 1 then "" else "s")
  else begin Printf.printf "%d advisor%s\n" !found (if !found = 1 then "y" else "ies"); exit 1 end

let verify () =
  let root = root_manifest () in
  let lock = ensure_lock root in
  let bad = ref [] and checked = ref 0 in
  let logs = Hashtbl.create 2 in
  List.iter (fun (e : Lockfile.entry) ->
      let what = entry_text e in
      let problem fmt = Printf.ksprintf (fun m -> bad := (what ^ ": " ^ m) :: !bad) fmt in
      match e.source with
      | Manifest.Path _ -> ()
      | src ->
          incr checked;
          (* the source the build reads, hashed again *)
          (match locate root e with
           | dir ->
               let got = match src with Manifest.Git _ -> snd (Store.pack_tree dir) | _ -> Store.tree_checksum dir in
               if got <> e.checksum then problem "the source in %s does not match the checksum in starnite.lock" dir
           | exception Diag.Error d -> problem "%s" d.msg);
          (match src with
           | Manifest.Registry reg -> (
               match registry root reg with
               | r ->
                   (match Registry.find r e.name e.version with
                    | Some i when i.checksum = e.checksum -> ()
                    | Some _ -> problem "the registry '%s' now gives another checksum for it" reg
                    | None -> problem "the registry '%s' no longer has it" reg);
                   let log = match Hashtbl.find_opt logs reg with Some l -> l | None -> let l = Registry.log_read r in Hashtbl.replace logs reg l; l in
                   (match log with
                    | Error m -> problem "the log of the registry '%s' is broken: %s" reg m
                    | Ok entries ->
                        if not (List.exists (fun (l : Registry.log_entry) -> l.action = "publish" && l.lname = e.name && l.lversion = Semver.to_string e.version && l.lchecksum = e.checksum) entries) then
                          problem "the log of the registry '%s' has no record of its publication" reg)
               | exception Diag.Error d -> problem "%s" d.msg)
           | _ -> ())) lock.packages;
  if !bad = [] then begin
    Printf.printf "verified %d package%s: every checksum matches, and the registry's log records each one\n" !checked (if !checked = 1 then "" else "s");
    note "note: uploads are not signed yet, so no signature was checked"
  end else
    Diag.fail "E1104" "%d of %d locked packages did not verify" (List.length !bad) !checked ~notes:(List.rev !bad)

(* ---------- the command line ---------- *)

let run (cmd : string) (args : string list) : unit =
  let o, pos = parse_args args in
  match cmd, pos with
  | "new", [ name ] ->
      if Sys.file_exists name then Diag.fail "E1100" "%s is there already" name;
      scaffold name name;
      Printf.printf "created the package %s in %s/\n" name name
  | "init", [] ->
      let name = String.lowercase_ascii (Filename.basename (Sys.getcwd ())) in
      let name = String.map (fun c -> if c = '-' || c = '.' || c = ' ' then '_' else c) name in
      scaffold "." name;
      Printf.printf "created the package %s here\n" name
  | "add", [ spec ] -> add o spec
  | "remove", [ name ] -> remove name
  | "update", names -> update o names
  | "tree", [] -> tree o
  | "deps", [] -> deps ()
  | "fetch", [] -> fetch ()
  | "vendor", [] -> vendor ()
  | "publish", [] -> publish o
  | "yank", [ v ] -> yank o v
  | "audit", [] -> audit ()
  | "verify", [] -> verify ()
  | "registry", [ "init"; dir ] -> Registry.create dir; Printf.printf "made an empty registry in %s\n" dir
  | "registry", [ "pack"; dir; out ] ->
      (* every file of a directory as an archive, whatever it is: what an uploader that is not
         `starnite publish` could send, for trying a registry's checks *)
      let entries = List.map (fun (rel, _) -> { Tar.path = rel; data = Fsutil.read_file (Filename.concat dir rel); exec = false }) (Fsutil.walk dir) in
      Fsutil.write_atomic out (Gzip.compress (Store.pack_entries entries));
      Printf.printf "packed %d files into %s\n" (List.length entries) out
  | _ -> fail_usage "`starnite %s` was given arguments it does not take" cmd

let main (cmd : string) (args : string list) : int =
  try run cmd args; 0 with
  | Diag.Error d -> prerr_string (Diag.to_text d); 1
  | Syntax.Error (code, l, msg) ->
      Printf.eprintf "error[%s]: %s\n  --> %s:%d:%d\n" code msg l.file l.line l.col; 1
  | Syntax.Unsupported (msg, _) -> Printf.eprintf "error: not supported yet: %s\n" msg; 1
  | Sys_error m -> Printf.eprintf "error: %s\n" m; 1
  | Stack_overflow -> prerr_endline "error[E1100]: a file is nested too deeply to be read"; 1
  | Unix.Unix_error (e, f, a) -> Printf.eprintf "error: %s: %s %s\n" (Unix.error_message e) f a; 1
