(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Where the source of packages is kept on this machine, and how it gets there.

   The archive of a package is the canonical tar of its files (Tar.pack): the bytes depend on the
   names and contents of the files and on nothing else, so the checksum of a lock file can be
   worked out again from a source tree. That is how `starnite verify` checks the cache and
   vendor/ without keeping a second copy of every archive: the cache holds each tree once. *)

(* What of a package's directory goes into its archive: source, the manifest, and the texts that
   go with them. Anything else is left out, so that a build's output or a stray secret is never
   published by accident. *)
let text_extensions = [ ".stn"; ".toml"; ".md"; ".txt"; ".snap" ]
let text_names = [ "LICENSE"; "LICENCE"; "NOTICE"; "README"; "COPYING"; "AUTHORS"; "CHANGELOG" ]

let packaged (rel : string) ~(dir : bool) : bool =
  let base = Filename.basename rel in
  if base = "" || base.[0] = '.' then false
  else if dir then not (rel = "vendor" || rel = "target")
  else if rel = Lockfile.file_name then false
  else
    List.mem (Filename.extension base) text_extensions
    || List.exists (fun n -> base = n || (String.length base > String.length n && String.sub base 0 (String.length n + 1) = n ^ "-")) text_names

let max_file = 4 * 1024 * 1024
let max_total = 64 * 1024 * 1024
let max_files = 10_000

(* the files of the package in [root], and the names that were left out *)
let package_files (root : string) : Tar.entry list * string list =
  let skipped = ref [] in
  let files = Fsutil.walk root
      ~keep:(fun rel ~dir -> if packaged rel ~dir then true else begin (if not (dir && (Filename.basename rel).[0] = '.') then skipped := rel :: !skipped); false end)
      ~other:(fun rel -> skipped := rel :: !skipped) in
  if List.length files > max_files then Diag.fail "E1109" "the package in %s has more than %d files" root max_files;
  let total = ref 0 in
  let entries = List.map (fun (rel, _) ->
      let data = Fsutil.read_file (Filename.concat root rel) in
      if String.length data > max_file then Diag.fail "E1109" "%s is larger than %d MiB, the most a file of a package can be" rel (max_file / 1024 / 1024);
      total := !total + String.length data;
      if !total > max_total then Diag.fail "E1109" "the package in %s is larger than %d MiB" root (max_total / 1024 / 1024);
      { Tar.path = rel; data; exec = false }) files in
  (entries, List.rev !skipped)

let pack_entries (entries : Tar.entry list) : string =
  match Tar.pack entries with Ok tar -> tar | Error m -> Diag.fail "E1109" "the package cannot be archived: %s" m

(* the archive of a source tree, before compression, and its checksum *)
let pack_tree (root : string) : string * string =
  let entries, _ = package_files root in
  let tar = pack_entries entries in
  (tar, Sha256.string tar)

(* the checksum a tree of exactly these files has: every file, whatever its name *)
let tree_checksum (root : string) : string =
  let files = Fsutil.walk root in
  let entries = List.map (fun (rel, _) -> { Tar.path = rel; data = Fsutil.read_file (Filename.concat root rel); exec = false }) files in
  Sha256.string (pack_entries entries)

(* ---------- the cache ---------- *)

let cache_root () : string =
  match Sys.getenv_opt "STARNITE_CACHE" with
  | Some d when d <> "" -> d
  | _ -> (
      match Sys.getenv_opt "XDG_CACHE_HOME" with
      | Some d when d <> "" -> Filename.concat d "starnite"
      | _ -> (
          match Sys.getenv_opt "HOME" with
          | Some h when h <> "" -> Filename.concat (Filename.concat h ".cache") "starnite"
          | _ -> Filename.concat (Filename.get_temp_dir_name ()) "starnite-cache"))

(* the tree of a version: the checksum is part of the name, so two registries that give one name
   and version to different sources never share a tree *)
let src_dir name (v : Semver.t) (checksum : string) : string =
  Filename.concat (Filename.concat (cache_root ()) "src") (Printf.sprintf "%s-%s-%s" name (Semver.to_string v) (String.sub checksum 0 12))

(* The entries of an archive as it came from a registry, checked against the checksum the lock
   or the index gives. A mismatch is a hard error (section 3.8.3). *)
let open_archive ~(what : string) ~(checksum : string) (gz : string) : Tar.entry list =
  let tar = match Gzip.decompress ~max_size:(2 * max_total) gz with
    | Ok t -> t
    | Error m -> Diag.fail "E1109" "the archive of %s cannot be read: %s" what m in
  let got = Sha256.string tar in
  if got <> checksum then
    Diag.fail "E1104" "the archive of %s does not match its checksum" what
      ~notes:[ "expected " ^ checksum; "found    " ^ got ]
      ~help:"the archive was changed after the checksum was recorded; do not use it";
  let entries = match Tar.unpack ~max_size:max_total ~max_entries:max_files tar with
    | Ok e -> e
    | Error m -> Diag.fail "E1109" "the archive of %s cannot be read: %s" what m in
  (* a file may not also be a directory of another *)
  let rec clash = function
    | (a : Tar.entry) :: ((b : Tar.entry) :: _ as rest) ->
        if String.length b.path > String.length a.path && String.sub b.path 0 (String.length a.path + 1) = a.path ^ "/" then
          Diag.fail "E1109" "the archive of %s holds %s both as a file and as a directory" what a.path;
        clash rest
    | _ -> () in
  clash entries;
  entries

(* write the entries under [dir], which must not be there yet: the tree appears whole or not at all *)
let extract (entries : Tar.entry list) (dir : string) =
  if not (Sys.file_exists dir) then begin
    let tmp = Fsutil.temp_beside dir in
    Fsutil.mkdirs tmp;
    (try
       let made = Hashtbl.create 16 in
       List.iter (fun (e : Tar.entry) ->
           if not (Tar.safe_path e.path) then Diag.fail "E1109" "the archive names a file it may not: %s" (String.escaped e.path);
           let d = Filename.dirname e.path in
           if d <> "." && not (Hashtbl.mem made d) then begin Fsutil.mkdirs (Filename.concat tmp d); Hashtbl.replace made d () end;
           Fsutil.write_file (Filename.concat tmp e.path) e.data) entries;
       (try Sys.rename tmp dir with Sys_error _ when Sys.file_exists dir -> Fsutil.rm_rf tmp)
     with e -> Fsutil.rm_rf tmp; raise e)
  end

(* the tree of a version from a registry, fetched into the cache when it is not there *)
let fetch ~(offline : bool) (r : Registry.t) name (v : Semver.t) (checksum : string) : string =
  let dir = src_dir name v checksum in
  if Sys.file_exists dir then dir
  else begin
    let what = Printf.sprintf "%s %s" name (Semver.to_string v) in
    if offline then Diag.fail "E1106" "%s is not in the cache, and --offline reads nothing else" what ~help:"run `starnite fetch` while the registry can be reached";
    let gz = try Fsutil.read_file (Registry.archive_path r name v) with Sys_error _ ->
      Diag.fail "E1103" "the registry '%s' has no archive of %s" r.Registry.name what in
    extract (open_archive ~what ~checksum gz) dir;
    dir
  end

(* ---------- git ---------- *)

let git_dir (url : string) (rev : string) : string =
  Filename.concat (Filename.concat (cache_root ()) "git") (String.sub (Sha256.string url) 0 16 ^ "-" ^ rev)

(* the tree of a commit: fetched once, by the commit's own name, and kept *)
let git_checkout ~(offline : bool) (url : string) (rev : string) : string =
  let dir = git_dir url rev in
  if Sys.file_exists dir then dir
  else begin
    if offline then Diag.fail "E1106" "the commit %s of %s is not in the cache, and --offline reads nothing else" rev url;
    (* an url is given to git as an argument: one that starts with '-' would be read as an option *)
    if url = "" || url.[0] = '-' then Diag.fail "E1107" "'%s' is not the address of a git repository" url;
    let tmp = Fsutil.temp_beside dir in
    Fsutil.mkdirs tmp;
    let git args = Fsutil.run ~cwd:tmp ~quiet:true ("git" :: "-c" :: "protocol.ext.allow=never" :: "-c" :: "core.hooksPath=/dev/null" :: args) in
    let ok =
      git [ "init"; "-q" ] = 0
      && (git [ "fetch"; "-q"; "--depth"; "1"; "--"; url; rev ] = 0 || git [ "fetch"; "-q"; "--"; url ] = 0)
      && git [ "-c"; "advice.detachedHead=false"; "checkout"; "-q"; rev; "--" ] = 0 in
    if not ok then begin
      Fsutil.rm_rf tmp;
      Diag.fail "E1107" "the commit %s of %s cannot be fetched" rev url
    end;
    (* the history is not needed again: the tree is named by its commit *)
    Fsutil.rm_rf (Filename.concat tmp ".git");
    (try Sys.rename tmp dir with Sys_error _ when Sys.file_exists dir -> Fsutil.rm_rf tmp);
    dir
  end
