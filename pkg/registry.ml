(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* A registry as a tree of files (section 3.8.5), which a directory holds and any server of
   static files could serve:

     registry.toml                      format = 1
     index/<ab>/<name>                  one line per version, oldest first
     pkg/<name>/<name>-<version>.tar.gz the archive: source only
     pkg/<name>/<name>-<version>.caps   its capability summary (Caps.to_text)
     pkg/<name>/<name>-<version>.api    its exported items, for the semantic-versioning check
     pkg/<name>/<name>-<version>.meta   what the registry recorded when it took the version
     advisories                         one line per advisory
     log                                every publish and yank, each line chained to the one before

   An index line is `version TAB checksum TAB size TAB flags TAB dependencies`: the checksum is the
   SHA-256 of the archive before compression, the size that of the compressed file, flags is `-`
   or some of yanked, quarantined, queued and flagged with commas, and each dependency is
   `name constraint`, with `;` between them. Resolution reads the index files of the packages
   it meets and nothing else. *)

type info = {
  version : Semver.t;
  checksum : string;
  size : int;
  flags : string list;
  deps : (string * Semver.constr) list;
}

type t = { name : string; root : string; cache : (string, info list) Hashtbl.t }

let known_flags = [ "yanked"; "quarantined"; "queued"; "flagged" ]

(* hidden from a new resolution (section 3.8.5, 3.8.7) *)
let hidden (i : info) = List.mem "yanked" i.flags || List.mem "quarantined" i.flags

let marker root = Filename.concat root "registry.toml"

let create (root : string) =
  Fsutil.mkdirs root;
  if not (Sys.file_exists (marker root)) then Fsutil.write_atomic (marker root) "# A Starnite registry (section 3.8.5).\nformat = 1\n"

let open_ ~(name : string) (location : string) : t =
  let root =
    if String.length location > 7 && String.sub location 0 7 = "file://" then String.sub location 7 (String.length location - 7) else location in
  if String.length root > 8 && (String.sub root 0 7 = "http://" || String.sub root 0 8 = "https://") then
    Diag.fail "E1115" "the registry '%s' is at %s, and this starnite reads a registry only from a directory" name location;
  (match Toml.parse (Fsutil.read_file (marker root)) with
   | t -> (match Toml.get t "format" with
       | Some (Toml.Int 1) -> ()
       | _ -> Diag.fail ~file:(marker root) "E1100" "the registry '%s' is of a format this starnite does not read" name)
   | exception Sys_error _ -> Diag.fail "E1115" "the registry '%s' is not at %s: there is no registry.toml there" name root
   | exception Toml.Error (line, m) -> Diag.fail ~file:(marker root) ~line "E1100" "%s" m);
  { name; root; cache = Hashtbl.create 64 }

let shard name = if String.length name >= 2 then String.sub name 0 2 else name ^ "_"
let index_path r name = Filename.concat (Filename.concat (Filename.concat r.root "index") (shard name)) name
let pkg_dir r name = Filename.concat (Filename.concat r.root "pkg") name
let file_of r name (v : Semver.t) ext = Filename.concat (pkg_dir r name) (Printf.sprintf "%s-%s.%s" name (Semver.to_string v) ext)
let archive_path r name v = file_of r name v "tar.gz"

let parse_line ~file ~line (l : string) : info =
  let bad () = Diag.fail ~file ~line "E1100" "this line of the registry's index cannot be read" in
  match String.split_on_char '\t' l with
  | [ v; checksum; size; flags; deps ] ->
      let version = match Semver.parse v with Some v -> v | None -> bad () in
      if not (Lockfile.is_hex64 checksum) then bad ();
      let size = match int_of_string_opt size with Some n when n >= 0 -> n | _ -> bad () in
      let flags = if flags = "-" then [] else String.split_on_char ',' flags in
      if not (List.for_all (fun f -> List.mem f known_flags) flags) then bad ();
      let deps =
        if deps = "" then []
        else List.map (fun d ->
            match String.index_opt d ' ' with
            | Some i -> (
                let n = String.sub d 0 i in
                if not (Manifest.name_ok n) then bad ();
                match Semver.parse_constraint (String.sub d (i + 1) (String.length d - i - 1)) with
                | Ok c -> (n, c)
                | Error _ -> bad ())
            | None -> bad ()) (String.split_on_char ';' deps) in
      { version; checksum; size; flags; deps }
  | _ -> bad ()

let line_of (i : info) : string =
  Printf.sprintf "%s\t%s\t%d\t%s\t%s" (Semver.to_string i.version) i.checksum i.size
    (if i.flags = [] then "-" else String.concat "," i.flags)
    (String.concat ";" (List.map (fun (n, (c : Semver.constr)) -> n ^ " " ^ String.trim c.text) i.deps))

(* the versions of a package, lowest first; none when the registry has no such package *)
let versions (r : t) (name : string) : info list =
  match Hashtbl.find_opt r.cache name with
  | Some l -> l
  | None ->
      let l =
        if not (Manifest.name_ok name) then []
        else
          let file = index_path r name in
          match Fsutil.read_file file with
          | exception Sys_error _ -> []
          | text ->
              let n = ref 0 in
              let infos = List.filter_map (fun l -> incr n; if l = "" then None else Some (parse_line ~file ~line:!n l)) (String.split_on_char '\n' text) in
              List.stable_sort (fun a b -> Semver.compare a.version b.version) infos in
      Hashtbl.replace r.cache name l;
      l

let find (r : t) name (v : Semver.t) = List.find_opt (fun i -> Semver.equal i.version v) (versions r name)

let read_opt f = try Some (Fsutil.read_file f) with Sys_error _ -> None

let caps (r : t) name v : Caps.t =
  match read_opt (file_of r name v "caps") with
  | None -> Caps.empty
  | Some s -> (match Caps.of_text s with Ok c -> c | Error m -> Diag.fail ~file:(file_of r name v "caps") "E1100" "%s" m)

let api (r : t) name v : string option = read_opt (file_of r name v "api")

(* key=value lines *)
let meta (r : t) name v : (string * string) list =
  match read_opt (file_of r name v "meta") with
  | None -> []
  | Some s -> List.filter_map (fun l -> match String.index_opt l '=' with
      | Some i -> Some (String.sub l 0 i, String.sub l (i + 1) (String.length l - i - 1))
      | None -> None) (String.split_on_char '\n' s)

type advisory = { apkg : string; arange : Semver.constr; aid : string; asummary : string }

(* `package TAB versions TAB id TAB summary`; a line that cannot be read is passed over, since an
   advisory warns and must not stop a build *)
let advisories (r : t) : advisory list =
  match read_opt (Filename.concat r.root "advisories") with
  | None -> []
  | Some s ->
      List.filter_map (fun l ->
          match String.split_on_char '\t' l with
          | [ p; range; id; summary ] -> (match Semver.parse_constraint range with Ok c -> Some { apkg = p; arange = c; aid = id; asummary = summary } | Error _ -> None)
          | _ -> None) (String.split_on_char '\n' s)

(* every package name the registry has *)
let names (r : t) : string list =
  let idx = Filename.concat r.root "index" in
  let shards = try Sys.readdir idx with Sys_error _ -> [||] in
  Array.sort compare shards;
  List.concat_map (fun s -> let fs = try Sys.readdir (Filename.concat idx s) with Sys_error _ -> [||] in Array.sort compare fs; Array.to_list fs) (Array.to_list shards)

(* ---------- writing ---------- *)

(* One writer at a time: a publish reads the index and the end of the log before it adds to them. *)
let with_lock (r : t) (f : unit -> 'a) : 'a =
  let fd = Unix.openfile (Filename.concat r.root ".lock") [ Unix.O_RDWR; Unix.O_CREAT ] 0o644 in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () -> Unix.lockf fd Unix.F_LOCK 0; f ())

let zero_hash = String.make 64 '0'

let log_path r = Filename.concat r.root "log"

(* the last line of a file, read from its end *)
let last_line (file : string) : string option =
  match open_in_bin file with
  | exception Sys_error _ -> None
  | ic ->
      Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
          let len = in_channel_length ic in
          let rec from back =
            let start = max 0 (len - back) in
            seek_in ic start;
            let s = really_input_string ic (len - start) in
            let s = if s <> "" && s.[String.length s - 1] = '\n' then String.sub s 0 (String.length s - 1) else s in
            match String.rindex_opt s '\n' with
            | Some i -> Some (String.sub s (i + 1) (String.length s - i - 1))
            | None -> if start = 0 then (if s = "" then None else Some s) else from (back * 4) in
          from 1024)

(* A line of the log is `number TAB action TAB package TAB version TAB checksum TAB who TAB date TAB hash`,
   where hash is the SHA-256 of the hash of the line before it and the rest of this line: a line
   cannot be changed or taken out without every line after it changing. *)
let log_append (r : t) ~action ~name ~version ~checksum ~who ~date =
  let seq, prev =
    match last_line (log_path r) with
    | None -> (1, zero_hash)
    | Some l -> (
        match String.split_on_char '\t' l with
        | [ n; _; _; _; _; _; _; h ] -> ((try int_of_string n + 1 with Failure _ -> 1), h)
        | _ -> Diag.fail ~file:(log_path r) "E1100" "the last line of the registry's log cannot be read") in
  let clean s = String.map (fun c -> if c = '\t' || c = '\n' || c = '\r' then ' ' else c) s in
  let body = Printf.sprintf "%d\t%s\t%s\t%s\t%s\t%s\t%s" seq action name version checksum (clean who) (clean date) in
  let line = body ^ "\t" ^ Sha256.string (prev ^ "\n" ^ body) ^ "\n" in
  Out_channel.with_open_gen [ Open_wronly; Open_creat; Open_append; Open_binary ] 0o644 (log_path r) (fun oc -> output_string oc line)

type log_entry = { action : string; lname : string; lversion : string; lchecksum : string; who : string; date : string }

(* the entries of the log, after checking the chain; Error says the first line that breaks it *)
let log_read (r : t) : (log_entry list, string) result =
  match read_opt (log_path r) with
  | None -> Ok []
  | Some text ->
      let prev = ref zero_hash and n = ref 0 and out = ref [] and bad = ref None in
      List.iter (fun l ->
          if l <> "" && !bad = None then begin
            incr n;
            match String.split_on_char '\t' l with
            | [ seq; action; lname; lversion; lchecksum; who; date; h ] ->
                let body = String.sub l 0 (String.length l - 65) in
                if seq <> string_of_int !n || h <> Sha256.string (!prev ^ "\n" ^ body) then bad := Some (Printf.sprintf "line %d of the log does not follow from the line before it" !n)
                else begin prev := h; out := { action; lname; lversion; lchecksum; who; date } :: !out end
            | _ -> bad := Some (Printf.sprintf "line %d of the log cannot be read" !n)
          end) (String.split_on_char '\n' text);
      match !bad with Some m -> Error m | None -> Ok (List.rev !out)

let write_index (r : t) name (infos : info list) =
  Fsutil.write_atomic (index_path r name) (String.concat "" (List.map (fun i -> line_of i ^ "\n") infos));
  Hashtbl.remove r.cache name

(* Add a version. The files of a version are written before the index names it, so a reader never
   finds a version whose archive is not there, and a version that is there is never written again. *)
let add (r : t) ~name ~(info : info) ~(archive : string) ~(caps : Caps.t) ~(api : string) ~(meta : (string * string) list) ~who ~date =
  with_lock r (fun () ->
      Hashtbl.remove r.cache name;
      let old = versions r name in
      if List.exists (fun i -> Semver.equal i.version info.version) old then
        Diag.fail "E1108" "%s %s is already published, and a published version is never changed" name (Semver.to_string info.version);
      Fsutil.mkdirs (pkg_dir r name);
      Fsutil.write_atomic (archive_path r name info.version) archive;
      if not (Caps.is_pure caps) then Fsutil.write_atomic (file_of r name info.version "caps") (Caps.to_text caps);
      Fsutil.write_atomic (file_of r name info.version "api") api;
      if meta <> [] then Fsutil.write_atomic (file_of r name info.version "meta") (String.concat "" (List.map (fun (k, v) -> k ^ "=" ^ v ^ "\n") meta));
      write_index r name (old @ [ info ]);
      log_append r ~action:"publish" ~name ~version:(Semver.to_string info.version) ~checksum:info.checksum ~who ~date)

let set_flag (r : t) ~name ~(version : Semver.t) ~(flag : string) ~(on : bool) ~who ~date =
  with_lock r (fun () ->
      Hashtbl.remove r.cache name;
      let old = versions r name in
      match List.find_opt (fun i -> Semver.equal i.version version) old with
      | None -> Diag.fail "E1103" "%s %s is not in the registry '%s'" name (Semver.to_string version) r.name
      | Some cur ->
          let has = List.mem flag cur.flags in
          if has <> on then begin
            let flags = if on then List.sort compare (flag :: cur.flags) else List.filter (fun f -> f <> flag) cur.flags in
            write_index r name (List.map (fun i -> if Semver.equal i.version version then { i with flags } else i) old);
            log_append r ~action:((if on then "" else "un") ^ flag) ~name ~version:(Semver.to_string version) ~checksum:cur.checksum ~who ~date
          end)
