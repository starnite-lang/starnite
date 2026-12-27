(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* A registry as a tree of files (section 3.8.5), which a directory holds and any server of
   static files could serve:

     registry.toml                      format = 1
     index/<ab>/<name>                  one line per version, oldest first
     pkg/<name>/<name>-<version>.tar.gz the archive: source only
     pkg/<name>/<name>-<version>.meta   what the registry recorded when it took the version, as
                                        key=value lines; then, after a line [caps], its capability
                                        summary (Caps.to_text), and after a line [api] its exported
                                        items, for the semantic-versioning check. One file, since
                                        each small file takes a whole block of a disk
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
  deps : (string * Semver.constr) list Lazy.t;   (* read when the version is looked into, which most never are *)
}

(* The index of one package as it is in its file: the text, where each line starts and stops,
   and the version of each line, lowest first. A resolution reads the index of every package
   it meets and looks into a few versions of each, so the rest of a line is read only when
   it is asked for (info_at, hidden_at, deps_at). *)
type index = { ifile : string; text : string; start : int array; stop : int array; vs : Semver.t array }

let no_index = { ifile = ""; text = ""; start = [||]; stop = [||]; vs = [||] }

type t = { name : string; root : string; cache : (string, index) Hashtbl.t }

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

(* the first [ch] of [l] at or after [off] and before [stop] *)
let index_until (l : string) (off : int) (stop : int) (ch : char) : int option =
  let i = ref off in
  while !i < stop && String.unsafe_get l !i <> ch do incr i done;
  if !i < stop then Some !i else None

(* A registry has many requirements and few different constraints: each is read once. *)
let constraints : (string, Semver.constr) Hashtbl.t = Hashtbl.create 256

let constraint_of (text : string) : Semver.constr option =
  match Hashtbl.find_opt constraints text with
  | Some c -> Some c
  | None -> (
      match Semver.parse_constraint text with
      | Ok c ->
          if Hashtbl.length constraints >= 8192 then Hashtbl.reset constraints;
          Hashtbl.replace constraints text c;
          Some c
      | Error _ -> None)

(* one line of an index, which is the bytes of [l] from [off] to [stop]; read in place, since a
   resolution reads every version of every package it meets and looks into few of them *)
let parse_span ~file ~line (l : string) (off : int) (stop : int) : info =
  let bad () = Diag.fail ~file ~line "E1100" "this line of the registry's index cannot be read" in
  if off < 0 || stop > String.length l || off > stop then bad ();
  let tab from = match index_until l from stop '\t' with Some i -> i | None -> bad () in
  let t1 = tab off in
  let t2 = tab (t1 + 1) in
  let t3 = tab (t2 + 1) in
  let t4 = tab (t3 + 1) in
  if index_until l (t4 + 1) stop '\t' <> None then bad ();
  let version =
    match Semver.parse_plain l off (t1 - off) with
    | Some v -> v
    | None -> (match Semver.parse (String.sub l off (t1 - off)) with Some v -> v | None -> bad ()) in
  if t2 - t1 - 1 <> 64 then bad ();
  let checksum = String.sub l (t1 + 1) 64 in
  if not (Lockfile.is_hex64 checksum) then bad ();
  let size = ref 0 in
  if t3 - t2 - 1 < 1 || t3 - t2 - 1 > 12 then bad ();
  for i = t2 + 1 to t3 - 1 do
    let c = String.unsafe_get l i in
    if c < '0' || c > '9' then bad ();
    size := (!size * 10) + (Char.code c - 48)
  done;
  let flags =
    if t4 - t3 - 1 = 1 && l.[t3 + 1] = '-' then []
    else begin
      let fs = String.split_on_char ',' (String.sub l (t3 + 1) (t4 - t3 - 1)) in
      if not (List.for_all (fun f -> List.mem f known_flags) fs) then bad ();
      fs
    end in
  let deps =
    if t4 + 1 >= stop then Lazy.from_val []
    else
      lazy
        (let rec go from acc =
           if from > stop then List.rev acc
           else begin
             let e = match index_until l from stop ';' with Some i -> i | None -> stop in
             let sp = match index_until l from e ' ' with Some i -> i | None -> bad () in
             let n = String.sub l from (sp - from) in
             if not (Manifest.name_ok n) then bad ();
             match constraint_of (String.sub l (sp + 1) (e - sp - 1)) with
             | Some c -> go (e + 1) ((n, c) :: acc)
             | None -> bad ()
           end in
         go (t4 + 1) []) in
  { version; checksum; size = !size; flags; deps }

let parse_line ~file ~line (l : string) : info =
  if String.contains l '\n' then Diag.fail ~file ~line "E1100" "this line of the registry's index cannot be read";
  parse_span ~file ~line l 0 (String.length l)

let line_of (i : info) : string =
  Printf.sprintf "%s\t%s\t%d\t%s\t%s" (Semver.to_string i.version) i.checksum i.size
    (if i.flags = [] then "-" else String.concat "," i.flags)
    (String.concat ";" (List.map (fun (n, (c : Semver.constr)) -> n ^ " " ^ String.trim c.text) (Lazy.force i.deps)))

let bad_line file line = Diag.fail ~file ~line "E1100" "this line of the registry's index cannot be read"

let index_of_text ~(file : string) (text : string) : index =
  let len = String.length text in
  let starts = ref [] and n = ref 0 and line = ref 1 in
  let off = ref 0 in
  while !off < len do
    let stop = match String.index_from_opt text !off '\n' with Some i -> i | None -> len in
    if stop > !off then begin
      let t1 = match index_until text !off stop '\t' with Some i -> i | None -> bad_line file !line in
      let v = match Semver.parse_plain text !off (t1 - !off) with
        | Some v -> v
        | None -> (match Semver.parse (String.sub text !off (t1 - !off)) with Some v -> v | None -> bad_line file !line) in
      starts := (!off, stop, v) :: !starts;
      incr n
    end;
    incr line;
    off := stop + 1
  done;
  let a = Array.of_list (List.rev !starts) in
  (* the index is written lowest first; a file that is not in order is put in order *)
  let sorted = ref true in
  for i = 1 to Array.length a - 1 do
    let _, _, x = a.(i - 1) and _, _, y = a.(i) in
    if Semver.compare x y > 0 then sorted := false
  done;
  if not !sorted then Array.stable_sort (fun (_, _, x) (_, _, y) -> Semver.compare x y) a;
  { ifile = file; text; start = Array.map (fun (s, _, _) -> s) a; stop = Array.map (fun (_, e, _) -> e) a; vs = Array.map (fun (_, _, v) -> v) a }

let count (ix : index) = Array.length ix.vs

let info_at (ix : index) (i : int) : info = parse_span ~file:ix.ifile ~line:0 ix.text ix.start.(i) ix.stop.(i)

(* is the version yanked or quarantined? Nearly every line says `-` there, which is seen without
   reading the line *)
let hidden_at (ix : index) (i : int) : bool =
  let off = ix.start.(i) and stop = ix.stop.(i) in
  let t1 = match index_until ix.text off stop '\t' with Some x -> x | None -> bad_line ix.ifile 0 in
  if t1 + 66 >= stop then bad_line ix.ifile 0;
  let t3 = match index_until ix.text (t1 + 66) stop '\t' with Some x -> x | None -> bad_line ix.ifile 0 in
  if t3 + 2 < stop && ix.text.[t3 + 1] = '-' && ix.text.[t3 + 2] = '\t' then false else hidden (info_at ix i)

let index_of_infos (infos : info list) : index =
  index_of_text ~file:"" (String.concat "" (List.map (fun i -> line_of i ^ "\n") infos))

(* the index of a package; empty when the registry has no such package *)
let index (r : t) (name : string) : index =
  match Hashtbl.find_opt r.cache name with
  | Some ix -> ix
  | None ->
      let ix =
        if not (Manifest.name_ok name) then no_index
        else
          let file = index_path r name in
          match Fsutil.read_file file with
          | exception Sys_error _ -> no_index
          | text -> index_of_text ~file text in
      Hashtbl.replace r.cache name ix;
      ix

(* the versions of a package, lowest first; none when the registry has no such package *)
let versions (r : t) (name : string) : info list =
  let ix = index r name in
  List.init (count ix) (info_at ix)

let find (r : t) name (v : Semver.t) = List.find_opt (fun i -> Semver.equal i.version v) (versions r name)

let read_opt f = try Some (Fsutil.read_file f) with Sys_error _ -> None

(* the three parts of a version's .meta file: the lines before [caps], between it and [api], and after *)
let sidecar (r : t) name v : string * string * string =
  match read_opt (file_of r name v "meta") with
  | None -> ("", "", "")
  | Some s ->
      let find_from mark from =
        (* the mark on a line of its own *)
        let m = "\n" ^ mark ^ "\n" in
        let n = String.length m in
        let rec go i = if i + n > String.length s then None else if String.sub s i n = m then Some i else go (i + 1) in
        if String.length s >= n - 1 && from = 0 && String.sub s 0 (n - 1) = mark ^ "\n" then Some (-1) else go from in
      let cut = String.length s in
      let c = find_from "[caps]" 0 in
      let a = find_from "[api]" (match c with Some i -> max 0 i | None -> 0) in
      let upto = match c, a with Some i, _ -> i + 1 | None, Some j -> j + 1 | None, None -> cut in
      let part start stop = if start >= stop then "" else String.sub s start (stop - start) in
      (part 0 (max 0 upto),
       (match c with Some i -> part (i + 8) (match a with Some j -> j + 1 | None -> cut) | None -> ""),
       (match a with Some j -> part (j + 7) cut | None -> ""))

let caps (r : t) name v : Caps.t =
  let _, c, _ = sidecar r name v in
  match Caps.of_text c with Ok c -> c | Error m -> Diag.fail ~file:(file_of r name v "meta") "E1100" "%s" m

let api (r : t) name v : string option =
  match read_opt (file_of r name v "meta") with None -> None | Some _ -> let _, _, a = sidecar r name v in Some a

(* key=value lines *)
let meta (r : t) name v : (string * string) list =
  let m, _, _ = sidecar r name v in
  List.filter_map (fun l -> match String.index_opt l '=' with
      | Some i -> Some (String.sub l 0 i, String.sub l (i + 1) (String.length l - i - 1))
      | None -> None) (String.split_on_char '\n' m)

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
            | [ seq; action; lname; lversion; lchecksum; who; date; h ] when String.length h = 64 ->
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
      let clean x = String.map (fun c -> if c = '\n' || c = '\r' then ' ' else c) x in
      Fsutil.write_atomic (file_of r name info.version "meta")
        (String.concat "" (List.map (fun (k, v) -> clean k ^ "=" ^ clean v ^ "\n") meta) ^ "[caps]\n" ^ Caps.to_text caps ^ "[api]\n" ^ api);
      write_index r name (List.stable_sort (fun (a : info) b -> Semver.compare a.version b.version) (old @ [ info ]));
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
