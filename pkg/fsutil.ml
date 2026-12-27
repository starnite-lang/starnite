(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Files and directories, as the package manager uses them. *)

(* The whole of a file, read through its descriptor into a string of its own size. A channel
   would take a 64 KiB buffer for each file and count it against the collector, which for the
   thousands of small files of an index was most of the time a resolution took. *)
let read_file (f : string) : string =
  let fd = try Unix.openfile f [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0 with Unix.Unix_error (e, _, _) -> raise (Sys_error (f ^ ": " ^ Unix.error_message e)) in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
      try
        let size = (Unix.fstat fd).Unix.st_size in
        let buf = ref (Bytes.create (max size 0 + 1)) and len = ref 0 in
        (* one byte more than the size, so that the end is seen without a second buffer; a file
           that grew, or that has no size of its own, is read on in pieces *)
        let fin = ref false in
        while not !fin do
          if !len = Bytes.length !buf then begin
            let bigger = Bytes.create (max 4096 (2 * Bytes.length !buf)) in
            Bytes.blit !buf 0 bigger 0 !len;
            buf := bigger
          end;
          match Unix.read fd !buf !len (Bytes.length !buf - !len) with
          | 0 -> fin := true
          | n -> len := !len + n
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
        done;
        if !len = Bytes.length !buf then Bytes.unsafe_to_string !buf else Bytes.sub_string !buf 0 !len
      with Unix.Unix_error (e, _, _) -> raise (Sys_error (f ^ ": " ^ Unix.error_message e)))

let exists f = Sys.file_exists f
let is_dir f = try Sys.is_directory f with Sys_error _ -> false

let rec mkdirs d =
  if d <> "" && d <> "." && d <> "/" && not (Sys.file_exists d) then begin
    mkdirs (Filename.dirname d);
    try Unix.mkdir d 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ()
  end

let counter = ref 0

(* a name next to [path] that no other process is using *)
let temp_beside path =
  incr counter;
  Printf.sprintf "%s.tmp-%d-%d" path (Unix.getpid ()) !counter

(* The file is either the old one or the whole new one, whatever stops the write. *)
let write_atomic ?(exec = false) path (text : string) =
  mkdirs (Filename.dirname path);
  let tmp = temp_beside path in
  (try
     Out_channel.with_open_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] (if exec then 0o755 else 0o644) tmp
       (fun oc -> output_string oc text)
   with e -> (try Sys.remove tmp with Sys_error _ -> ()); raise e);
  Sys.rename tmp path

let write_file ?(exec = false) path (text : string) =
  Out_channel.with_open_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] (if exec then 0o755 else 0o644) path
    (fun oc -> output_string oc text)

(* a directory and all it holds; a link is removed, never followed *)
let rec rm_rf path =
  match Unix.lstat path with
  | exception Unix.Unix_error _ -> ()
  | { Unix.st_kind = Unix.S_DIR; _ } ->
      Array.iter (fun n -> rm_rf (Filename.concat path n)) (try Sys.readdir path with Sys_error _ -> [||]);
      (try Unix.rmdir path with Unix.Unix_error _ -> ())
  | _ -> (try Unix.unlink path with Unix.Unix_error _ -> ())

type kind = File of bool (* executable *) | Dir | Other

let kind_of path =
  match Unix.lstat path with
  | exception Unix.Unix_error _ -> Other
  | { Unix.st_kind = Unix.S_REG; st_perm; _ } -> File (st_perm land 0o100 <> 0)
  | { Unix.st_kind = Unix.S_DIR; _ } -> Dir
  | _ -> Other

(* Every file under [root], as paths relative to it with '/', sorted. [keep] is asked about each
   name, with its relative path and whether it is a directory; what it turns away is not entered.
   Links and other things that are not files are given to [other]. *)
let walk ?(keep = fun _ ~dir:_ -> true) ?(other = fun _ -> ()) (root : string) : (string * bool) list =
  let out = ref [] in
  let rec go rel =
    let dir = if rel = "" then root else Filename.concat root rel in
    let names = try Sys.readdir dir with Sys_error _ -> [||] in
    Array.sort compare names;
    Array.iter (fun n ->
        let r = if rel = "" then n else rel ^ "/" ^ n in
        match kind_of (Filename.concat root r) with
        | Dir -> if keep r ~dir:true then go r
        | File exec -> if keep r ~dir:false then out := (r, exec) :: !out
        | Other -> other r) names in
  go "";
  List.sort compare !out

let canonical f = try Unix.realpath f with Unix.Unix_error _ -> f

(* [path] as seen from the directory [base], when it is under it *)
let relative_to ~base path =
  let base = if base <> "" && base.[String.length base - 1] = '/' then base else base ^ "/" in
  let n = String.length base in
  if String.length path >= n && String.sub path 0 n = base then Some (String.sub path n (String.length path - n)) else None

(* run a program and wait: its status, or 127 when it cannot be started *)
let run ?cwd ?(quiet = false) (argv : string list) : int =
  let prog = List.hd argv in
  flush stdout; flush stderr;
  match Unix.fork () with
  | 0 ->
      (try
         (match cwd with Some d -> Unix.chdir d | None -> ());
         if quiet then begin
           let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
           Unix.dup2 null Unix.stdout; Unix.dup2 null Unix.stderr
         end;
         Unix.execvp prog (Array.of_list argv)
       with _ -> Unix._exit 127)
  | pid -> (
      let rec wait () = try snd (Unix.waitpid [] pid) with Unix.Unix_error (Unix.EINTR, _, _) -> wait () in
      match wait () with Unix.WEXITED n -> n | _ -> 126)

(* the standard output of a program, and its status *)
let capture ?cwd (argv : string list) : int * string =
  let prog = List.hd argv in
  flush stdout; flush stderr;
  let r, w = Unix.pipe () in
  match Unix.fork () with
  | 0 ->
      (try
         Unix.close r;
         (match cwd with Some d -> Unix.chdir d | None -> ());
         Unix.dup2 w Unix.stdout;
         let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
         Unix.dup2 null Unix.stderr;
         Unix.execvp prog (Array.of_list argv)
       with _ -> Unix._exit 127)
  | pid ->
      Unix.close w;
      let ic = Unix.in_channel_of_descr r in
      let out = In_channel.input_all ic in
      close_in ic;
      let rec wait () = try snd (Unix.waitpid [] pid) with Unix.Unix_error (Unix.EINTR, _, _) -> wait () in
      ((match wait () with Unix.WEXITED n -> n | _ -> 126), out)
