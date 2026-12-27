(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* What the package manager reports (section 19.1): a code of the E11xx family, a line that says
   what is wrong, where when a file is to blame, the facts behind it, and a help line.

   Codes of section 3.8.6 keep their meaning. The others are given here:
     E1100  a manifest, a lock file or a registry file cannot be read
     E1103  a package, or a version of one, is not to be found
     E1104  an archive or a source tree does not match its checksum
     E1105  --locked, and starnite.lock would change
     E1106  --offline or vendor/, and a package is not there
     E1107  a path or git dependency cannot be used
     E1108  the registry refuses an upload for a reason that has no code of its own
     E1109  an archive is not one a package can come in
     E1115  no registry is known by a name
     E1116  a dependency declared trusted = "deny" holds trusted code *)

type t = { code : string; msg : string; file : string; line : int; notes : string list; help : string option }

exception Error of t

let fail ?(file = "") ?(line = 0) ?(notes = []) ?help code fmt =
  Printf.ksprintf (fun msg -> raise (Error { code; msg; file; line; notes; help })) fmt

let to_text (d : t) : string =
  let b = Buffer.create 128 in
  let severity = if d.code <> "" && d.code.[0] = 'W' then "warning" else if d.code = "note" then "note" else "error" in
  if d.code = "note" then Printf.bprintf b "note: %s\n" d.msg else Printf.bprintf b "%s[%s]: %s\n" severity d.code d.msg;
  if d.file <> "" then (if d.line > 0 then Printf.bprintf b "  --> %s:%d\n" d.file d.line else Printf.bprintf b "  --> %s\n" d.file);
  List.iter (fun n -> Printf.bprintf b "  %s\n" n) d.notes;
  (match d.help with Some h -> Printf.bprintf b "help: %s\n" h | None -> ());
  Buffer.contents b
