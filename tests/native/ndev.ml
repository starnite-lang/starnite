(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The native backend over C files, for its tests and for looking at what it makes:
     ndev [--header h] [--debug] [--dump] [-D name] [-o out.o] file.c...
   --debug leaves out the passes a release build adds, --dump prints the SSA form. It ends with a
   count of the files that went through, and fails if one did not. *)
open Stn_native

let read f = In_channel.with_open_bin f In_channel.input_all

let () =
  let header = ref "runtime/stn_runtime.h" and dump = ref false and files = ref [] and out = ref None and defines = ref [] and optimize = ref true in
  let rec args = function
    | "--header" :: h :: r -> header := h; args r
    | "--dump" :: r -> dump := true; args r
    | "--debug" :: r -> optimize := false; args r
    | "-o" :: o :: r -> out := Some o; args r
    | "-D" :: d :: r -> defines := (d, "1") :: !defines; args r
    | f :: r -> files := f :: !files; args r
    | [] -> () in
  args (List.tl (Array.to_list Sys.argv));
  let header = read !header in
  let ok = ref 0 and bad = ref 0 in
  List.iter (fun file ->
      let text = read file in
      if text <> "" then
        try
          Native.dump_ir := !dump;
          let obj = Native.compile ~optimize:!optimize ~header ~defines:!defines ~file text in
          (match !out with Some o -> Out_channel.with_open_bin o (fun oc -> output_string oc obj) | None -> ());
          incr ok
        with
        | Native.Error m -> incr bad; Printf.printf "%s: %s\n" file m
        | Lower.Error (m, l) -> incr bad; Printf.printf "%s:%d: lower: %s\n" file l m
        | Cparse.Error (m, l) -> incr bad; Printf.printf "%s:%d: parse: %s\n" file l m
        | Cpp.Error (m, l) -> incr bad; Printf.printf "%s:%d: cpp: %s\n" file l m
        | Lower.Not_const -> incr bad; Printf.printf "%s: not a constant\n" file
        | Failure m -> incr bad; Printf.printf "%s: failure: %s\n" file m
        | Not_found -> incr bad; Printf.printf "%s: Not_found\n" file) (List.rev !files);
  Printf.printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
