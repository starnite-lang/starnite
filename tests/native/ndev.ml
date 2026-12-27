(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* A development driver for the native backend: runs its stages over C files and says where each stops. *)
open Stn_native

let read f = In_channel.with_open_bin f In_channel.input_all

let () =
  let header = ref "runtime/stn_runtime.h" and dump = ref false and files = ref [] and out = ref None and defines = ref [] in
  let rec args = function
    | "--header" :: h :: r -> header := h; args r
    | "--dump" :: r -> dump := true; args r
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
          let obj = Native.compile ~header ~defines:!defines ~file text in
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
  Printf.printf "%d ok, %d failed\n" !ok !bad
