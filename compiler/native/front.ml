(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Reads the C of one program: the prologue stands in for the C library's headers, and the
   runtime's header is the text the compiler carries. *)

let parse ~(header : string) ~(defines : (string * string) list) ~(file : string) (text : string) : Cast.unit_ =
  let include_text = function
    | "stn_runtime.h" -> Some header
    | "stdint.h" -> Some Prologue_src.text
    | _ -> None in
  Cparse.parse (Cpp.preprocess ~defines ~include_text ~file text)
