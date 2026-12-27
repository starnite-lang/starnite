(* SPDX-License-Identifier: GPL-3.0-or-later *)
(** A [Cast] unit written back as C, to test the parser by compiling what it read. *)

open Stn_native
val gcc_preamble : string
(** definitions of the backend's own built-in names in terms of GCC's, to put before a unit that
    GCC is to compile *)

val unit_to_buffer : ?preamble:string -> Cast.unit_ -> Buffer.t
val to_string : ?preamble:string -> Cast.unit_ -> string
(** The unit as C that stands alone: the structs and unions first, each after those it holds by
    value, then the globals in their order. Every expression is in parentheses. *)

val tystr : Cast.ty -> string -> string
(** [tystr ty name] declares [name] with type [ty]; with [""] it is the type's name alone *)

val expr_str : Cast.expr -> string
