(* SPDX-License-Identifier: GPL-3.0-or-later *)
(** The parser of the native backend's C reader (section 11.7). *)

exception Error of string * int
(** a message, which names the token it stopped at, and that token's line *)

val parse : Cpp.token array -> Cast.unit_
(** The tokens of one translation unit, ending with [Cpp.Eof], as a tree. Typedefs are resolved;
    struct and union definitions are in the unit's table; qualifiers are dropped. *)
