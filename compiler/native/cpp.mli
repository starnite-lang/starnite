(* SPDX-License-Identifier: GPL-3.0-or-later *)
(** The lexer and preprocessor of the native backend's C reader (section 11.7). *)

type tok =
  | Ident of string
  | IntLit of int64 * bool * bool
  (** the value, whether the type is unsigned, whether it is 64 bits wide: C11 6.4.4.1 with an
      int of 32 bits and long = long long of 64. A value up to 2^64 - 1 is held as its bit
      pattern. A character constant is an [IntLit] of type int. *)
  | FloatLit of float * bool        (** the value, whether it has the suffix f or F *)
  | StrLit of string                (** the bytes, escapes resolved; adjacent literals are one *)
  | Punct of string                 (** an operator or punctuator, as spelled *)
  | Eof

type token = { tok : tok; line : int; file : string }
(** [line] and [file] are where the token was written, or, for a token that a macro made, where
    the macro was named. Every [Ident] of one spelling shares one string. *)

exception Error of string * int
(** a message, and the line of the file being read when it was found *)

val preprocess :
  defines:(string * string) list ->
  include_text:(string -> string option) ->
  file:string -> string -> token array
(** [preprocess ~defines ~include_text ~file text] is the tokens of [text] after preprocessing,
    ending with [Eof]. [defines] are object-like macros defined beforehand, each a name and its
    replacement. [include_text] is given the name between the quotes or angle brackets of an
    #include: the text it answers is read at that point, and [None] passes the directive over.
    [file] is the name that __FILE__ and the tokens carry. *)
