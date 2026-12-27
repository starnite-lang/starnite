(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The lexer and preprocessor of the native backend's C reader (section 11.7): the part of C11's
   translation phases 1 to 6 that the generated C and the runtime's header use. *)

type tok =
  | Ident of string | IntLit of int64 * bool * bool   (* value, unsigned, 64-bit *)
  | FloatLit of float * bool                            (* value, has f/F suffix *)
  | StrLit of string                                    (* bytes after escape processing *)
  | Punct of string
  | Eof
type token = { tok : tok; line : int; file : string }

exception Error of string * int

(* ---- preprocessing tokens ---- *)

(* A number keeps its spelling until it leaves the preprocessor, since ## can still add to it; an
   identifier that was met while its own macro was being replaced is marked, and is never
   replaced afterwards (C11 6.10.3.4p2). *)
type ptok =
  | PId of sym
  | PIdNE of sym          (* an identifier no longer available for replacement *)
  | PNum of string        (* a pp-number, as spelled *)
  | PChr of int64         (* a character constant *)
  | PStr of string        (* a string literal, decoded *)
  | PP of tok             (* a punctuator: always one of the shared values below *)
  | PEnd                  (* the end of the input, or of a directive's line *)

(* An identifier, of which there is one for each spelling: reading a name again makes nothing
   new, the macro of a name is found without a search, and every token of a name shares one
   string. *)
and sym = {
  name : string;
  hash : int;
  itok : tok;                     (* Ident name *)
  pid : ptok;                     (* PId of this *)
  pne : ptok;                     (* PIdNE of this *)
  mutable mac : macro;            (* [no_macro] when the name is not a macro *)
}

and macro = {
  mname : string;
  kind : mkind;
  mutable disabled : bool;       (* being replaced: its name is not replaced again meanwhile *)
}

and mkind =
  | MObj of ptok list                   (* an object-like macro: its replacement list *)
  | MFn of int * bool * bitem list      (* parameters (with __VA_ARGS__, when variadic), variadic, body *)
  | MFile
  | MLine

and bitem =
  | BTok of ptok
  | BParam of int                       (* the argument, fully replaced *)
  | BStr of int                         (* # parameter *)
  | BPaste of belem list                (* a ## b ## ..., each argument as written *)

and belem = ETok of ptok | EParam of int

let no_macro = { mname = ""; kind = MObj []; disabled = false }

(* The identifiers of one run, in a table with open addressing; a slot not in use holds [no_sym]. *)
type symtab = { mutable slots : sym array; mutable mask : int; mutable count : int }

let no_sym = { name = ""; hash = 0; itok = Eof; pid = PEnd; pne = PEnd; mac = no_macro }

(* Made once, when the program starts, and copied for each run: making a large array of a value
   that is still young makes the collector run, which is better done here, with nothing to move,
   than in the middle of the caller's work. *)
let empty_slots = Array.make 4096 no_sym

let new_symtab () = { slots = Array.copy empty_slots; mask = Array.length empty_slots - 1; count = 0 }

(* The hash of the n characters of s from i on: eight at a time, then the rest one by one. *)
let hash_sub (s : string) (i : int) (n : int) : int =
  let h = ref (n * 0x9E3779B1) and k = ref i in
  let stop = i + n in
  while !k + 8 <= stop do
    h := (!h lxor Int64.to_int (String.get_int64_le s !k)) * 0x100000001B3;
    h := !h lxor (!h lsr 29);
    k := !k + 8
  done;
  while !k < stop do
    h := (!h lxor Char.code (String.unsafe_get s !k)) * 0x100000001B3;
    incr k
  done;
  (!h lxor (!h lsr 32)) land max_int

let add_sym (t : symtab) (name : string) (hash : int) : sym =
  if 2 * (t.count + 1) > t.mask then begin
    let old = t.slots in
    let mask = 2 * (t.mask + 1) - 1 in
    let slots = Array.make (mask + 1) no_sym in
    Array.iter (fun s ->
        if s != no_sym then begin
          let k = ref (s.hash land mask) in
          while Array.unsafe_get slots !k != no_sym do k := (!k + 1) land mask done;
          Array.unsafe_set slots !k s
        end) old;
    t.slots <- slots; t.mask <- mask
  end;
  let rec s = { name; hash; itok = Ident name; pid = PId s; pne = PIdNE s; mac = no_macro } in
  let k = ref (hash land t.mask) in
  while Array.unsafe_get t.slots !k != no_sym do k := (!k + 1) land t.mask done;
  Array.unsafe_set t.slots !k s;
  t.count <- t.count + 1;
  s

(* whether name is the n characters of src from i on, those before k being known to agree *)
let rec same_sub (name : string) (src : string) i n k =
  if k + 8 <= n then
    Int64.equal (String.get_int64_le name k) (String.get_int64_le src (i + k)) && same_sub name src i n (k + 8)
  else k = n || (String.unsafe_get name k = String.unsafe_get src (i + k) && same_sub name src i n (k + 1))

(* the identifier spelled by the n characters of src from i on, whose hash is h *)
let rec intern_probe (t : symtab) (src : string) i n h k : sym =
  let s = Array.unsafe_get t.slots k in
  if s == no_sym then add_sym t (String.sub src i n) h
  else if s.hash = h && String.length s.name = n && same_sub s.name src i n 0 then s
  else intern_probe t src i n h ((k + 1) land t.mask)

let intern_sub (t : symtab) (src : string) (i : int) (n : int) (h : int) : sym =
  intern_probe t src i n h (h land t.mask)

let intern (t : symtab) (name : string) : sym =
  intern_sub t name 0 (String.length name) (hash_sub name 0 (String.length name))

let punct_tbl : (string, ptok) Hashtbl.t = Hashtbl.create 97
let pk s = let p = PP (Punct s) in Hashtbl.replace punct_tbl s p; p
let p_lparen = pk "(" and p_rparen = pk ")" and p_lbrace = pk "{" and p_rbrace = pk "}"
let p_lbrack = pk "[" and p_rbrack = pk "]" and p_semi = pk ";" and p_comma = pk ","
let p_dot = pk "." and p_arrow = pk "->" and p_ellipsis = pk "..."
let p_plus = pk "+" and p_minus = pk "-" and p_star = pk "*" and p_slash = pk "/" and p_percent = pk "%"
let p_inc = pk "++" and p_dec = pk "--"
let p_amp = pk "&" and p_pipe = pk "|" and p_caret = pk "^" and p_tilde = pk "~" and p_bang = pk "!"
let p_andand = pk "&&" and p_oror = pk "||"
let p_question = pk "?" and p_colon = pk ":"
let p_assign = pk "=" and p_eq = pk "==" and p_ne = pk "!="
let p_lt = pk "<" and p_gt = pk ">" and p_le = pk "<=" and p_ge = pk ">="
let p_shl = pk "<<" and p_shr = pk ">>"
let p_pluseq = pk "+=" and p_minuseq = pk "-=" and p_stareq = pk "*=" and p_slasheq = pk "/="
let p_percenteq = pk "%=" and p_shleq = pk "<<=" and p_shreq = pk ">>="
let p_ampeq = pk "&=" and p_pipeeq = pk "|=" and p_careteq = pk "^="
let p_hash = pk "#" and p_hashhash = pk "##"

(* ---- numbers (C11 6.4.4.1, with int of 32 bits and long of 64) ---- *)

let conv_num (s : string) (line : int) : tok =
  let n = String.length s in
  let bad () = raise (Error (Printf.sprintf "invalid number \"%s\"" s, line)) in
  let hex = n > 2 && s.[0] = '0' && (s.[1] = 'x' || s.[1] = 'X') in
  let is_float =
    let rec go i =
      i < n && (match String.unsafe_get s i with
                | '.' -> true
                | 'e' | 'E' -> not hex || go (i + 1)
                | 'p' | 'P' -> hex || go (i + 1)
                | _ -> go (i + 1)) in
    go 0 in
  if is_float then begin
    let e = ref n and f = ref false in
    let continue = ref true in
    while !continue && !e > 0 do
      match s.[!e - 1] with
      | 'f' | 'F' when not hex -> f := true; decr e
      | 'l' | 'L' -> decr e
      | _ -> continue := false
    done;
    match float_of_string_opt (String.sub s 0 !e) with
    | Some v -> FloatLit (v, !f)
    | None -> bad ()
  end else begin
    let base, start = if hex then 16, 2 else if n > 1 && s.[0] = '0' then 8, 1 else 10, 0 in
    let v = ref 0L and i = ref start in
    let continue = ref true in
    while !continue && !i < n do
      let c = String.unsafe_get s !i in
      let d =
        if c >= '0' && c <= '9' then Char.code c - 48
        else if c >= 'a' && c <= 'f' then Char.code c - 87
        else if c >= 'A' && c <= 'F' then Char.code c - 55
        else 99 in
      if d < base then begin v := Int64.add (Int64.mul !v (Int64.of_int base)) (Int64.of_int d); incr i end
      else continue := false
    done;
    if hex && !i = start then bad ();
    (* the suffix: u, l or ll, in either order; the two letters of ll are the same and side by side *)
    let u = ref false and l = ref 0 in
    while !i < n do
      (match String.unsafe_get s !i with
       | 'u' | 'U' -> if !u then bad (); u := true
       | ('l' | 'L') as c ->
         if !l > 0 then bad ();
         if !i + 1 < n && String.unsafe_get s (!i + 1) = c then begin l := 2; incr i end else l := 1
       | _ -> bad ());
      incr i
    done;
    let v = !v in
    let fits_i32 = Int64.compare v 0L >= 0 && Int64.compare v 0x7FFFFFFFL <= 0 in
    let fits_u32 = Int64.compare v 0L >= 0 && Int64.compare v 0xFFFFFFFFL <= 0 in
    let fits_i64 = Int64.compare v 0L >= 0 in
    if !u then IntLit (v, true, !l > 0 || not fits_u32)
    else if !l > 0 then IntLit (v, not fits_i64, true)
    else if base = 10 then
      (if fits_i32 then IntLit (v, false, false) else IntLit (v, not fits_i64, true))
    else if fits_i32 then IntLit (v, false, false)
    else if fits_u32 then IntLit (v, true, false)
    else IntLit (v, not fits_i64, true)
  end

(* ---- the lexer ---- *)

type cond = { mutable taken : bool }   (* an #if that is open: whether one of its groups was kept *)

type lexer = {
  src : string;
  len : int;
  mutable pos : int;
  mutable line : int;
  mutable tline : int;        (* the line of the token last read *)
  mutable bol : bool;         (* nothing but white space since the line began *)
  mutable tbol : bool;        (* the token last read was the first of its line *)
  mutable lfile : string;
  mutable conds : cond list;
  syms : symtab;
}

(* The first backslash of [s] at or after i, or the length of s: eight bytes at a time, since
   every file is searched from end to end and few have any. *)
let find_backslash (s : string) (i : int) : int =
  let n = String.length s in
  let rec bytes i = if i < n && String.unsafe_get s i <> '\\' then bytes (i + 1) else i in
  let rec words i =
    if i + 8 > n then bytes i
    else begin
      (* a byte of x is zero where s has a backslash *)
      let x = Int64.logxor (String.get_int64_le s i) 0x5C5C5C5C5C5C5C5CL in
      if Int64.logand (Int64.logand (Int64.sub x 0x0101010101010101L) (Int64.lognot x)) 0x8080808080808080L = 0L
      then words (i + 8)
      else bytes i
    end in
  words i

(* Phase 2: a backslash at the end of a line joins the next line to it. The lines taken away are
   given back after the joined line, so every later line keeps its number. *)
let splice (text : string) : string =
  let n = String.length text in
  let is_splice j =
    j + 1 < n && (String.unsafe_get text (j + 1) = '\n'
                  || (String.unsafe_get text (j + 1) = '\r' && j + 2 < n && String.unsafe_get text (j + 2) = '\n')) in
  let rec find i =
    let j = find_backslash text i in
    if j >= n then n else if is_splice j then j else find (j + 1) in
  let first = find 0 in
  if first >= n then text
  else begin
    let b = Buffer.create n in
    let from = ref 0 and j = ref first in
    while !j < n do
      (* text.[!j] starts a splice: the line goes on until a newline that no backslash precedes *)
      let pending = ref 0 in
      let more = ref true in
      while !more do
        Buffer.add_substring b text !from (!j - !from);
        incr pending;
        from := !j + (if String.unsafe_get text (!j + 1) = '\n' then 2 else 3);
        let nl = match String.index_from_opt text !from '\n' with Some k -> k | None -> n in
        let k = find !from in
        if k < nl then j := k
        else begin
          (* the joined line ends at nl *)
          Buffer.add_substring b text !from (min n (nl + 1) - !from);
          for _ = 1 to !pending do Buffer.add_char b '\n' done;
          from := min n (nl + 1);
          j := k;
          more := false
        end
      done
    done;
    Buffer.add_substring b text !from (n - !from);
    Buffer.contents b
  end

let new_lexer syms file text =
  let src = splice text in
  { src; len = String.length src; pos = 0; line = 1; tline = 1; bol = true; tbol = false; lfile = file; conds = []; syms }

let id_char : Bytes.t =
  Bytes.init 256 (fun i ->
      let c = Char.chr i in
      if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' || (c >= '0' && c <= '9') then '\001' else '\000')

let rec scan_id src len j =
  if j < len && Bytes.unsafe_get id_char (Char.code (String.unsafe_get src j)) <> '\000' then scan_id src len (j + 1) else j

let rec scan_num src len j =
  if j >= len then j
  else
    let c = String.unsafe_get src j in
    if Bytes.unsafe_get id_char (Char.code c) <> '\000' then begin
      if (c = 'e' || c = 'E' || c = 'p' || c = 'P') && j + 1 < len
         && (String.unsafe_get src (j + 1) = '+' || String.unsafe_get src (j + 1) = '-')
      then scan_num src len (j + 2)
      else scan_num src len (j + 1)
    end
    else if c = '.' then scan_num src len (j + 1)
    else j

(* the end of a block comment that starts before j; counts its lines *)
let rec skip_block_from lx (src : string) len j =
  if j + 1 >= len then raise (Error ("unterminated comment", lx.line))
  else
    let c = String.unsafe_get src j in
    if c = '*' && String.unsafe_get src (j + 1) = '/' then j + 2
    else begin
      if c = '\n' then lx.line <- lx.line + 1;
      skip_block_from lx src len (j + 1)
    end

let skip_block lx i = skip_block_from lx lx.src lx.len i

let rec to_eol src len j = if j < len && String.unsafe_get src j <> '\n' then to_eol src len (j + 1) else j

(* White space and comments from i on. In a directive ([dir]) the end of the line is not passed. *)
let rec skip_ws lx dir i =
  let src = lx.src and len = lx.len in
  if i >= len then i
  else match String.unsafe_get src i with
    | ' ' | '\t' | '\r' | '\011' | '\012' -> skip_ws lx dir (i + 1)
    | '\n' ->
      if dir then i
      else begin lx.line <- lx.line + 1; lx.bol <- true; skip_ws lx dir (i + 1) end
    | '/' when i + 1 < len ->
      let d = String.unsafe_get src (i + 1) in
      if d = '/' then skip_ws lx dir (to_eol src len (i + 2))
      else if d = '*' then skip_ws lx dir (skip_block lx (i + 2))
      else i
    | _ -> i

(* An escape sequence, src.[j] being the character after the backslash: its value and where it ends. *)
let read_escape lx j : int * int =
  let src = lx.src and len = lx.len in
  if j >= len then raise (Error ("unterminated escape sequence", lx.line));
  match String.unsafe_get src j with
  | 'n' -> 10, j + 1 | 't' -> 9, j + 1 | 'r' -> 13, j + 1 | 'a' -> 7, j + 1 | 'b' -> 8, j + 1
  | 'f' -> 12, j + 1 | 'v' -> 11, j + 1 | 'e' -> 27, j + 1
  | '\\' -> 92, j + 1 | '\'' -> 39, j + 1 | '"' -> 34, j + 1 | '?' -> 63, j + 1
  | '0' .. '7' ->
    let v = ref 0 and k = ref j in
    while !k < len && !k < j + 3 && (let c = String.unsafe_get src !k in c >= '0' && c <= '7') do
      v := !v * 8 + (Char.code (String.unsafe_get src !k) - 48); incr k
    done;
    !v land 255, !k
  | 'x' ->
    let v = ref 0 and k = ref (j + 1) in
    let digit c =
      if c >= '0' && c <= '9' then Char.code c - 48
      else if c >= 'a' && c <= 'f' then Char.code c - 87
      else if c >= 'A' && c <= 'F' then Char.code c - 55
      else -1 in
    while !k < len && digit (String.unsafe_get src !k) >= 0 do
      v := (!v * 16 + digit (String.unsafe_get src !k)) land 255; incr k
    done;
    if !k = j + 1 then raise (Error ("\\x with no hexadecimal digits", lx.line));
    !v, !k
  | c -> raise (Error (Printf.sprintf "unknown escape sequence \\%c" c, lx.line))

let lex_string lx i : ptok =
  let src = lx.src and len = lx.len in
  let rec plain j =
    if j >= len then raise (Error ("unterminated string literal", lx.line))
    else match String.unsafe_get src j with
      | '"' -> j
      | '\\' -> -j
      | '\n' -> raise (Error ("unterminated string literal", lx.line))
      | _ -> plain (j + 1) in
  let j = plain (i + 1) in
  if j > 0 then begin lx.pos <- j + 1; PStr (String.sub src (i + 1) (j - i - 1)) end
  else begin
    let b = Buffer.create 64 in
    Buffer.add_substring b src (i + 1) (-j - i - 1);
    let rec go j =
      if j >= len then raise (Error ("unterminated string literal", lx.line))
      else match String.unsafe_get src j with
        | '"' -> j + 1
        | '\\' -> let v, k = read_escape lx (j + 1) in Buffer.add_char b (Char.unsafe_chr v); go k
        | '\n' -> raise (Error ("unterminated string literal", lx.line))
        | c -> Buffer.add_char b c; go (j + 1) in
    lx.pos <- go (-j);
    PStr (Buffer.contents b)
  end

let lex_char lx i : ptok =
  let src = lx.src and len = lx.len in
  if i + 2 >= len then raise (Error ("unterminated character constant", lx.line));
  let v, j =
    match String.unsafe_get src (i + 1) with
    | '\\' -> read_escape lx (i + 2)
    | '\'' | '\n' -> raise (Error ("empty character constant", lx.line))
    | c -> Char.code c, i + 2 in
  if j >= len || String.unsafe_get src j <> '\'' then
    raise (Error ("a character constant of more than one character", lx.line));
  lx.pos <- j + 1;
  (* char is signed: a byte above 127 is negative, as it is to the C compiler that the generated C was written for *)
  PChr (Int64.of_int (if v > 127 then v - 256 else v))

let[@inline] adv1 lx i (p : ptok) = lx.pos <- i + 1; p
let[@inline] adv2 lx i (p : ptok) = lx.pos <- i + 2; p

(* The next token of the file. In a directive the line's end gives PEnd, and is not passed. *)
let lex lx (dir : bool) : ptok =
  let src = lx.src and len = lx.len in
  let i = skip_ws lx dir lx.pos in
  if i >= len then begin lx.pos <- i; lx.tline <- lx.line; PEnd end
  else begin
    let c = String.unsafe_get src i in
    if c = '\n' then begin lx.pos <- i; PEnd end
    else begin
      lx.tline <- lx.line; lx.tbol <- lx.bol; lx.bol <- false;
      let nx = if i + 1 < len then String.unsafe_get src (i + 1) else '\000' in
      match c with
      | 'a' .. 'z' | 'A' .. 'Z' | '_' ->
        let j = scan_id src len (i + 1) in
        lx.pos <- j;
        (intern_sub lx.syms src i (j - i) (hash_sub src i (j - i))).pid
      | '0' .. '9' ->
        let j = scan_num src len (i + 1) in
        lx.pos <- j; PNum (String.sub src i (j - i))
      | '"' -> lex_string lx i
      | '\'' -> lex_char lx i
      | '(' -> adv1 lx i p_lparen | ')' -> adv1 lx i p_rparen | '{' -> adv1 lx i p_lbrace | '}' -> adv1 lx i p_rbrace
      | '[' -> adv1 lx i p_lbrack | ']' -> adv1 lx i p_rbrack | ';' -> adv1 lx i p_semi | ',' -> adv1 lx i p_comma
      | '?' -> adv1 lx i p_question | ':' -> adv1 lx i p_colon | '~' -> adv1 lx i p_tilde
      | '.' ->
        if nx >= '0' && nx <= '9' then begin
          let j = scan_num src len (i + 1) in
          lx.pos <- j; PNum (String.sub src i (j - i))
        end
        else if nx = '.' && i + 2 < len && String.unsafe_get src (i + 2) = '.' then begin lx.pos <- i + 3; p_ellipsis end
        else adv1 lx i p_dot
      | '-' -> if nx = '>' then adv2 lx i p_arrow else if nx = '-' then adv2 lx i p_dec else if nx = '=' then adv2 lx i p_minuseq else adv1 lx i p_minus
      | '+' -> if nx = '+' then adv2 lx i p_inc else if nx = '=' then adv2 lx i p_pluseq else adv1 lx i p_plus
      | '*' -> if nx = '=' then adv2 lx i p_stareq else adv1 lx i p_star
      | '/' -> if nx = '=' then adv2 lx i p_slasheq else adv1 lx i p_slash
      | '%' -> if nx = '=' then adv2 lx i p_percenteq else adv1 lx i p_percent
      | '&' -> if nx = '&' then adv2 lx i p_andand else if nx = '=' then adv2 lx i p_ampeq else adv1 lx i p_amp
      | '|' -> if nx = '|' then adv2 lx i p_oror else if nx = '=' then adv2 lx i p_pipeeq else adv1 lx i p_pipe
      | '^' -> if nx = '=' then adv2 lx i p_careteq else adv1 lx i p_caret
      | '!' -> if nx = '=' then adv2 lx i p_ne else adv1 lx i p_bang
      | '=' -> if nx = '=' then adv2 lx i p_eq else adv1 lx i p_assign
      | '<' ->
        if nx = '<' then (if i + 2 < len && String.unsafe_get src (i + 2) = '=' then begin lx.pos <- i + 3; p_shleq end else adv2 lx i p_shl)
        else if nx = '=' then adv2 lx i p_le else adv1 lx i p_lt
      | '>' ->
        if nx = '>' then (if i + 2 < len && String.unsafe_get src (i + 2) = '=' then begin lx.pos <- i + 3; p_shreq end else adv2 lx i p_shr)
        else if nx = '=' then adv2 lx i p_ge else adv1 lx i p_gt
      | '#' -> if nx = '#' then adv2 lx i p_hashhash else adv1 lx i p_hash
      | c -> raise (Error (Printf.sprintf "stray character %C" c, lx.line))
    end
  end

(* ---- macros ---- *)

type frame = { mutable toks : ptok list; mac : macro }   (* tokens waiting to be read again *)

type st = {
  syms : symtab;
  include_text : string -> string option;
  mutable stack : frame list;
  mutable isolated : bool;          (* reading the tokens of an argument or of an #if: never the file *)
  mutable lx : lexer;
  mutable lxstack : lexer list;     (* the files that include the current one *)
  mutable peeked : ptok;            (* a token of the file read ahead and not used; PEnd for none *)
  mutable peeked_line : int;
  mutable peeked_file : string;
  mutable from_file : bool;         (* where the token last read came from *)
  mutable tok_line : int;           (* its line, when it came from the file *)
  mutable in_call : int;            (* reading the arguments of a macro: lines are not noted *)
  mutable inv_line : int;           (* the line of the token of the file now being replaced *)
  mutable inv_file : string;
}

let err st msg = raise (Error (msg, st.lx.line))

let spelling = function
  | PId s | PIdNE s -> s.name
  | PNum s -> s
  | PP (Punct s) -> s
  | PChr v -> Int64.to_string v
  | PStr s ->
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter (fun c ->
        if c = '"' || c = '\\' then begin Buffer.add_char b '\\'; Buffer.add_char b c end
        else if c >= ' ' && c < '\127' then Buffer.add_char b c
        else Buffer.add_string b (Printf.sprintf "\\%03o" (Char.code c))) s;
    Buffer.add_char b '"';
    Buffer.contents b
  | PP _ | PEnd -> ""

(* # parameter. The white space of the argument is not kept: tokens are set apart by one space
   only where they would otherwise run together. *)
let stringify (toks : ptok list) : string =
  let b = Buffer.create 32 in
  let wordy s = s <> "" && Bytes.get id_char (Char.code s.[String.length s - 1]) <> '\000' in
  let prev = ref "" in
  List.iter (fun t ->
      let s = spelling t in
      if wordy !prev && s <> "" && Bytes.get id_char (Char.code s.[0]) <> '\000' then Buffer.add_char b ' ';
      Buffer.add_string b s; prev := s) toks;
  Buffer.contents b

let paste_tok st (a : ptok) (b : ptok) : ptok =
  let all_id s =
    let ok = ref true in
    String.iter (fun c -> if Bytes.get id_char (Char.code c) = '\000' then ok := false) s; !ok in
  match a, b with
  | (PId x | PIdNE x), (PId y | PIdNE y) -> (intern st.syms (x.name ^ y.name)).pid
  | (PId x | PIdNE x), PNum y when all_id y -> (intern st.syms (x.name ^ y)).pid
  | PNum x, (PId y | PIdNE y) -> PNum (x ^ y.name)
  | PNum x, PNum y -> PNum (x ^ y)
  | PNum x, PP (Punct ".") -> PNum (x ^ ".")
  | PP (Punct "."), PNum y when y <> "" && y.[0] >= '0' && y.[0] <= '9' -> PNum ("." ^ y)
  | PP (Punct x), PP (Punct y) ->
    (match Hashtbl.find_opt punct_tbl (x ^ y) with
     | Some p -> p
     | None -> err st (Printf.sprintf "pasting \"%s\" and \"%s\" does not give a valid preprocessing token" x y))
  | _ -> err st (Printf.sprintf "pasting \"%s\" and \"%s\" does not give a valid preprocessing token" (spelling a) (spelling b))

(* The tokens of a ## chain, put before [acc] in reverse. *)
let paste_chain st (elems : belem list) (args : ptok list array) (acc : ptok list) : ptok list =
  let operand = function ETok t -> [t] | EParam i -> args.(i) in
  let rec go elems (chain : ptok list) =       (* chain: the result so far, last token first *)
    match elems with
    | [] -> chain
    | e :: rest ->
      (match operand e, chain with
       | [], _ -> go rest chain                (* a placemarker *)
       | l, [] -> go rest (List.rev l)
       | t :: tl, last :: before -> go rest (List.rev_append tl (paste_tok st last t :: before))) in
  go elems [] @ acc

(* ---- directives and the tokens of the file ---- *)

let skip_line lx =                    (* to the end of a directive's line, comments included *)
  while lex lx true != PEnd do () done

let read_line lx : ptok list =
  let rec go acc = match lex lx true with PEnd -> List.rev acc | t -> go (t :: acc) in
  go []

type branch = BElif | BElse | BEndif

(* Passes a group that is not kept, without making tokens of it, and stops after the name of the
   #elif, #else or #endif that ends it. *)
let skip_group lx : branch =
  let src = lx.src and len = lx.len in
  (* the end of the current line: a comment may carry it over several, and a quote hides // and /* *)
  let rec eol j =
    if j >= len then j
    else match String.unsafe_get src j with
      | '\n' -> j
      | '/' when j + 1 < len && String.unsafe_get src (j + 1) = '*' -> eol (skip_block lx (j + 2))
      | '/' when j + 1 < len && String.unsafe_get src (j + 1) = '/' -> to_eol src len j
      | ('"' | '\'') as q -> eol (quote q (j + 1))
      | _ -> eol (j + 1)
  and quote q j =
    if j >= len then j
    else
      let c = String.unsafe_get src j in
      if c = q then j + 1
      else if c = '\n' then j
      else if c = '\\' && j + 1 < len && String.unsafe_get src (j + 1) <> '\n' then quote q (j + 2)
      else quote q (j + 1) in
  let rec hspace j =
    if j >= len then j
    else match String.unsafe_get src j with
      | ' ' | '\t' | '\r' | '\011' | '\012' -> hspace (j + 1)
      | '/' when j + 1 < len && String.unsafe_get src (j + 1) = '*' -> hspace (skip_block lx (j + 2))
      | _ -> j in
  let rec line depth j =
    let j = eol j in
    if j >= len then raise (Error ("#if without #endif", lx.line));
    lx.line <- lx.line + 1;
    let j = hspace (j + 1) in
    if j < len && String.unsafe_get src j = '#' then begin
      let j = hspace (j + 1) in
      let k = scan_id src len j in
      let is s = k - j = String.length s && (let rec eq i = i = k - j || (String.unsafe_get src (j + i) = String.unsafe_get s i && eq (i + 1)) in eq 0) in
      if is "if" || is "ifdef" || is "ifndef" then line (depth + 1) k
      else if is "endif" then (if depth = 0 then begin lx.pos <- k; BEndif end else line (depth - 1) k)
      else if depth = 0 && is "else" then begin lx.pos <- k; BElse end
      else if depth = 0 && is "elif" then begin lx.pos <- k; BElif end
      else line depth k
    end
    else line depth j in
  let r = line 0 lx.pos in
  lx.bol <- false;
  r

let add_macro (s : sym) kind = s.mac <- { mname = s.name; kind; disabled = false }

let define st lx =
  let name = match lex lx true with
    | PId n -> n
    | _ -> err st "#define needs a macro name" in
  if name.name = "defined" then err st "\"defined\" cannot be a macro name";
  let fn = lx.pos < lx.len && String.unsafe_get lx.src lx.pos = '(' in
  let params = ref [] and variadic = ref false in
  if fn then begin
    ignore (lex lx true);
    let rec go first =
      match lex lx true with
      | PP (Punct ")") when first -> ()
      | PId p ->
        params := p :: !params;
        (match lex lx true with
         | PP (Punct ",") -> go false
         | PP (Punct ")") -> ()
         | PP (Punct "...") ->
           (* a named variadic parameter (GNU) *)
           variadic := true;
           if lex lx true != p_rparen then err st "expected \")\" in the parameters of a macro"
         | _ -> err st "expected \",\" or \")\" in the parameters of a macro")
      | PP (Punct "...") ->
        variadic := true; params := intern st.syms "__VA_ARGS__" :: !params;
        if lex lx true != p_rparen then err st "expected \")\" in the parameters of a macro"
      | _ -> err st "expected a parameter name" in
    go true
  end;
  let params = Array.of_list (List.rev !params) in
  let body = read_line lx in
  let param_index (s : sym) =
    let r = ref (-1) in
    Array.iteri (fun i p -> if p == s then r := i) params; !r in
  let has_ops = List.exists (fun t -> t == p_hash || t == p_hashhash) body in
  if not fn && not has_ops then add_macro name (MObj body)
  else begin
    (* parameters and # *)
    let rec elems = function
      | [] -> []
      | t :: PId p :: rest when fn && t == p_hash && param_index p >= 0 -> `Str (param_index p) :: elems rest
      | t :: _ when fn && t == p_hash -> err st "# is not followed by a macro parameter"
      | PId p :: rest when fn && param_index p >= 0 -> `Param (param_index p) :: elems rest
      | t :: rest -> `Tok t :: elems rest in
    let es = elems body in
    (match es with `Tok t :: _ when t == p_hashhash -> err st "## at the start of a macro's replacement" | _ -> ());
    let to_elem = function
      | `Tok t -> ETok t
      | `Param i -> EParam i
      | `Str _ -> err st "# next to ## is not supported" in
    let is_paste = function `Tok t -> t == p_hashhash | _ -> false in
    let rec group = function
      | [] -> []
      | a :: op :: rest when is_paste op ->
        let rec chain acc = function
          | op :: b :: rest when is_paste op -> chain (to_elem b :: acc) rest
          | [op] when is_paste op -> err st "## at the end of a macro's replacement"
          | rest -> List.rev acc, rest in
        let c, rest = chain [to_elem a] (op :: rest) in
        BPaste c :: group rest
      | `Tok t :: rest -> BTok t :: group rest
      | `Param i :: rest -> BParam i :: group rest
      | `Str i :: rest -> BStr i :: group rest in
    let items = group es in
    if fn then add_macro name (MFn (Array.length params, !variadic, items))
    else begin
      (* an object-like macro with ##: pasted once, now *)
      let toks = List.concat_map (function
          | BTok t -> [t]
          | BPaste c -> List.rev (paste_chain st c [||] [])
          | BParam _ | BStr _ -> []) items in
      add_macro name (MObj toks)
    end
  end

(* The next token after full macro replacement, the arguments of a macro, and what #if is given
   are all read through [raw]: from the tokens waiting to be read again, and then from the file. *)
let rec raw st : ptok =
  match st.stack with
  | f :: rest ->
    (match f.toks with
     | t :: tl -> f.toks <- tl; st.from_file <- false; t
     | [] -> f.mac.disabled <- false; st.stack <- rest; raw st)
  | [] ->
    if st.isolated then begin st.from_file <- false; PEnd end
    else if st.peeked != PEnd then begin
      let t = st.peeked in
      st.peeked <- PEnd;
      st.from_file <- true;
      st.tok_line <- st.peeked_line;
      if st.in_call = 0 then begin
        st.inv_line <- st.peeked_line;
        if st.inv_file != st.peeked_file then st.inv_file <- st.peeked_file
      end;
      t
    end else begin
      let t = file_tok st in
      st.from_file <- true;
      let lx = st.lx in
      st.tok_line <- lx.tline;
      if st.in_call = 0 then begin
        st.inv_line <- lx.tline;
        if st.inv_file != lx.lfile then st.inv_file <- lx.lfile
      end;
      t
    end

and file_tok st : ptok =
  let lx = st.lx in
  let t = lex lx false in
  if t == p_hash && lx.tbol then begin directive st lx; file_tok st end
  else if t == PEnd then begin
    if lx.conds <> [] then raise (Error ("#if without #endif", lx.line));
    match st.lxstack with
    | [] -> PEnd
    | p :: rest -> st.lx <- p; st.lxstack <- rest; file_tok st
  end
  else t

and directive st lx =
  match lex lx true with
  | PEnd -> ()
  | PId d ->
    (match d.name with
     | "define" -> define st lx
     | "undef" ->
       (match lex lx true with
        | PId n -> n.mac <- no_macro
        | _ -> err st "#undef needs a macro name");
       skip_line lx
     | "include" -> include_ st lx
     | "if" -> let v = eval_line st lx in open_cond st lx v
     | "ifdef" ->
       (match lex lx true with
        | PId n -> skip_line lx; open_cond st lx (n.mac != no_macro)
        | _ -> err st "#ifdef needs a macro name")
     | "ifndef" ->
       (match lex lx true with
        | PId n -> skip_line lx; open_cond st lx (n.mac == no_macro)
        | _ -> err st "#ifndef needs a macro name")
     | "elif" | "else" ->
       (* the group before it was kept, so no other is *)
       (match lx.conds with
        | [] -> err st "#else or #elif without #if"
        | c :: _ -> c.taken <- true; seek_branch st lx c)
     | "endif" ->
       (match lx.conds with
        | [] -> err st "#endif without #if"
        | _ :: rest -> lx.conds <- rest; skip_line lx)
     | "error" ->
       let i = lx.pos in
       let j = to_eol lx.src lx.len i in
       raise (Error ("#error" ^ String.sub lx.src i (j - i), lx.line))
     | "line" ->
       (* #line N "file": the next line is line N of that file, for __LINE__, __FILE__ and positions *)
       let j = to_eol lx.src lx.len lx.pos in
       let text = String.sub lx.src lx.pos (j - lx.pos) in
       let n = String.length text in
       let i = ref 0 in
       while !i < n && (text.[!i] = ' ' || text.[!i] = '\t') do incr i done;
       let d = !i in
       while !i < n && text.[!i] >= '0' && text.[!i] <= '9' do incr i done;
       if !i > d then begin
         lx.line <- int_of_string (String.sub text d (!i - d)) - 1;
         while !i < n && (text.[!i] = ' ' || text.[!i] = '\t') do incr i done;
         if !i < n && text.[!i] = '"' then begin
           let b = Buffer.create 32 in
           incr i;
           while !i < n && text.[!i] <> '"' do
             if text.[!i] = '\\' && !i + 1 < n then incr i;
             Buffer.add_char b text.[!i];
             incr i
           done;
           lx.lfile <- Buffer.contents b
         end
       end;
       lx.pos <- j
     | "pragma" | "warning" | "ident" -> lx.pos <- to_eol lx.src lx.len lx.pos
     | name -> err st (Printf.sprintf "unknown directive #%s" name))
  | t -> err st (Printf.sprintf "unknown directive #%s" (spelling t))

and open_cond st lx v =
  let c = { taken = v } in
  lx.conds <- c :: lx.conds;
  if not v then seek_branch st lx c

(* the group at hand is not kept: goes to the next group of its #if that is, or to its #endif *)
and seek_branch st lx c =
  match skip_group lx with
  | BEndif -> lx.conds <- List.tl lx.conds; skip_line lx
  | BElse -> skip_line lx; if c.taken then seek_branch st lx c else c.taken <- true
  | BElif ->
    if c.taken then seek_branch st lx c
    else if eval_line st lx then c.taken <- true
    else seek_branch st lx c

and include_ st lx =
  let src = lx.src and len = lx.len in
  let rec sp j = if j < len && (String.unsafe_get src j = ' ' || String.unsafe_get src j = '\t') then sp (j + 1) else j in
  let i = sp lx.pos in
  let close = if i < len && src.[i] = '"' then '"' else if i < len && src.[i] = '<' then '>' else err st "#include needs \"file\" or <file>" in
  let e = to_eol src len i in
  let j = match String.index_from_opt src (i + 1) close with
    | Some j when j < e -> j
    | _ -> err st "#include: the file name is not closed" in
  let name = String.sub src (i + 1) (j - i - 1) in
  lx.pos <- j + 1;
  skip_line lx;
  match st.include_text name with
  | None -> ()
  | Some text ->
    if List.length st.lxstack > 100 then err st "#include nested too deeply";
    st.lxstack <- lx :: st.lxstack;
    st.lx <- new_lexer st.syms name text

(* the value of the rest of an #if or #elif line *)
and eval_line st lx : bool =
  let line = lx.line in
  let toks = read_line lx in
  let one b = PNum (if b then "1" else "0") in
  let rec defs = function
    | PId { name = "defined"; _ } :: PId n :: rest -> one (n.mac != no_macro) :: defs rest
    | PId { name = "defined"; _ } :: l :: PId n :: r :: rest when l == p_lparen && r == p_rparen -> one (n.mac != no_macro) :: defs rest
    | PId { name = "defined"; _ } :: _ -> raise (Error ("\"defined\" without a macro name", line))
    | t :: rest -> t :: defs rest
    | [] -> [] in
  let toks = Array.of_list (expand_list st (defs toks)) in
  let n = Array.length toks in
  let pos = ref 0 in
  let fail msg = raise (Error ("#if: " ^ msg, line)) in
  let peek () = if !pos < n then toks.(!pos) else PEnd in
  let adv () = incr pos in
  let bool b = if b then 1L else 0L in
  let ucmp a b = Int64.compare (Int64.add a Int64.min_int) (Int64.add b Int64.min_int) in
  let prec t =
    if t == p_oror then 1 else if t == p_andand then 2 else if t == p_pipe then 3 else if t == p_caret then 4
    else if t == p_amp then 5 else if t == p_eq || t == p_ne then 6
    else if t == p_lt || t == p_gt || t == p_le || t == p_ge then 7
    else if t == p_shl || t == p_shr then 8 else if t == p_plus || t == p_minus then 9
    else if t == p_star || t == p_slash || t == p_percent then 10 else -1 in
  (* [ev]: the value is wanted; the other operand of && and || and the other arm of ?: are only read *)
  let rec primary ev : int64 * bool =
    match peek () with
    | PNum s -> adv (); (match conv_num s line with IntLit (v, u, _) -> v, u | _ -> fail "a floating constant")
    | PChr v -> adv (); v, false
    | PId name | PIdNE name ->
      adv ();
      if peek () == p_lparen then fail (Printf.sprintf "\"%s\" is not defined as a macro taking arguments" name.name);
      0L, false
    | t when t == p_lparen ->
      adv ();
      let v = ternary ev in
      if peek () != p_rparen then fail "expected \")\"";
      adv (); v
    | PEnd -> fail "the expression is not complete"
    | t -> fail (Printf.sprintf "unexpected \"%s\"" (spelling t))
  and unary ev =
    let t = peek () in
    if t == p_bang then begin adv (); let v, _ = unary ev in bool (v = 0L), false end
    else if t == p_tilde then begin adv (); let v, u = unary ev in Int64.lognot v, u end
    else if t == p_minus then begin adv (); let v, u = unary ev in Int64.neg v, u end
    else if t == p_plus then begin adv (); unary ev end
    else primary ev
  and binary ev minp =
    let lhs = ref (unary ev) in
    let continue = ref true in
    while !continue do
      let t = peek () in
      let p = prec t in
      if p < 0 || p < minp then continue := false
      else begin
        adv ();
        let a, au = !lhs in
        if t == p_andand then begin
          let b, _ = binary (ev && a <> 0L) (p + 1) in lhs := (bool (a <> 0L && b <> 0L), false)
        end else if t == p_oror then begin
          let b, _ = binary (ev && a = 0L) (p + 1) in lhs := (bool (a <> 0L || b <> 0L), false)
        end else begin
          let b, bu = binary ev (p + 1) in
          let u = au || bu in
          let cmp = if u then ucmp a b else Int64.compare a b in
          lhs :=
            if t == p_pipe then Int64.logor a b, u
            else if t == p_caret then Int64.logxor a b, u
            else if t == p_amp then Int64.logand a b, u
            else if t == p_eq then bool (a = b), false
            else if t == p_ne then bool (a <> b), false
            else if t == p_lt then bool (cmp < 0), false
            else if t == p_gt then bool (cmp > 0), false
            else if t == p_le then bool (cmp <= 0), false
            else if t == p_ge then bool (cmp >= 0), false
            else if t == p_shl then Int64.shift_left a (Int64.to_int b land 63), au
            else if t == p_shr then (if au then Int64.shift_right_logical a (Int64.to_int b land 63) else Int64.shift_right a (Int64.to_int b land 63)), au
            else if t == p_plus then Int64.add a b, u
            else if t == p_minus then Int64.sub a b, u
            else if t == p_star then Int64.mul a b, u
            else if b = 0L then (if ev then fail "division by zero" else 0L, u)
            else if t == p_slash then (if u then Int64.unsigned_div a b else Int64.div a b), u
            else (if u then Int64.unsigned_rem a b else Int64.rem a b), u
        end
      end
    done;
    !lhs
  and ternary ev =
    let c, cu = binary ev 1 in
    if peek () == p_question then begin
      adv ();
      let a, au = ternary (ev && c <> 0L) in
      if peek () != p_colon then fail "expected \":\"";
      adv ();
      let b, bu = ternary (ev && c = 0L) in
      (if c <> 0L then a else b), au || bu
    end else c, cu in
  let v, _ = ternary true in
  if !pos < n then fail (Printf.sprintf "unexpected \"%s\"" (spelling toks.(!pos)));
  v <> 0L

(* [toks] after full macro replacement, as if they were all there is *)
and expand_list st (toks : ptok list) : ptok list =
  if not (List.exists (function PId n -> n.mac != no_macro | _ -> false) toks) then toks
  else begin
    let stack = st.stack and isolated = st.isolated and in_call = st.in_call in
    st.stack <- [{ toks; mac = no_macro }];
    st.isolated <- true;
    st.in_call <- in_call + 1;
    let rec go acc = match next st with PEnd -> List.rev acc | t -> go (t :: acc) in
    let r = go [] in
    st.stack <- stack; st.isolated <- isolated; st.in_call <- in_call;
    r
  end

(* the next token, with every macro replaced *)
and next st : ptok =
  match raw st with
  | PId name as t ->
    let m = name.mac in
    if m == no_macro then t
    else begin
       if m.disabled then name.pne
       else match m.kind with
         | MObj body ->
           if body != [] then begin
             m.disabled <- true;
             st.stack <- { toks = body; mac = m } :: st.stack
           end;
           next st
         | MFile -> PStr st.inv_file
         | MLine -> PNum (string_of_int st.inv_line)
         | MFn (np, variadic, body) ->
           st.in_call <- st.in_call + 1;
           let t2 = raw st in
           if t2 == p_lparen then begin
             let args = collect_args st m np variadic in
             st.in_call <- st.in_call - 1;
             let toks = subst st body args in
             m.disabled <- true;
             st.stack <- { toks; mac = m } :: st.stack;
             next st
           end else begin
             st.in_call <- st.in_call - 1;
             (* not a use of the macro: the token read to find out is read again *)
             if t2 != PEnd then begin
               if st.from_file then begin
                 st.peeked <- t2; st.peeked_line <- st.tok_line; st.peeked_file <- st.lx.lfile
               end
               else st.stack <- { toks = [t2]; mac = no_macro } :: st.stack
             end;
             t
           end
    end
  | t -> t

and collect_args st m np variadic : ptok list array =
  let line = st.lx.line in
  let args = ref [] and cur = ref [] and depth = ref 0 and n = ref 0 in
  let fin = ref false in
  while not !fin do
    let t = raw st in
    if t == PEnd then raise (Error (Printf.sprintf "the arguments of the macro \"%s\" are not closed" m.mname, line))
    else if t == p_lparen then begin incr depth; cur := t :: !cur end
    else if t == p_rparen then begin
      if !depth = 0 then fin := true else begin decr depth; cur := t :: !cur end
    end
    else if t == p_comma && !depth = 0 && not (variadic && !n >= np - 1) then begin
      args := List.rev !cur :: !args; cur := []; incr n
    end
    else match t with
      | PId name ->
        (* a name whose macro is being replaced here stays out of reach wherever it ends up; and
           __LINE__ written in the file as an argument is its own line, not the line of the macro *)
        let m = name.mac in
        cur := (if m.disabled then name.pne
                else if m.kind == MLine && st.from_file then PNum (string_of_int st.tok_line)
                else t) :: !cur
      | _ -> cur := t :: !cur
  done;
  let args = Array.of_list (List.rev (List.rev !cur :: !args)) in
  let got = Array.length args in
  if got = np then args
  else if np = 0 && got = 1 && args.(0) = [] then [||]
  else if variadic && got = np - 1 then Array.append args [| [] |]
  else raise (Error (Printf.sprintf "the macro \"%s\" takes %d argument%s and is given %d" m.mname np (if np = 1 then "" else "s") got, line))

and subst st (body : bitem list) (args : ptok list array) : ptok list =
  let n = Array.length args in
  let expanded : ptok list option array = if n = 0 then [||] else Array.make n None in
  let get i =
    match expanded.(i) with
    | Some l -> l
    | None -> let l = expand_list st args.(i) in expanded.(i) <- Some l; l in
  let rec go items acc =
    match items with
    | [] -> List.rev acc
    | BTok t :: r -> go r (t :: acc)
    | BParam i :: r -> go r (List.rev_append (get i) acc)
    | BStr i :: r -> go r (PStr (stringify args.(i)) :: acc)
    | BPaste c :: r -> go r (paste_chain st c args acc) in
  go body []

(* ---- the whole of it ---- *)

let no_token = { tok = Eof; line = 0; file = "" }     (* what fills the part of the result not yet written *)

let preprocess ~(defines : (string * string) list) ~(include_text : string -> string option) ~(file : string)
    (text : string) : token array =
  let syms = new_symtab () in
  let st = {
    syms; include_text; stack = []; isolated = false;
    lx = new_lexer syms file text; lxstack = [];
    peeked = PEnd; peeked_line = 0; peeked_file = file; from_file = false; tok_line = 1; in_call = 0;
    inv_line = 1; inv_file = file;
  } in
  add_macro (intern syms "__FILE__") MFile;
  add_macro (intern syms "__LINE__") MLine;
  add_macro (intern syms "__STDC__") (MObj [PNum "1"]);
  add_macro (intern syms "__STDC_VERSION__") (MObj [PNum "201112L"]);
  List.iter (fun (name, body) ->
      let body = String.map (fun c -> if c = '\n' then ' ' else c) body in
      add_macro (intern syms name) (MObj (read_line (new_lexer syms "<define>" body)))) defines;
  let cap = ref (String.length text / 5 + 16384) in
  let dummy = no_token in
  let arr = ref (Array.make !cap dummy) and n = ref 0 in
  let push tok =
    if !n = !cap then begin
      let bigger = Array.make (!cap * 2) dummy in
      Array.blit !arr 0 bigger 0 !n;
      arr := bigger; cap := !cap * 2
    end;
    Array.unsafe_set !arr !n { tok; line = st.inv_line; file = st.inv_file };
    incr n in
  let rec run () =
    match next st with
    | PEnd -> ()
    | PId s | PIdNE s -> push s.itok; run ()
    | PP t -> push t; run ()
    | PNum s -> push (conv_num s st.inv_line); run ()
    | PChr v -> push (IntLit (v, false, false)); run ()
    | PStr s ->
      (* phase 6: string literals side by side are one *)
      (if !n > 0 then
         match (Array.unsafe_get !arr (!n - 1)) with
         | { tok = StrLit prev; _ } as t -> Array.unsafe_set !arr (!n - 1) { t with tok = StrLit (prev ^ s) }
         | _ -> push (StrLit s)
       else push (StrLit s));
      run () in
  run ();
  push Eof;
  Array.sub !arr 0 !n
