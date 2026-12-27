(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The part of TOML that manifests and lock files are written in (section 3.8.1): tables,
   arrays of tables, dotted and quoted keys, strings, integers, floats, booleans, arrays and
   inline tables. Dates and multi-line strings are not read. One pass over the text; a table
   keeps its keys in the order they were written, with the line of each. *)

type value =
  | String of string
  | Int of int
  | Float of float
  | Bool of bool
  | Array of value list
  | Table of table

(* key, value, line *)
and table = (string * value * int) list

exception Error of int * string

let fail line fmt = Printf.ksprintf (fun m -> raise (Error (line, m))) fmt

(* ---------- building ---------- *)

(* While a file is read its tables can still grow, so they are kept in this form. *)
type node =
  | Leaf of value
  | Tbl of tbl
  | Tbls of tbl list ref   (* an array of tables, the last one first *)

(* [index] is made once a table has many keys, so that a table of thousands is not searched from
   its start for each of them *)
and tbl = { mutable items : (string * node * int) list; mutable count : int; mutable index : (string, node) Hashtbl.t option; mutable defined : bool; mutable inline : bool }

let new_tbl () = { items = []; count = 0; index = None; defined = false; inline = false }

let find (t : tbl) k =
  match t.index with
  | Some h -> Hashtbl.find_opt h k
  | None -> let rec go = function [] -> None | (k', n, _) :: r -> if String.equal k k' then Some n else go r in go t.items

let add (t : tbl) k (n : node) line =
  t.items <- (k, n, line) :: t.items;
  t.count <- t.count + 1;
  match t.index with
  | Some h -> Hashtbl.replace h k n
  | None ->
      if t.count > 32 then begin
        let h = Hashtbl.create 128 in
        List.iter (fun (k, n, _) -> Hashtbl.replace h k n) t.items;
        t.index <- Some h
      end

let rec freeze_tbl (t : tbl) : table = List.rev_map (fun (k, n, l) -> (k, freeze n, l)) t.items

and freeze = function
  | Leaf v -> v
  | Tbl t -> Table (freeze_tbl t)
  | Tbls ts -> Array (List.rev_map (fun t -> Table (freeze_tbl t)) !ts)

(* ---------- reading ---------- *)

type st = { s : string; mutable i : int; mutable line : int }

let peek st = if st.i < String.length st.s then st.s.[st.i] else '\000'
let at_end st = st.i >= String.length st.s

(* spaces and tabs *)
let blanks st = while (not (at_end st)) && (peek st = ' ' || peek st = '\t') do st.i <- st.i + 1 done

let comment st =
  if peek st = '#' then
    while (not (at_end st)) && peek st <> '\n' do
      let c = peek st in
      if (c < ' ' && c <> '\t' && c <> '\r') || c = '\127' then fail st.line "a control character in a comment";
      st.i <- st.i + 1
    done

(* blanks, comments and line ends: what may stand between the values of an array *)
let rec gaps st =
  blanks st;
  comment st;
  if peek st = '\r' && st.i + 1 < String.length st.s && st.s.[st.i + 1] = '\n' then st.i <- st.i + 1;
  if (not (at_end st)) && peek st = '\n' then begin st.i <- st.i + 1; st.line <- st.line + 1; gaps st end

let end_of_line st =
  blanks st;
  comment st;
  if peek st = '\r' then st.i <- st.i + 1;
  if at_end st then ()
  else if peek st = '\n' then begin st.i <- st.i + 1; st.line <- st.line + 1 end
  else fail st.line "unexpected '%c' after a value" (peek st)

let max_depth = 64

let is_bare c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '-'

let add_utf8 b line cp =
  if cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF) then fail line "\\u escape of a value that is not a character";
  if cp < 0x80 then Buffer.add_char b (Char.chr cp)
  else if cp < 0x800 then begin Buffer.add_char b (Char.chr (0xC0 lor (cp lsr 6))); Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))) end
  else if cp < 0x10000 then begin
    Buffer.add_char b (Char.chr (0xE0 lor (cp lsr 12)));
    Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F)))
  end else begin
    Buffer.add_char b (Char.chr (0xF0 lor (cp lsr 18)));
    Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 12) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F)))
  end

let basic_string st =
  (* at the opening quote *)
  if st.i + 2 < String.length st.s && st.s.[st.i + 1] = '"' && st.s.[st.i + 2] = '"' then fail st.line "multi-line strings are not read";
  st.i <- st.i + 1;
  let start = st.i in
  (* most strings have no escape: find the end, and copy only when one turns up *)
  let n = String.length st.s in
  let j = ref start in
  while !j < n && (let c = String.unsafe_get st.s !j in c <> '"' && c <> '\\' && c >= ' ' && c <> '\127') do incr j done;
  if !j < n && st.s.[!j] = '"' then begin st.i <- !j + 1; String.sub st.s start (!j - start) end
  else begin
    let b = Buffer.create 32 in
    Buffer.add_substring b st.s start (!j - start);
    st.i <- !j;
    let fin = ref false in
    while not !fin do
      if at_end st then fail st.line "a string does not end";
      let c = peek st in
      st.i <- st.i + 1;
      if c = '"' then fin := true
      else if c = '\\' then begin
        if at_end st then fail st.line "a string does not end";
        let e = peek st in
        st.i <- st.i + 1;
        match e with
        | 'b' -> Buffer.add_char b '\b' | 't' -> Buffer.add_char b '\t' | 'n' -> Buffer.add_char b '\n'
        | 'f' -> Buffer.add_char b '\012' | 'r' -> Buffer.add_char b '\r' | '"' -> Buffer.add_char b '"'
        | '\\' -> Buffer.add_char b '\\'
        | 'u' | 'U' ->
            let len = if e = 'u' then 4 else 8 in
            if st.i + len > n then fail st.line "a \\u escape is cut short";
            let hex = String.sub st.s st.i len in
            if not (String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) hex) then fail st.line "a \\u escape takes hexadecimal digits";
            st.i <- st.i + len;
            add_utf8 b st.line (int_of_string ("0x" ^ hex))
        | _ -> fail st.line "unknown escape '\\%c' in a string" e
      end
      else if (c < ' ' && c <> '\t') || c = '\127' then fail st.line "a string holds a control character or runs past the end of its line"
      else Buffer.add_char b c
    done;
    Buffer.contents b
  end

let literal_string st =
  if st.i + 2 < String.length st.s && st.s.[st.i + 1] = '\'' && st.s.[st.i + 2] = '\'' then fail st.line "multi-line strings are not read";
  st.i <- st.i + 1;
  let start = st.i in
  while (not (at_end st)) && peek st <> '\'' do
    let c = peek st in
    if (c < ' ' && c <> '\t') || c = '\127' then fail st.line "a string holds a control character or runs past the end of its line";
    st.i <- st.i + 1
  done;
  if at_end st then fail st.line "a string does not end";
  st.i <- st.i + 1;
  String.sub st.s start (st.i - 1 - start)

let key_part st =
  match peek st with
  | '"' -> basic_string st
  | '\'' -> literal_string st
  | c when is_bare c ->
      let start = st.i in
      while (not (at_end st)) && is_bare (peek st) do st.i <- st.i + 1 done;
      String.sub st.s start (st.i - start)
  | _ -> if at_end st then fail st.line "a key is missing" else fail st.line "'%c' cannot start a key" (peek st)

(* a.b.c, with blanks allowed around the dots *)
let key st =
  let rec go acc n =
    if n > max_depth then fail st.line "a key has too many parts";
    blanks st;
    let k = key_part st in
    blanks st;
    if peek st = '.' then begin st.i <- st.i + 1; go (k :: acc) (n + 1) end else List.rev (k :: acc) in
  go [] 0

let rec value st depth : value =
  if depth > max_depth then fail st.line "values are nested too deeply";
  match peek st with
  | '"' -> String (basic_string st)
  | '\'' -> String (literal_string st)
  | '[' ->
      st.i <- st.i + 1;
      let rec items acc =
        gaps st;
        if peek st = ']' then begin st.i <- st.i + 1; List.rev acc end
        else begin
          let v = value st (depth + 1) in
          gaps st;
          if peek st = ',' then begin st.i <- st.i + 1; items (v :: acc) end
          else if peek st = ']' then begin st.i <- st.i + 1; List.rev (v :: acc) end
          else fail st.line "an array's values are separated by ',' and end with ']'"
        end in
      Array (items [])
  | '{' ->
      st.i <- st.i + 1;
      let t = new_tbl () in
      blanks st;
      if peek st = '}' then st.i <- st.i + 1
      else begin
        let rec pairs () =
          let line = st.line in
          let k = key st in
          if peek st <> '=' then fail st.line "a key is followed by '='";
          st.i <- st.i + 1;
          blanks st;
          let v = value st (depth + 1) in
          set t k (Leaf v) line;
          blanks st;
          if peek st = ',' then begin st.i <- st.i + 1; pairs () end
          else if peek st = '}' then st.i <- st.i + 1
          else fail st.line "an inline table's entries are separated by ',' and end with '}' on the same line" in
        pairs ()
      end;
      Table (freeze_tbl t)
  | _ ->
      let start = st.i in
      while (not (at_end st)) && (let c = peek st in is_bare c || c = '+' || c = '.' || c = ':') do st.i <- st.i + 1 done;
      let w = String.sub st.s start (st.i - start) in
      if w = "true" then Bool true
      else if w = "false" then Bool false
      else if w = "" then (if at_end st || peek st = '\n' || peek st = '\r' then fail st.line "a value is missing" else fail st.line "'%c' cannot start a value" (peek st))
      else begin
        let plain = String.concat "" (String.split_on_char '_' w) in
        if plain = "" || plain = "+" || plain = "-" then fail st.line "'%s' is not a value (strings are written in quotes)" w;
        let digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s in
        let body = if plain.[0] = '+' || plain.[0] = '-' then String.sub plain 1 (String.length plain - 1) else plain in
        if digits body && String.length body <= 18 && (body = "0" || body.[0] <> '0') && not (String.length w > 0 && (w.[0] = '_' || w.[String.length w - 1] = '_')) then Int (int_of_string plain)
        else
          match String.index_opt body '.' with
          | Some d when digits (String.sub body 0 d) && digits (String.sub body (d + 1) (String.length body - d - 1)) ->
              (match float_of_string_opt plain with Some f -> Float f | None -> fail st.line "'%s' is not a value" w)
          | _ -> fail st.line "'%s' is not a value (strings are written in quotes)" w
      end

(* give the dotted key [k] of [t] the node [n] *)
and set (t : tbl) (k : string list) (n : node) line =
  match k with
  | [] -> ()
  | [ last ] ->
      if find t last <> None then fail line "the key '%s' is given twice" last;
      add t last n line
  | part :: rest -> (
      match find t part with
      | None ->
          let sub = new_tbl () in
          add t part (Tbl sub) line;
          set sub rest n line
      | Some (Tbl sub) when not sub.inline -> set sub rest n line
      | Some _ -> fail line "'%s' is already a value, and cannot hold the key '%s'" part (String.concat "." rest))

(* the table a header names, made on the way if it is not there *)
let rec descend (t : tbl) (k : string list) line : tbl =
  match k with
  | [] -> t
  | part :: rest -> (
      match find t part with
      | None ->
          let sub = new_tbl () in
          add t part (Tbl sub) line;
          descend sub rest line
      | Some (Tbl sub) when not sub.inline -> descend sub rest line
      | Some (Tbls ts) -> (match !ts with last :: _ -> descend last rest line | [] -> fail line "'%s' is empty" part)
      | Some _ -> fail line "'%s' is already a value, and cannot be a table" part)

let parse (s : string) : table =
  let st = { s; i = 0; line = 1 } in
  (* a byte order mark is not part of the text *)
  if String.length s >= 3 && s.[0] = '\xEF' && s.[1] = '\xBB' && s.[2] = '\xBF' then st.i <- 3;
  let root = new_tbl () in
  let cur = ref root in
  while not (at_end st) do
    gaps st;
    if not (at_end st) then begin
      let line = st.line in
      if peek st = '[' then begin
        st.i <- st.i + 1;
        let many = peek st = '[' in
        if many then st.i <- st.i + 1;
        let k = key st in
        if peek st <> ']' then fail st.line "a table's name ends with ']'";
        st.i <- st.i + 1;
        if many then begin
          if peek st <> ']' then fail st.line "an array of tables is named in [[ ]]";
          st.i <- st.i + 1
        end;
        let rec split acc = function [ x ] -> (List.rev acc, x) | x :: r -> split (x :: acc) r | [] -> assert false in
        let parents, last = split [] k in
        let parent = descend root parents line in
        if many then begin
          let fresh = new_tbl () in
          fresh.defined <- true;
          (match find parent last with
           | None -> add parent last (Tbls (ref [ fresh ])) line
           | Some (Tbls ts) -> ts := fresh :: !ts
           | Some _ -> fail line "'%s' is already a value, and cannot be an array of tables" last);
          cur := fresh
        end else begin
          match find parent last with
          | None ->
              let fresh = new_tbl () in
              fresh.defined <- true;
              add parent last (Tbl fresh) line;
              cur := fresh
          | Some (Tbl t) when (not t.defined) && not t.inline -> t.defined <- true; cur := t
          | Some (Tbl _) -> fail line "the table [%s] is given twice" (String.concat "." k)
          | Some _ -> fail line "'%s' is already a value, and cannot be a table" last
        end;
        end_of_line st
      end else begin
        let k = key st in
        if peek st <> '=' then fail st.line "a key is followed by '='";
        st.i <- st.i + 1;
        blanks st;
        let v = value st 0 in
        let n = match v with Table items -> let t = new_tbl () in List.iter (fun (k, v, l) -> add t k (Leaf v) l) items; t.inline <- true; t.defined <- true; Tbl t | v -> Leaf v in
        set !cur k n line;
        end_of_line st
      end
    end
  done;
  freeze_tbl root

(* ---------- looking up ---------- *)

let get (t : table) k = let rec go = function [] -> None | (k', v, _) :: r -> if String.equal k k' then Some v else go r in go t
let line_of (t : table) k = let rec go = function [] -> 0 | (k', _, l) :: r -> if String.equal k k' then l else go r in go t

(* ---------- writing ---------- *)

let quote (s : string) : string =
  let plain = String.for_all (fun c -> c >= ' ' && c <> '"' && c <> '\\' && c <> '\127') s in
  if plain then "\"" ^ s ^ "\""
  else begin
    let b = Buffer.create (String.length s + 8) in
    Buffer.add_char b '"';
    String.iter (fun c -> match c with
        | '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\" | '\n' -> Buffer.add_string b "\\n"
        | '\t' -> Buffer.add_string b "\\t" | '\r' -> Buffer.add_string b "\\r"
        | c when c < ' ' || c = '\127' -> Buffer.add_string b (Printf.sprintf "\\u%04X" (Char.code c))
        | c -> Buffer.add_char b c) s;
    Buffer.add_char b '"';
    Buffer.contents b
  end

let quote_key k = if k <> "" && String.for_all is_bare k then k else quote k
