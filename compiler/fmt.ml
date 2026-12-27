(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* starnite fmt (section 19.5): one style, no options.

   The parser of pass 1 gives a tree in which much of what was written is gone: `if let`,
   `let ... else`, `try ... catch`, `yield from` and the short forms of an impl are each read as
   what they stand for, a number has lost its underscores and a string its escapes. A file printed
   back from that tree would not be the file that was written. So the formatter reads the file
   twice. The tree says that the file is a program (a file that does not parse is reported and left
   alone). The text is then laid out from its tokens, which are the ones the lexer of pass 1 sees:
   every token keeps its spelling, every comment is kept, and what changes is the white space
   between them. Before anything is written, the result is read again, and it must give the lexer
   the same tokens and hold the same comments: the formatter cannot change what a program means,
   whatever its rules get wrong.

   The style:
   - four spaces for each level of a block; a line that continues a statement is one level in from
     the line that opened the bracket it is in, or from its statement when it starts with an
     operator; the variants of a data type that start with `|` line up with the first;
   - one space around a binary operator, `=`, `->` and `!`; one after `,`, `:` and `;`; none
     inside brackets, around `.` and `..`, before the brackets of a call, an index or a type's
     arguments, or after a unary `-`;
   - a comment keeps its text, with one space after `#`; one at the end of a line has two spaces
     before it, and one on a line of its own stands with the code that follows it;
   - no white space at the end of a line, at most one empty line in a row, none at the start of the
     file, one newline at the end;
   - the author's line breaks stay where they are. *)

type kind = Word | Num | Str | Op

type tok = { k : kind; text : string; sp : bool (* white space stood before it *); col : int (* the byte of its line it starts at, from 0 *) }

type line = {
  src_indent : int;              (* the column its first character stood in, from 0 *)
  toks : tok array;
  comment : string option;       (* from its '#' to the end of the line *)
  comment_col : int;             (* where that '#' stands *)
}

let is_digit c = c >= '0' && c <= '9'
let is_alpha c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_alnum c = is_alpha c || is_digit c

(* The operators of two characters, as the lexer has them, by their two characters. *)
let two_chars : bool array =
  let t = Array.make 65536 false in
  List.iter (fun o -> if String.length o = 2 then t.((Char.code o.[0] lsl 8) lor Char.code o.[1]) <- true) Lexer.ops2;
  t

(* The lines of a file, each as its tokens and its comment. The boundaries are those of
   Lexer.raw_lex; where the two disagree the check at the end refuses the result. *)
let scan (src : string) : line list =
  let n = String.length src in
  let lines = ref [] in
  let toks = ref [] and comment = ref None and comment_col = ref 0 and indent = ref 0 and started = ref false in
  let i = ref 0 and lstart = ref 0 and sp = ref false in
  let peek k = if !i + k < n then src.[!i + k] else '\000' in
  let start at = if not !started then (started := true; indent := at - !lstart) in
  let push k st = start st; toks := { k; text = String.sub src st (!i - st); sp = !sp; col = st - !lstart } :: !toks; sp := false in
  let end_line () =
    lines := { src_indent = !indent; toks = Array.of_list (List.rev !toks); comment = !comment; comment_col = !comment_col } :: !lines;
    toks := []; comment := None; indent := 0; started := false; sp := false in
  (* to the quote that ends a literal opened at [i - 1]; a backslash takes the next character *)
  let quoted q =
    while !i < n && src.[!i] <> q && src.[!i] <> '\n' do
      if src.[!i] = '\\' && !i + 1 < n && src.[!i + 1] <> '\n' then incr i;
      incr i
    done;
    if !i < n && src.[!i] = q then incr i in
  while !i < n do
    let c = src.[!i] in
    if c = '\n' then (end_line (); incr i; lstart := !i)
    else if c = ' ' || c = '\t' || c = '\r' then (sp := true; incr i)
    else if c = '#' then begin
      start !i;
      let st = !i in
      while !i < n && src.[!i] <> '\n' do incr i done;
      comment_col := st - !lstart;
      comment := Some (String.sub src st (!i - st))
    end
    else if is_digit c then begin
      let st = !i in
      if c = '0' && (peek 1 = 'x' || peek 1 = 'X') then begin
        i := !i + 2;
        while !i < n && is_alnum src.[!i] do incr i done
      end else if c = '0' && peek 1 = 'b' && (peek 2 = '0' || peek 2 = '1') then begin
        i := !i + 2;
        while !i < n && (src.[!i] = '0' || src.[!i] = '1' || src.[!i] = '_') do incr i done
      end else begin
        while !i < n && (is_digit src.[!i] || src.[!i] = '_') do incr i done;
        let is_float = ref false in
        if peek 0 = '.' && is_digit (peek 1) then begin
          is_float := true;
          incr i;
          while !i < n && (is_digit src.[!i] || src.[!i] = '_') do incr i done
        end;
        if (peek 0 = 'e' || peek 0 = 'E') && (is_digit (peek 1) || ((peek 1 = '-' || peek 1 = '+') && is_digit (peek 2))) then begin
          is_float := true;
          i := !i + 2;
          while !i < n && is_digit src.[!i] do incr i done
        end;
        (* a unit: 5ms, 64mib *)
        if (not !is_float) && is_alpha (peek 0) then while !i < n && is_alnum src.[!i] do incr i done
      end;
      push Num st
    end
    else if c = 'f' && peek 1 = '"' then begin
      let st = !i in
      i := !i + 2;
      let fin = ref false in
      while not !fin && !i < n && src.[!i] <> '\n' do
        let ch = src.[!i] in
        if ch = '"' then (incr i; fin := true)
        else if ch = '\\' then i := !i + 2
        else if ch = '{' then begin
          (* an interpolation: to its closing brace, past the literals inside it *)
          incr i;
          let depth = ref 0 in
          while !i < n && src.[!i] <> '\n' && not (src.[!i] = '}' && !depth = 0) do
            let ch = src.[!i] in
            if ch = '"' || ch = '\'' then (incr i; quoted ch)
            else begin
              if ch = '{' then incr depth;
              if ch = '}' then decr depth;
              incr i
            end
          done;
          if !i < n && src.[!i] = '}' then incr i
        end else incr i
      done;
      if !i > n then i := n;
      push Str st
    end
    else if is_alpha c then begin
      let st = !i in
      while !i < n && is_alnum src.[!i] do incr i done;
      push Word st
    end
    else if c = '"' then (let st = !i in incr i; quoted '"'; push Str st)
    else if c = '\'' then begin
      let st = !i in
      incr i;
      if peek 0 = '\\' then begin
        i := !i + 2;
        (* \u{...} *)
        if !i <= n && src.[!i - 1] = 'u' && peek 0 = '{' then (while !i < n && src.[!i] <> '}' && src.[!i] <> '\n' do incr i done; if !i < n && src.[!i] = '}' then incr i)
      end else if !i < n && src.[!i] <> '\n' then i := !i + snd (Lexer.utf8_decode src !i);
      if !i > n then i := n;
      if peek 0 = '\'' then incr i;
      push Str st
    end
    else begin
      let st = !i in
      if !i + 1 < n && two_chars.((Char.code c lsl 8) lor Char.code src.[!i + 1]) then i := !i + 2 else incr i;
      push Op st
    end
  done;
  if !started || !toks <> [] then end_line ();
  List.rev !lines

let is_op (t : tok) o = t.k = Op && t.text = o
let is_word (t : tok) w = t.k = Word && t.text = w
let opener (t : tok) = t.k = Op && (t.text = "(" || t.text = "[" || t.text = "{")
let closer (t : tok) = t.k = Op && (t.text = ")" || t.text = "]" || t.text = "}")
let is_upper s = s <> "" && s.[0] >= 'A' && s.[0] <= 'Z'
let keyword (t : tok) = t.k = Word && Lexer.is_kw t.text

let binary_op = function
  | "+" | "-" | "*" | "/" | "%" | "+%" | "-%" | "*%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&" | "|"
  | "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "->" -> true
  | _ -> false

(* the operators that make a line go on from the one before, as the lexer has them *)
let continuation_table : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 31 in
  List.iter (fun o -> Hashtbl.replace t o ()) Lexer.continuation_ops;
  t

(* Does a `->` stand outside brackets on this line? Then a `-` that starts it starts a match arm
   with a negative pattern, and the line continues nothing (Lexer.arm_follows). *)
let arm_follows (toks : tok array) =
  let depth = ref 0 and found = ref false in
  Array.iter (fun t ->
      if opener t then incr depth
      else if closer t then decr depth
      else if is_op t "->" && !depth = 0 then found := true) toks;
  !found

(* What each token of a line is, beyond its text: decided from the tokens before it. *)
type role = Plain | Unary | Export | Suffix (* the ? of a type *) | Elvis | Prefix_bang | Table_open | Table_close

(* The tokens of one line as text. [first] says that the line starts a statement; [tables] is the
   stack of open braces carried from the lines before, true for the table of an impl. *)
let render (toks : tok array) ~(first : bool) ~(depth : int) ~(after_operand : bool) ~(tables : bool list ref) : string =
  let n = Array.length toks in
  let roles = Array.make n Plain in
  let b = Buffer.create 80 in
  let fails_at = ref (-1) in
  (* a keyword of the language where it stands: after `.` or `fn` any word is a name (section 2.1) *)
  let kw j = keyword toks.(j) && not (j > 0 && (is_op toks.(j - 1) "." || is_word toks.(j - 1) "fn")) in
  let operand_end j =
    j >= 0 &&
    let t = toks.(j) in
    match t.k with
    | Word -> not (kw j) || t.text = "true" || t.text = "false"
    | Num | Str -> true
    | Op -> (closer t && j <> !fails_at) || roles.(j) = Suffix || roles.(j) = Export in
  (* the brackets open before each token, and whether the token stands in the result type of a
     function's head: after its `->`, before the `:` of its body *)
  let depths = Array.make (n + 1) depth in
  Array.iteri (fun j t -> depths.(j + 1) <- depths.(j) + (if opener t then 1 else if closer t then -1 else 0)) toks;
  (* the `fn` that starts the head of a function: the first word of a statement, after the words
     that may stand before it (inplace, noalloc and the rest) *)
  let head_fn =
    let rec go k = if k >= n then -1 else if is_word toks.(k) "fn" then k else if toks.(k).k = Word && not (keyword toks.(k)) then go (k + 1) else -1 in
    if first then go 0 else -1 in
  let in_result j =
    let head = ref false and arrow = ref false in
    for k = 0 to j - 1 do
      let t = toks.(k) in
      if depths.(k) = depth then begin
        if k = head_fn then head := true;
        if is_op t "->" && !head then arrow := true;
        if is_op t ":" && !arrow then (arrow := false; head := false)
      end
    done;
    !arrow in
  (* the type of an impl written `Type: Trait` (section 3.4): only the names of types so far *)
  let in_impl_type j =
    first && depth = 0 && n > 0 && ((toks.(0).k = Word && is_upper toks.(0).text) || is_op toks.(0) "[")
    && (let ok = ref true in
        for k = 0 to j - 1 do
          let t = toks.(k) in
          if not ((t.k = Word && (is_upper t.text || t.text = "any")) || (t.k = Op && List.mem t.text [ "["; "]"; ","; "."; "?"; ":"; "+"; "("; ")" ])) then ok := false
        done;
        !ok) in
  (* A word that is a keyword only where a statement starts, with a value after it: at the start
     of a line, or of a block written on the line of its `:` or `->`. *)
  let statement_word j =
    j >= 0 && j < n && toks.(j).k = Word
    && ((j = 0 && first) || (j > 0 && depths.(j) = depth && (is_op toks.(j - 1) ":" || is_op toks.(j - 1) "->")))
    && (match toks.(j).text with
        | "assert" | "assert_snapshot" -> not (j + 1 < n && (is_op toks.(j + 1) "=" || is_op toks.(j + 1) "."))
        | "assert_fails" -> j + 1 < n && is_op toks.(j + 1) "["
        (* `catch PATTERN:` after the block of a try; a call of a function named catch is no such line *)
        | "catch" -> j = 0 && is_op toks.(n - 1) ":"
        | _ -> false) in
  (* the bracket that closes the type of `assert_fails[T] e`: a value follows it *)
  let fails_close =
    let found = ref (-1) in
    for k = 0 to n - 2 do
      if !found < 0 && is_word toks.(k) "assert_fails" && statement_word k then begin
        let m = ref (k + 2) in
        while !m < n && depths.(!m + 1) > depths.(k + 1) do incr m done;
        if !m < n then found := !m
      end
    done;
    !found in
  fails_at := fails_close;
  for j = 0 to n - 1 do
    let t = toks.(j) in
    let p = if j > 0 then Some toks.(j - 1) else None in
    let pp = if j > 1 then Some toks.(j - 2) else None in
    let next = if j + 1 < n then Some toks.(j + 1) else None in
    (* its role *)
    (if t.k = Op then
       match t.text with
       | "-" ->
           let unary =
             match p with
             (* a statement starts with `-` only as a match arm; a line that continues one goes
                on from the last token of the line before *)
             | None -> first || not after_operand
             | Some _ -> not (operand_end (j - 1)) || statement_word (j - 1) in
           if unary then roles.(j) <- Unary
       | "*" ->
           (match p, pp with
            | Some p, Some pp when p.k = Word && pp.k = Word && List.mem pp.text [ "fn"; "type"; "trait"; "let" ]
                                   && not (j > 2 && is_op toks.(j - 3) ".") -> roles.(j) <- Export
            | _ -> ())
       | "?" ->
           (match next with
            | Some nx when is_op nx ":" ->
                (* `-> Int?:` ends the head of a function or of a test; `a ?: b` gives b where a holds nothing *)
                let suffix = (j + 2 = n && depths.(j) = 0) || in_result j || in_impl_type j in
                roles.(j) <- (if suffix then Suffix else Elvis)
            | _ -> roles.(j) <- Suffix)
       | "!" ->
           (match p with Some p when is_op p ":" || is_op p "," -> roles.(j) <- Prefix_bang | _ -> ())
       | "{" ->
           (* `Book: Priced { price = .cents }`: the table of an impl, after the name of its trait *)
           let table = match p with Some p -> (p.k = Word && not (kw (j - 1)) && not (statement_word (j - 1))) || is_op p "]" | None -> false in
           tables := table :: !tables;
           if table then roles.(j) <- Table_open
       | "}" ->
           (match !tables with
            | table :: rest -> tables := rest; if table then roles.(j) <- Table_close
            | [] -> ())
       | _ -> ());
    (* the space before it *)
    let space =
      match p with
      | None -> false
      | Some p ->
          let pr = roles.(j - 1) in
          let binary (x : tok) r = x.k = Op && r = Plain && binary_op x.text in
          if is_op p "(" || is_op p "[" then false
          else if is_op p "{" then pr = Table_open
          else if is_op t ")" || is_op t "]" then false
          else if is_op t "}" then roles.(j) = Table_close
          else if is_op t "," || is_op t ";" || is_op t ":" then false
          else if is_op p "," || is_op p ";" || is_op p ":" then true
          else if j - 1 = fails_close then true
          else if is_op p "." || is_op p ".." then false
          else if pr = Unary || pr = Prefix_bang then false
          else if is_op t "." then
            if operand_end (j - 1) then
              (* `Signed: Priced, Show via .book` *)
              (is_word p "via" && (match pp with Some pp -> (pp.k = Word && is_upper pp.text) || is_op pp "]" | None -> false))
              (* `t.0 .1`, a part of a part of a tuple: written together, 0.1 would be a number *)
              || (p.k = Num && (match next with Some nx -> nx.k = Num | None -> false))
            else true
          else if is_op t ".." then not (operand_end (j - 1))
          else if roles.(j) = Suffix then false
          else if roles.(j) = Elvis then true
          else if roles.(j) = Export then false
          else if pr = Export then not (is_op t "(" || is_op t "[")
          else if is_op t "(" then
            if p.k = Word then
              if statement_word (j - 1) then true
              else kw (j - 1) && not (List.mem p.text [ "fn"; "struct" ])
            else not (operand_end (j - 1))
          else if is_op t "[" then
            if p.k = Word then
              if statement_word (j - 1) then p.text <> "assert_fails"
              else kw (j - 1) && p.text <> "impl"
            else not (operand_end (j - 1))
          else if is_op t "{" then true
          else if is_op t "!" || is_op p "!" then true
          else if binary t roles.(j) || binary p pr then true
          else if pr = Elvis then false
          else if t.k = Op && roles.(j) = Unary then
            (* after an operand a `-` is never unary, so what stands before it is a word or an operator *)
            true
          else if t.k <> Op && (p.k <> Op || operand_end (j - 1)) then true
          else t.sp in
    if space then Buffer.add_char b ' ';
    Buffer.add_string b t.text
  done;
  Buffer.contents b

(* A comment as it is written back: a doc comment keeps its text, since the examples in it are
   read by their indentation (section 20.2); any other has one space after its '#'. *)
let comment_text (c : string) : string =
  let c =
    let k = ref (String.length c) in
    while !k > 0 && (c.[!k - 1] = ' ' || c.[!k - 1] = '\t' || c.[!k - 1] = '\r') do decr k done;
    String.sub c 0 !k in
  let n = String.length c in
  if n >= 2 && (c.[1] = '#' || c.[1] = '!' || c.[1] = ' ') then c
  else if n >= 2 then "# " ^ String.sub c 1 (n - 1)
  else c

exception Unstable of string

(* The number of characters a text takes on a line. *)
let width (s : string) : int =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) s;
  !n

(* The lines of a file in the one style. *)
let layout (lines : line array) ~(size : int) : string =
  let nl = Array.length lines in
  let code i = Array.length lines.(i).toks > 0 in
  (* which lines start a statement, as the lexer of pass 1 decides it: a line continues the one
     before it inside brackets, or when it starts with a binary operator *)
  let starts = Array.make nl false in
  let open_before = Array.make nl 0 in
  let depth = ref 0 in
  for i = 0 to nl - 1 do
    open_before.(i) <- !depth;
    if code i then begin
      let toks = lines.(i).toks in
      let t0 = toks.(0) in
      starts.(i) <- !depth = 0
                    && not ((t0.k = Op && Hashtbl.mem continuation_table t0.text && not (t0.text = "-" && arm_follows toks))
                            || is_word t0 "and" || is_word t0 "or");
      Array.iter (fun t -> if opener t then incr depth else if closer t && !depth > 0 then decr depth) toks
    end
  done;
  (* a statement that opens a block: its last line ends with `:` or `->`. The lines that continue
     it stand two levels in, so that they are not taken for the block. *)
  let opens_block = Array.make nl false in
  let last = ref (-1) in
  for i = nl - 1 downto 0 do
    if code i then begin
      if !last < 0 then last := i;
      if starts.(i) then begin
        let toks = lines.(!last).toks in
        let e = toks.(Array.length toks - 1) in
        opens_block.(i) <- !last > i && (is_op e ":" || is_op e "->");
        last := -1
      end
    end
  done;
  let out_indent = Array.make nl 0 in         (* the indentation each line is given *)
  let text = Array.make nl "" in
  (* the indentation of the blocks open at each line, innermost first, as it was written *)
  let stacks = Array.make nl [] in
  let stack = ref [ 0 ] in
  (* open brackets, innermost first: the indentation of what stands inside each on a line of its
     own, and of a line that starts by closing it *)
  let brackets = ref [] in
  let tables = ref [] in
  let stmt_indent = ref 0 and extra = ref 0 in
  let prev_code = ref (-1) and stmt_line = ref (-1) and before_stmt = ref (-1) in
  for i = 0 to nl - 1 do
    let l = lines.(i) in
    if code i then begin
      let t0 = l.toks.(0) in
      let ind =
        if starts.(i) then begin
          (* its level is its place in the blocks that are open *)
          let c = l.src_indent in
          if c > List.hd !stack then stack := c :: !stack
          else while c < List.hd !stack && List.length !stack > 1 do stack := List.tl !stack done;
          before_stmt := !prev_code;
          stmt_line := i;
          stmt_indent := 4 * (List.length !stack - 1);
          extra := if opens_block.(i) then 4 else 0;
          !stmt_indent
        end else
          match !brackets with
          | (inside, closing) :: _ -> if closer t0 then closing else inside
          | [] ->
              (* the variants of a data type, written under `type T =`, line up *)
              let variants =
                is_op t0 "|" && !stmt_line >= 0 && !before_stmt >= 0
                && (let s = lines.(!stmt_line).toks.(0) in s.k = Word && is_upper s.text)
                && (let b = lines.(!before_stmt).toks in is_op b.(Array.length b - 1) "=") in
              if variants then !stmt_indent else !stmt_indent + 4 + !extra in
      let after_operand =
        !prev_code >= 0 &&
        let p = lines.(!prev_code).toks in
        let k = Array.length p - 1 in
        let e = p.(k) in
        match e.k with
        | Word -> not (keyword e) || (k > 0 && is_op p.(k - 1) ".") || e.text = "true" || e.text = "false"
        | Num | Str -> true
        | Op -> closer e || e.text = "?" in
      stacks.(i) <- !stack;
      out_indent.(i) <- ind;
      text.(i) <- render l.toks ~first:starts.(i) ~depth:(List.length !brackets) ~after_operand ~tables;
      let inside = if starts.(i) then ind + 4 + !extra else ind + 4 in
      Array.iter (fun t ->
          if opener t then brackets := (inside, ind) :: !brackets
          else if closer t then (match !brackets with _ :: rest -> brackets := rest | [] -> ())) l.toks;
      prev_code := i
    end else if l.comment <> None then begin
      (* placed below, once the line of code after it is known *)
      stacks.(i) <- !stack;
      out_indent.(i) <- (match !brackets with (inside, _) :: _ -> inside | [] -> -1)
    end
  done;
  (* a comment on a line of its own stands with the code after it; but one written further in
     than that code, after the last line of a block, stays in the block it closes *)
  let next_code = ref (-1) in
  for i = nl - 1 downto 0 do
    let l = lines.(i) in
    if code i then next_code := i
    else if l.comment <> None && out_indent.(i) < 0 then begin
      let after = if !next_code >= 0 then out_indent.(!next_code) else 0 in
      let after_src = if !next_code >= 0 && starts.(!next_code) then lines.(!next_code).src_indent else if !next_code >= 0 then max_int else 0 in
      out_indent.(i) <-
        if l.src_indent > after_src then begin
          let level = List.length (List.filter (fun w -> w > 0 && w <= l.src_indent) stacks.(i)) in
          max after (4 * level)
        end else after
    end
  done;
  (* comments at the ends of lines that follow one another start in one column *)
  let column = Array.make nl 0 in
  let i = ref 0 in
  while !i < nl do
    let trailing k = k < nl && code k && lines.(k).comment <> None in
    if trailing !i then begin
      let j = ref !i and w = ref 0 in
      while trailing !j do w := max !w (out_indent.(!j) + width text.(!j)); incr j done;
      for k = !i to !j - 1 do column.(k) <- !w + 2 done;
      i := !j
    end else incr i
  done;
  let b = Buffer.create (size + 64) in
  let blank = ref false and any = ref false in
  for i = 0 to nl - 1 do
    let l = lines.(i) in
    if (not (code i)) && l.comment = None then blank := true
    else begin
      if !blank && !any then Buffer.add_char b '\n';
      blank := false; any := true;
      for _ = 1 to out_indent.(i) do Buffer.add_char b ' ' done;
      Buffer.add_string b text.(i);
      (match l.comment with
       | Some c ->
           if code i then for _ = out_indent.(i) + width text.(i) to column.(i) - 1 do Buffer.add_char b ' ' done;
           Buffer.add_string b (comment_text c)
       | None -> ());
      Buffer.add_char b '\n'
    end
  done;
  Buffer.contents b

(* The tokens pass 1 reads in a text, with their positions left out, as one short value: two
   texts have the same one when they are the same tokens in the same blocks. The tokens
   themselves are let go, since a large file has many. *)
let token_digest file (src : string) : Digest.t =
  let b = Buffer.create (String.length src) in
  let str s = Buffer.add_string b (string_of_int (String.length s)); Buffer.add_char b ':'; Buffer.add_string b s in
  let tag c s = Buffer.add_char b c; str s in
  Array.iter (fun (t : Lexer.token) ->
      match t.t with
      | Lexer.IDENT s -> tag 'i' s
      | Lexer.KW s -> tag 'k' s
      | Lexer.INT s -> tag 'n' s
      (* by its bits, so that no two different numbers pass for one *)
      | Lexer.FLOAT f -> tag 'f' (Int64.to_string (Int64.bits_of_float f))
      | Lexer.STR s -> tag 's' s
      | Lexer.FSTR parts ->
          Buffer.add_char b 'F';
          List.iter (function Lexer.RLit s -> tag 'l' s | Lexer.RExpr (s, _) -> tag 'e' s) parts;
          Buffer.add_char b ';'
      | Lexer.CHAR c -> tag 'c' (string_of_int c)
      | Lexer.DUR (n, u) -> tag 'd' (Int64.to_string n); str u
      | Lexer.OP s -> tag 'o' s
      | Lexer.NEWLINE -> Buffer.add_char b 'N'
      | Lexer.INDENT -> Buffer.add_char b '>'
      | Lexer.DEDENT -> Buffer.add_char b '<'
      | Lexer.EOF -> Buffer.add_char b 'E') (Lexer.tokenize file src);
  Digest.string (Buffer.contents b)

let layout_text (src : string) : string = layout (Array.of_list (scan src)) ~size:(String.length src)

let comments_of (lines : line list) : string list = List.filter_map (fun l -> Option.map comment_text l.comment) lines

(* [format file src] is the text of [src] in the one style. Raises Syntax.Error when the file does
   not lex, and Unstable when the result would not read as the same program: a fault of the
   formatter, which then changes nothing. *)
let format (file : string) (src : string) : string =
  let lines = scan src in
  let out = layout (Array.of_list lines) ~size:(String.length src) in
  (* a file that is in the style already is the commonest case, and needs no more than this *)
  if out = src then src
  else begin
    let comments = comments_of lines in
    let before = token_digest file src in
    let after = try token_digest file out with Syntax.Error (_, l, m) -> raise (Unstable (Printf.sprintf "the result does not read: %s at line %d" m l.line)) in
    if before <> after then raise (Unstable "the result has other tokens");
    if comments <> comments_of (scan out) then raise (Unstable "the result has other comments");
    out
  end

(* ---------- the command ---------- *)

let read_file f = In_channel.with_open_bin f In_channel.input_all

(* Every .stn file under a directory, in the order of their names; hidden directories and the
   build directory are left out. *)
let rec files_under (path : string) : string list =
  if Sys.is_directory path then
    Sys.readdir path |> Array.to_list |> List.sort compare
    |> List.concat_map (fun name ->
           let p = Filename.concat path name in
           if name = "" || name.[0] = '.' || name = "_build" then []
           (* a link to a directory is not followed: it may lead back to where the walk started *)
           else if (try (Unix.lstat p).Unix.st_kind = Unix.S_LNK && Sys.is_directory p with Unix.Unix_error _ -> true) then []
           else if Sys.is_directory p then files_under p
           else if Filename.check_suffix name ".stn" then [ p ]
           else [])
  else [ path ]

(* The new text takes the place of the old in one step, so that a file is never left half written.
   It is written beside the file it replaces, to a name that must not exist yet, so that nothing
   else is ever written over; a link to a file stays a link, and the file it names is replaced. *)
let write_file (file : string) (text : string) =
  let target = try Unix.realpath file with Unix.Unix_error _ -> file in
  let tmp = Printf.sprintf "%s.%d.fmt.tmp" target (Unix.getpid ()) in
  let perm = try (Unix.stat target).Unix.st_perm with Unix.Unix_error _ -> 0o644 in
  (try
     Out_channel.with_open_gen [ Open_wronly; Open_creat; Open_excl; Open_binary ] 0o600 tmp (fun oc -> output_string oc text);
     (* the permissions the file had, whatever the mask of the process *)
     Unix.chmod tmp perm;
     Unix.rename tmp target
   with e -> (try Sys.remove tmp with Sys_error _ -> ()); raise e)

let usage = {|usage: starnite fmt [--check] <file.stn or directory>...
       starnite fmt [--check] -          format standard input to standard output

  --check   change nothing; list the files that are not formatted and exit with 1 if there are any
|}

(* [parse file src] raises Syntax.Error on a file that is not a program. Returns the exit status. *)
let main ~(parse : string -> string -> unit) ~(report : string -> Syntax.loc -> string -> unit) (args : string list) : int =
  let check = List.mem "--check" args in
  let paths = List.filter (fun a -> a <> "--check") args in
  if paths = [] || List.exists (fun a -> a = "--help" || a = "-h") paths then (print_string usage; if paths = [] then 2 else 0)
  else begin
    let status = ref 0 in
    let one file src ~(emit : string -> unit) =
      match (parse file src; format file src) with
      | out -> emit out
      | exception Syntax.Error (code, l, m) -> report code l m; status := max !status 1
      | exception Unstable why ->
          Printf.eprintf "error: %s: the formatter would change this file's meaning (%s); it is left as it is. This is a fault of starnite fmt.\n" file why;
          status := 3 in
    List.iter (fun path ->
        if path = "-" then begin
          let src = In_channel.input_all stdin in
          one "<stdin>" src ~emit:(fun out ->
              if check then (if out <> src then (print_endline "<stdin>"; status := max !status 1))
              else print_string out)
        end else
          match files_under path with
          | files ->
              List.iter (fun file ->
                  match read_file file with
                  | src ->
                      one file src ~emit:(fun out ->
                          if out <> src then
                            if check then (print_endline file; status := max !status 1)
                            else
                              try write_file file out with
                              | Sys_error m -> Printf.eprintf "error: %s\n" m; status := max !status 1
                              | Unix.Unix_error (e, _, _) -> Printf.eprintf "error: %s: %s\n" file (Unix.error_message e); status := max !status 1)
                  | exception Sys_error m -> Printf.eprintf "error: %s\n" m; status := max !status 1) files
          | exception Sys_error m -> Printf.eprintf "error: %s\n" m; status := max !status 1) paths;
    !status
  end
