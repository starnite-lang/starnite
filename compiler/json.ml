(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* JSON, as much of it as the language server speaks (section 19.5). *)

type t =
  | Null
  | Bool of bool
  | Int of int
  | Float of float
  | Str of string
  | List of t list
  | Obj of (string * t) list

exception Bad of string

let utf8_encode (b : Buffer.t) (c : int) =
  if c < 0x80 then Buffer.add_char b (Char.chr c)
  else if c < 0x800 then (Buffer.add_char b (Char.chr (0xC0 lor (c lsr 6))); Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F))))
  else if c < 0x10000 then begin
    Buffer.add_char b (Char.chr (0xE0 lor (c lsr 12)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F)))
  end else begin
    Buffer.add_char b (Char.chr (0xF0 lor (c lsr 18)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 12) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F)))
  end

let escape_to (b : Buffer.t) (s : string) =
  String.iter (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 0x20 -> Printf.bprintf b "\\u%04x" (Char.code c)
      | c -> Buffer.add_char b c) s

let rec write (b : Buffer.t) (v : t) =
  match v with
  | Null -> Buffer.add_string b "null"
  | Bool x -> Buffer.add_string b (if x then "true" else "false")
  | Int n -> Buffer.add_string b (string_of_int n)
  | Float f -> Buffer.add_string b (if Float.is_integer f && Float.abs f < 1e15 then Printf.sprintf "%.0f" f else Printf.sprintf "%.17g" f)
  | Str s -> Buffer.add_char b '"'; escape_to b s; Buffer.add_char b '"'
  | List xs ->
      Buffer.add_char b '[';
      List.iteri (fun i x -> if i > 0 then Buffer.add_char b ','; write b x) xs;
      Buffer.add_char b ']'
  | Obj kvs ->
      Buffer.add_char b '{';
      List.iteri (fun i (k, x) ->
          if i > 0 then Buffer.add_char b ',';
          Buffer.add_char b '"'; escape_to b k; Buffer.add_string b "\":";
          write b x) kvs;
      Buffer.add_char b '}'

let to_string (v : t) : string =
  let b = Buffer.create 256 in
  write b v;
  Buffer.contents b

(* How deeply a value may nest: a message is read by recursion, and one made to exhaust the stack
   is refused instead. *)
let max_depth = 512

let parse (s : string) : t =
  let n = String.length s in
  let i = ref 0 in
  let bad what = raise (Bad (Printf.sprintf "%s at byte %d" what !i)) in
  let rec ws () = if !i < n && (s.[!i] = ' ' || s.[!i] = '\n' || s.[!i] = '\r' || s.[!i] = '\t') then (incr i; ws ()) in
  let expect c = if !i < n && s.[!i] = c then incr i else bad (Printf.sprintf "expected '%c'" c) in
  let hex4 () =
    if !i + 4 > n then bad "a \\u escape cut short";
    let v = match int_of_string_opt ("0x" ^ String.sub s !i 4) with Some v -> v | None -> bad "a malformed \\u escape" in
    i := !i + 4; v in
  let string () =
    expect '"';
    let b = Buffer.create 32 in
    let fin = ref false in
    while not !fin do
      if !i >= n then bad "a string that does not end";
      let c = s.[!i] in
      incr i;
      if c = '"' then fin := true
      else if c = '\\' then begin
        if !i >= n then bad "a string that does not end";
        let e = s.[!i] in
        incr i;
        match e with
        | '"' -> Buffer.add_char b '"' | '\\' -> Buffer.add_char b '\\' | '/' -> Buffer.add_char b '/'
        | 'n' -> Buffer.add_char b '\n' | 't' -> Buffer.add_char b '\t' | 'r' -> Buffer.add_char b '\r'
        | 'b' -> Buffer.add_char b '\b' | 'f' -> Buffer.add_char b '\012'
        | 'u' ->
            let hi = hex4 () in
            let cp =
              if hi >= 0xD800 && hi <= 0xDBFF && !i + 1 < n && s.[!i] = '\\' && s.[!i + 1] = 'u' then begin
                i := !i + 2;
                let lo = hex4 () in
                if lo >= 0xDC00 && lo <= 0xDFFF then 0x10000 + ((hi - 0xD800) lsl 10) + (lo - 0xDC00)
                else begin
                  (* half a pair, then a character of its own, which is kept *)
                  utf8_encode b 0xFFFD;
                  if lo >= 0xD800 && lo <= 0xDFFF then 0xFFFD else lo
                end
              end else if hi >= 0xD800 && hi <= 0xDFFF then 0xFFFD
              else hi in
            utf8_encode b cp
        | _ -> bad "an unknown escape"
      end else Buffer.add_char b c
    done;
    Buffer.contents b in
  let rec value depth =
    if depth > max_depth then bad "a value nested too deeply";
    ws ();
    if !i >= n then bad "the end of the text";
    match s.[!i] with
    | '{' ->
        incr i; ws ();
        if !i < n && s.[!i] = '}' then (incr i; Obj [])
        else begin
          let rec members acc =
            ws ();
            let k = string () in
            ws (); expect ':';
            let v = value (depth + 1) in
            ws ();
            if !i < n && s.[!i] = ',' then (incr i; members ((k, v) :: acc))
            else (expect '}'; List.rev ((k, v) :: acc)) in
          Obj (members [])
        end
    | '[' ->
        incr i; ws ();
        if !i < n && s.[!i] = ']' then (incr i; List [])
        else begin
          let rec items acc =
            let v = value (depth + 1) in
            ws ();
            if !i < n && s.[!i] = ',' then (incr i; items (v :: acc))
            else (expect ']'; List.rev (v :: acc)) in
          List (items [])
        end
    | '"' -> Str (string ())
    | 't' when !i + 4 <= n && String.sub s !i 4 = "true" -> i := !i + 4; Bool true
    | 'f' when !i + 5 <= n && String.sub s !i 5 = "false" -> i := !i + 5; Bool false
    | 'n' when !i + 4 <= n && String.sub s !i 4 = "null" -> i := !i + 4; Null
    | '-' | '0' .. '9' ->
        let st = !i in
        while !i < n && (match s.[!i] with '-' | '+' | '.' | 'e' | 'E' | '0' .. '9' -> true | _ -> false) do incr i done;
        let text = String.sub s st (!i - st) in
        (match int_of_string_opt text with
         | Some v -> Int v
         | None -> (match float_of_string_opt text with Some f -> Float f | None -> bad "a malformed number"))
    | _ -> bad "an unexpected character" in
  let v = value 0 in
  ws ();
  if !i < n then bad "text after the value";
  v

let member (k : string) (v : t) : t = match v with Obj kvs -> (try List.assoc k kvs with Not_found -> Null) | _ -> Null
let str (v : t) : string option = match v with Str s -> Some s | _ -> None
let int (v : t) : int option = match v with Int n -> Some n | Float f when Float.is_integer f -> Some (int_of_float f) | _ -> None
let list (v : t) : t list = match v with List xs -> xs | _ -> []
