(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* starnite lsp (section 19.5): the language server.

   It speaks the Language Server Protocol over its standard input and output. What it says of a
   program is what the compiler says: every answer comes from the passes that `starnite check`
   runs, on the text the editor holds.

   - Errors as you type. A document is checked when the editor has been quiet for a moment, not at
     every key: the changes that arrive together are taken together.
   - Hover: the type of a name or of a call, a function's head with what it can fail with, and its
     doc comment.
   - Go to definition, for variables, functions, types, variants and the items of a module.
   - Inlay hints: `!` after a call that can fail (section 5.4), the effects the compiler worked
     out for a function that lists none (section 7.2), and `copy` where a write may copy a shared
     value (section 4.5).
   - Rename, for a variable, a parameter, or a function written at the top of a file (in every
     file of the program). The edit is given only when the program checks before it and after
     it, when every place the name is written is accounted for, and when the new name is not
     already in use.
   - Formatting (starnite fmt) and the outline of a document.

   The compiler stops at the first error of a program, so one error is shown at a time; and
   nothing here is kept between two checks but the text of the open documents, until the
   compiler is organised as queries (section 8.3). *)

open Syntax

type analysis = { user : Syntax.file; imported : (string * Syntax.file) list; prog : Types.tprog }

(* What the command gives the server: pass 1 on a file, the whole check, and the list of
   --explain-copies. Each reads a file through Loader.read_file, and so sees the open documents. *)
type compiler = {
  parse : string -> Syntax.file;
  check : ?root:string -> string -> analysis;   (* passes 1 to 6: names, types, effects, moves *)
  check_examples : ?root:string -> string -> unit;  (* the same, with the examples of the file's doc comments *)
  verify : Types.tprog -> unit;                 (* the checks made while code is generated: inplace, noalloc, unique *)
  copies : Types.tprog -> (loc * string) list;
  prelude : unit -> Syntax.file * string;       (* the prelude as pass 1 reads it, and its text *)
}

let log fmt = Printf.ksprintf (fun m -> prerr_endline ("starnite lsp: " ^ m)) fmt

(* ---------- text and positions ---------- *)

(* The compiler counts a column in bytes from 1; the protocol counts UTF-16 code units from 0. *)
let utf16_of_bytes (line : string) (bytes : int) : int =
  let n = min bytes (String.length line) in
  let i = ref 0 and units = ref 0 in
  while !i < n do
    let cp, len = Lexer.utf8_decode line !i in
    units := !units + (if cp >= 0x10000 then 2 else 1);
    i := !i + max 1 len
  done;
  !units

let bytes_of_utf16 (line : string) (units : int) : int =
  let n = String.length line in
  let i = ref 0 and u = ref 0 in
  while !i < n && !u < units do
    let cp, len = Lexer.utf8_decode line !i in
    u := !u + (if cp >= 0x10000 then 2 else 1);
    i := !i + max 1 len
  done;
  min !i n

(* The byte of [text] that the position (line, character) names. *)
let offset_of (text : string) (line : int) (character : int) : int =
  let n = String.length text in
  let i = ref 0 and l = ref 0 in
  while !l < line && !i < n do
    (match String.index_from_opt text !i '\n' with Some j -> i := j + 1 | None -> i := n);
    incr l
  done;
  let stop = match String.index_from_opt text !i '\n' with Some j -> j | None -> n in
  !i + bytes_of_utf16 (String.sub text !i (stop - !i)) character

let percent_decode (s : string) : string =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let i = ref 0 in
  while !i < n do
    (if s.[!i] = '%' && !i + 2 < n then
       match int_of_string_opt ("0x" ^ String.sub s (!i + 1) 2) with
       | Some c -> Buffer.add_char b (Char.chr c); i := !i + 2
       | None -> Buffer.add_char b '%'
     else Buffer.add_char b s.[!i]);
    incr i
  done;
  Buffer.contents b

let path_of_uri (uri : string) : string option =
  if String.length uri > 7 && String.sub uri 0 7 = "file://" then
    let rest = String.sub uri 7 (String.length uri - 7) in
    (* file:///path, or file://host/path *)
    let rest = match String.index_opt rest '/' with Some 0 -> rest | Some i -> String.sub rest i (String.length rest - i) | None -> rest in
    Some (percent_decode rest)
  else None

let uri_of_path (path : string) : string =
  let path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let b = Buffer.create (String.length path + 8) in
  Buffer.add_string b "file://";
  String.iter (fun c ->
      match c with
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '/' | '-' | '_' | '.' | '~' -> Buffer.add_char b c
      | c -> Printf.bprintf b "%%%02X" (Char.code c)) path;
  Buffer.contents b

(* ---------- documents ---------- *)

type doc = {
  uri : string;
  path : string;
  mutable text : string;
  mutable version : int option;                 (* the number the editor gave this text *)
  mutable outline : Syntax.file option;         (* the last text that parsed, for the outline while this one does not *)
  mutable dirty : bool;                         (* changed since it was last checked *)
  mutable unverified : bool;                    (* checked, with the checks of code generation still to make *)
  mutable lines : string array option;
  mutable scanned : Fmt.line array option;
  mutable syntax : Syntax.file option;          (* of the text as it is, when it parses *)
  mutable analysis : analysis option;           (* of the text as it is, when it checks *)
  mutable root : string option;                 (* where its imports were found *)
  mutable published : string list;              (* the files its last check had something to say of *)
  mutable resolved : (((int * int), (int * int)) Hashtbl.t * ((int * int), string) Hashtbl.t) option;
  mutable typed : ((int * int), Types.texpr) Hashtbl.t option;
  mutable copies : (loc * string) list option;
}

let docs : (string, doc) Hashtbl.t = Hashtbl.create 8
let workspace : string option ref = ref None

let lines_of (d : doc) : string array =
  match d.lines with
  | Some l -> l
  | None -> let l = Array.of_list (String.split_on_char '\n' d.text) in d.lines <- Some l; l

let scanned_of (d : doc) : Fmt.line array =
  match d.scanned with
  | Some s -> s
  | None ->
      let s = Array.of_list (Fmt.scan d.text) in
      (* Fmt.scan gives no line for an empty last one *)
      let n = Array.length (lines_of d) in
      let s = if Array.length s < n then Array.append s (Array.make (n - Array.length s) { Fmt.src_indent = 0; toks = [||]; comment = None; comment_col = 0 }) else s in
      d.scanned <- Some s; s

let line_text (d : doc) (line0 : int) : string =
  let l = lines_of d in
  if line0 >= 0 && line0 < Array.length l then l.(line0) else ""

let set_text (d : doc) (text : string) =
  d.text <- text; d.dirty <- true; d.unverified <- false; d.lines <- None; d.scanned <- None; d.syntax <- None; d.analysis <- None;
  d.resolved <- None; d.typed <- None; d.copies <- None;
  Hashtbl.replace Loader.overlay (Loader.canonical d.path) text

(* A position of the protocol, from a place of the compiler: a line from 1 and a byte from 1. *)
let position (d : doc) (line : int) (col : int) : Json.t =
  let n = Array.length (lines_of d) in
  let line0 = max 0 (min (line - 1) (n - 1)) in
  let ch = if line - 1 > line0 then String.length (line_text d line0) else max 0 (col - 1) in
  Json.Obj [ ("line", Json.Int line0); ("character", Json.Int (utf16_of_bytes (line_text d line0) ch)) ]

let range (d : doc) (line : int) (col : int) (len : int) : Json.t =
  Json.Obj [ ("start", position d line col); ("end", position d line (col + len)) ]

let is_word_char c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_'

(* The name the byte [col] (from 0) of a line stands in or just after: where it starts, and its
   text. A name in a comment or in the text of a string is none; one in the braces of an f-string is. *)
let word_at (d : doc) (line0 : int) (col : int) : (int * string) option =
  let s = scanned_of d in
  if line0 < 0 || line0 >= Array.length s then None
  else begin
    let l = s.(line0) in
    let text = line_text d line0 in
    let by_chars () =
      let n = String.length text in
      let st = ref (min col n) in
      while !st > 0 && is_word_char text.[!st - 1] do decr st done;
      let en = ref !st in
      while !en < n && is_word_char text.[!en] do incr en done;
      if !en > !st && not (text.[!st] >= '0' && text.[!st] <= '9') then Some (!st, String.sub text !st (!en - !st)) else None in
    if l.Fmt.comment <> None && col >= l.Fmt.comment_col then None
    else
      let hit = ref None in
      Array.iter (fun (t : Fmt.tok) -> if t.col <= col && col <= t.col + String.length t.text then (if !hit = None || t.k = Fmt.Word then hit := Some t)) l.Fmt.toks;
      match !hit with
      (* a keyword is no name, but after a `.` any word is one (section 2.1) *)
      | Some t when t.k = Fmt.Word && Lexer.is_kw t.text && not (t.col > 0 && text.[t.col - 1] = '.') -> None
      | Some t when t.k = Fmt.Word -> Some (t.col, t.text)
      | Some t when t.k = Fmt.Str && String.length t.text > 1 && t.text.[0] = 'f' ->
          (* in the braces of an f-string, not in its text *)
          let depth = ref 0 and k = ref 2 in
          while !k < String.length t.text && t.col + !k < col do
            (match t.text.[!k] with
             | '\\' -> incr k
             | '{' -> incr depth
             | '}' -> if !depth > 0 then decr depth
             | _ -> ());
            incr k
          done;
          if !depth > 0 then by_chars () else None
      | _ -> None
  end

(* The first place at or after (line, col), both from 1, where [name] stands as a whole word,
   looking a few lines on: the name of an item is written after the word that starts it. *)
let find_word (lines : string array) (line : int) (col : int) (name : string) : (int * int) option =
  let k = String.length name in
  let found = ref None in
  let l = ref (line - 1) in
  while !found = None && !l >= 0 && !l < Array.length lines && !l < line + 7 do
    let text = lines.(!l) in
    let n = String.length text in
    let i = ref (if !l = line - 1 then max 0 (col - 1) else 0) in
    while !found = None && !i + k <= n do
      if String.sub text !i k = name && (!i = 0 || not (is_word_char text.[!i - 1])) && (!i + k = n || not (is_word_char text.[!i + k]))
      then found := Some (!l + 1, !i + 1)
      else incr i
    done;
    incr l
  done;
  !found

(* ---------- names of a function: which variable each one is ---------- *)

(* For every use of a local name in a file, the place of the name that binds it: a parameter, a
   let or a var, the pattern of a match arm, a loop or a comprehension, a local function. Scopes are
   those of the language: a name is in scope from its statement to the end of its block. *)
let resolve_file (lines : string array) (f : Syntax.file) =
  let uses : ((int * int), (int * int)) Hashtbl.t = Hashtbl.create 256 in
  let binders : ((int * int), string) Hashtbl.t = Hashtbl.create 64 in
  let here (l : loc) = l.file = f.path in
  let bind name (l : loc) sc =
    (* the names the parser makes up start with two underscores *)
    if (String.length name >= 2 && String.sub name 0 2 = "__") || name = "_" || not (here l) then sc
    else
      match find_word lines l.line l.col name with
      | Some at -> Hashtbl.replace binders at name; (name, at) :: sc
      | None -> sc in
  let rec pat sc (p : pattern) =
    match p.p with
    | PVar x -> bind x p.ploc_ sc
    | PCtor (_, Some ps) | PTuple ps | PArray (ps, _) -> List.fold_left pat sc ps
    | _ -> sc in
  let rec expr sc (e : expr) =
    match e.d with
    | Name x -> (match List.assoc_opt x sc with Some b when here e.loc -> Hashtbl.replace uses (e.loc.line, e.loc.col) b | _ -> ())
    | Lit _ -> ()
    | FStr parts -> List.iter (function FExpr e -> expr sc e | FLit _ -> ()) parts
    | Field (a, _) | Unop (_, a) -> expr sc a
    | Call (fn, args) -> expr sc fn; List.iter (fun (a : arg) -> expr sc a.aexpr) args
    | Bracket (a, bs) -> expr sc a; List.iter (function BExpr e -> expr sc e | BType _ -> ()) bs
    | Tuple es | ArrayLit es | BraceLit es -> List.iter (expr sc) es
    | ArrayRepeat (a, b) | Binop (_, a, b) | Range (a, b) | Elvis (a, b) -> expr sc a; expr sc b
    | MapLit kvs -> List.iter (fun (k, v) -> expr sc k; expr sc v) kvs
    | Comp (body, cs) | SetComp (body, cs) -> expr (comps sc cs) body
    | MapComp (k, v, cs) -> let sc = comps sc cs in expr sc k; expr sc v
    | IfE (a, b, c) -> expr sc a; expr sc b; expr sc c
    | Lambda (ps, body) ->
        let sc = params sc ps in
        (match body with LExpr e -> expr sc e | LAssign (a, _, b) -> expr sc a; expr sc b)
    | BlockE b -> block sc b
  and comps sc = function
    | [] -> sc
    | c :: rest ->
        expr sc c.citer;
        let sc = pat sc c.cpat in
        Option.iter (expr sc) c.cif;
        comps sc rest
  and params sc (ps : param list) =
    List.iter (fun (p : param) -> Option.iter (expr sc) p.pdefault) ps;
    List.fold_left (fun sc (p : param) -> bind p.pname p.ploc sc) sc ps
  and block sc (b : block) = ignore (List.fold_left stmt sc b)
  and stmt sc (s : stmt) =
    match s.s with
    | Let (p, _, e) -> expr sc e; pat sc p
    | Var (_, name, _, e) -> expr sc e; bind name s.sloc sc
    | Assign (a, _, b) -> expr sc a; expr sc b; sc
    | Return (Some e) | Resume (Some e) | Check e | Lend (_, e) | Yield e | Assert e | AssertFails (_, e) | AssertSnapshot e | Expr e -> expr sc e; sc
    | Return None | Resume None | Break | Continue -> sc
    | If (branches, els) -> List.iter (fun (c, b) -> expr sc c; block sc b) branches; Option.iter (block sc) els; sc
    | Match (e, arms) ->
        expr sc e;
        List.iter (fun (a : arm) -> let sc = pat sc a.apat in Option.iter (expr sc) a.aguard; block sc a.abody) arms;
        sc
    | For (_, p, _, it, body) -> expr sc it; block (pat sc p) body; sc
    | While (c, b) -> expr sc c; block sc b; sc
    | LocalFn fd -> let sc = bind fd.fname fd.floc sc in fn sc fd; sc
  and fn sc (fd : fn_def) =
    let sc = params sc fd.fparams in
    Option.iter (expr sc) fd.fwhere;
    Option.iter (expr sc) fd.fensures;
    Option.iter (block sc) fd.fbody in
  List.iter (function
      | IFn fd -> fn [] fd
      | ITrait t -> List.iter (fn []) t.trmethods
      | IImpl i -> List.iter (fn []) i.imethods
      | IConst (_, _, _, e, _) -> expr [] e
      | ITest t -> let sc = params [] t.tsparams in Option.iter (expr sc) t.tswhere; block sc t.tsbody
      | IType _ | IImport _ -> ()) f.items;
  (uses, binders)

let resolve (d : doc) (f : Syntax.file) = resolve_file (lines_of d) f

let resolved_of (d : doc) =
  match d.resolved, d.syntax with
  | Some r, _ -> Some r
  | None, Some f -> let r = (try resolve d f with Stack_overflow -> (Hashtbl.create 1, Hashtbl.create 1)) in d.resolved <- Some r; Some r
  | None, None -> None

(* The typed expressions of a document by where they start. *)
let typed_of (d : doc) : ((int * int), Types.texpr) Hashtbl.t option =
  match d.typed, d.analysis with
  | Some t, _ -> Some t
  | None, None -> None
  | None, Some a ->
      let t = Hashtbl.create 1024 in
      let visit (body : Types.texpr) =
        Cgen.walk_texpr (fun (x : Types.texpr) -> if x.l.file = d.path then Hashtbl.add t (x.l.line, x.l.col) x) (fun _ -> ()) body in
      (* in the order of the program, so that what Hashtbl.find_all gives is the same every run *)
      List.iter (fun name ->
          match Hashtbl.find_opt a.prog.Types.fns name with
          | Some (fn : Types.tfn) when fn.fsig.sloc.file = d.path -> visit fn.fbody
          | _ -> ()) a.prog.Types.fn_order;
      List.iter (fun (_, body, (l : loc), _, _) -> if l.file = d.path then visit body) a.prog.Types.tests;
      d.typed <- Some t;
      Some t

(* ---------- checking ---------- *)

let send (v : Json.t) =
  let body = Json.to_string v in
  Printf.printf "Content-Length: %d\r\n\r\n%s" (String.length body) body;
  flush stdout

let notify (meth : string) (params : Json.t) =
  send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("method", Json.Str meth); ("params", params) ])

(* The directories to look for a document's imports from: its own, then each one above it as far
   as the folder the editor has open. A module opened on its own imports from where its program is. *)
let roots (d : doc) : string list =
  let own = Filename.dirname d.path in
  let rec up dir acc k =
    let parent = Filename.dirname dir in
    if k = 0 || parent = dir || (match !workspace with Some w -> dir = w | None -> false) then List.rev acc
    else up parent (parent :: acc) (k - 1) in
  own :: up own [] 8

(* What is shown for each file: the diagnostics of every open document whose check had something
   to say of it. A module is checked on its own and as part of each open program that imports it,
   so what one check no longer says another may still say. *)
let reported : (string, (string * Json.t list) list) Hashtbl.t = Hashtbl.create 8

let report_for ?(closing = false) (owner : doc) (now : (string * Json.t list) list) =
  let touched = List.sort_uniq compare (owner.published @ List.map fst now) in
  List.iter (fun uri ->
      let others = List.filter (fun (o, _) -> o <> owner.uri) (try Hashtbl.find reported uri with Not_found -> []) in
      let all = match List.assoc_opt uri now with Some ds -> (owner.uri, ds) :: others | None -> others in
      if all = [] then Hashtbl.remove reported uri else Hashtbl.replace reported uri all;
      (* each one once, in a fixed order *)
      let seen = Hashtbl.create 8 in
      let merged = List.concat_map snd (List.sort compare all) |> List.filter (fun x -> let k = Json.to_string x in if Hashtbl.mem seen k then false else (Hashtbl.replace seen k (); true)) in
      (* said with the number of the text it is of, when the file is open *)
      let version = match Hashtbl.find_opt docs uri with Some { version = Some v; _ } -> [ ("version", Json.Int v) ] | _ -> [] in
      (* a document that is being closed leaves what the others said of its files to their next
         check, which its closing asks for *)
      if not (closing && others <> []) then
        notify "textDocument/publishDiagnostics" (Json.Obj ([ ("uri", Json.Str uri) ] @ version @ [ ("diagnostics", Json.List merged) ]))) touched;
  owner.published <- List.map fst now

let missing_module (code, _, msg) = code = "E0101" && String.length msg > 14 && String.sub msg 0 14 = "unknown module"

(* A document is checked in two steps. The first is the passes that find most errors, and what
   it finds is shown at once. The second is the checks that are made while code is generated,
   which take about three times as long: it runs when the editor is still quiet after the first,
   and a document that is clean is said to be only after it. *)
let rec check_doc (c : compiler) (d : doc) =
  d.dirty <- false;
  d.unverified <- false;
  (* what was known of the text is known no more: a module it imports may be what changed *)
  d.syntax <- None; d.analysis <- None; d.resolved <- None; d.typed <- None; d.copies <- None;
  (* the text that was checked last is let go before the new one is read: the two would otherwise
     be held together until the collector came to the old one *)
  if Gc.((quick_stat ()).heap_words) > 4 * 1024 * 1024 then Gc.full_major ();
  let found = examine c d (fun () ->
      (* the root that worked last time, or the first from which every import is found *)
      let candidates = match d.root with Some r -> r :: List.filter (fun x -> x <> r) (roots d) | None -> roots d in
      let rec attempt first = function
        | [] -> (match first with Some e -> raise e | None -> ())
        | root :: rest ->
            (match c.check ~root d.path with
             | a -> d.analysis <- Some a; d.syntax <- Some a.user; d.root <- Some root
             | exception (Error (code, l, msg) as e) when missing_module (code, l, msg) ->
                 attempt (if first = None then Some e else first) rest) in
      attempt None candidates) in
  (* a text that does not check may still parse: the outline and the names of a function need no more *)
  if d.syntax = None && not (List.exists (fun (_, code, _, _) -> code = "E0100" || code = "E0106") found) then
    (try d.syntax <- Some (c.parse d.path) with _ -> ());
  if d.syntax <> None then d.outline <- d.syntax;
  if found = [] && d.analysis <> None then d.unverified <- true else publish d found

and verify_doc (c : compiler) (d : doc) =
  d.unverified <- false;
  publish d (examine c d (fun () -> match d.analysis with Some a -> c.verify a.prog | None -> ()))

(* What a step of the check has to say: severity, code, place and message of each thing. *)
and examine (c : compiler) (d : doc) (step : unit -> unit) =
  let found = ref [] in
  let add severity code (l : loc) msg = found := (severity, code, l, msg) :: !found in
  let guarded f =
    try f () with
    | Error (code, l, msg) -> add 1 code l msg
    | Unsupported (msg, l) -> add 2 "" l ("not supported yet: " ^ msg)
    | Stack_overflow -> add 1 "E0100" { file = d.path; line = 1; col = 1 } "the program is nested too deeply to be compiled"
    | Sys_error m -> add 1 "" { file = d.path; line = 1; col = 1 } m
    | e -> log "the check of %s raised %s" d.path (Printexc.to_string e) in
  guarded step;
  !found

and publish (d : doc) found =
  (* one list for each file that something is said of, and an empty one for each that had some *)
  let by_file = Hashtbl.create 4 in
  List.iter (fun (severity, code, (l : loc), msg) ->
      let file = if l.file = "" || l.file = "<builtin>" || l.file = "<prelude>" then d.path else l.file in
      let file = if Filename.is_relative file then Filename.concat (Sys.getcwd ()) file else file in
      let target = match Hashtbl.fold (fun _ (o : doc) acc -> if Loader.canonical o.path = Loader.canonical file then Some o else acc) docs None with
        | Some o -> o
        | None ->
            (* a file that is not open: read for its lines only *)
            { uri = uri_of_path file; path = file; text = (try Loader.read_file file with Sys_error _ -> ""); version = None; outline = None; dirty = false; unverified = false; lines = None; scanned = None;
              syntax = None; analysis = None; root = None; published = []; resolved = None; typed = None; copies = None } in
      let line = if l.line <= 0 then 1 else min l.line (Array.length (lines_of target)) in
      let col = if l.line <= 0 || l.line > Array.length (lines_of target) then 1 else max 1 l.col in
      (* the name or the character the place points at *)
      let text = line_text target (line - 1) in
      let len =
        let i = col - 1 in
        if i < String.length text && is_word_char text.[i] then begin
          let e = ref i in
          while !e < String.length text && is_word_char text.[!e] do incr e done;
          !e - i
        end else 1 in
      let diag = Json.Obj ([ ("range", range target line col len); ("severity", Json.Int severity); ("source", Json.Str "starnite"); ("message", Json.Str msg) ]
                           @ (if code = "" then [] else [ ("code", Json.Str code) ])) in
      Hashtbl.replace by_file target.uri (diag :: (try Hashtbl.find by_file target.uri with Not_found -> []))) found;
  (* the document itself is always answered for, so that an editor knows its check is done *)
  if not (Hashtbl.mem by_file d.uri) then Hashtbl.replace by_file d.uri [];
  report_for d (Hashtbl.fold (fun uri ds acc -> (uri, List.rev ds) :: acc) by_file [])

let fresh (c : compiler) (d : doc) = if d.dirty then check_doc c d

(* ---------- answers ---------- *)

let show_sig (sg : Types.fsig) : string =
  let open Types in
  let bound (t, args) = if args = [] then t else t ^ "[" ^ String.concat ", " (List.map show_ty args) ^ "]" in
  let tparams =
    if sg.stparams = [] then ""
    else "[" ^ String.concat ", " (List.map (fun (n, bs) -> if bs = [] then n else n ^ ": " ^ String.concat " + " (List.map bound bs)) sg.stparams) ^ "]" in
  let params = List.map (fun (m, n, t, _) -> (match m with MMut -> "mut " | MTake -> "take " | MBorrow -> "") ^ n ^ ": " ^ show_ty t) sg.sparams in
  let ret = match repr sg.sret, sg.slend with
    | TUnit, None -> ""
    | t, Some true -> " -> lend mut " ^ show_ty t
    | t, Some false -> " -> lend " ^ show_ty t
    | t, None -> " -> " ^ show_ty t in
  let effs = (if sg.seff.io then [ "io" ] else []) @ List.map show_ty sg.seff.errs in
  "fn " ^ sg.sdisplay ^ tparams ^ "(" ^ String.concat ", " params ^ ")" ^ ret ^ (if effs = [] then "" else " ! " ^ String.concat ", " effs)

(* The lines of a file the compiler has read: an open document's, or the file's. *)
let file_lines (file : string) : string array =
  try Array.of_list (String.split_on_char '\n' (Loader.read_file file)) with Sys_error _ -> [||]

(* The functions of the prelude that the backends implement have no body to look at: what is known
   of one is its head, as the prelude declares it. By name: the heads, and what they fail with. *)
let builtins : (string, string list * string list) Hashtbl.t option ref = ref None

let builtin (c : compiler) (name : string) : (string list * string list) option =
  let table = match !builtins with
    | Some t -> t
    | None ->
        let t = Hashtbl.create 256 in
        (try
           let syn, text = c.prelude () in
           let scanned = Array.of_list (Fmt.scan text) in
           List.iter (function
               | IFn fd ->
                   let heads, errs = try Hashtbl.find t fd.fname with Not_found -> ([], []) in
                   let fails = List.filter_map (function TyPath ([ ("io" | "pure") ], [], _) -> None | TyPath (p, _, _) -> Some (String.concat "." p) | _ -> None)
                       (Option.value ~default:[] fd.feffects) in
                   Hashtbl.replace t fd.fname (heads @ [ Doc.head_of scanned fd.floc.line ], List.sort_uniq compare (errs @ fails))
               | _ -> ()) syn.items
         with _ -> ());
        builtins := Some t; t in
  (* a built-in is named with the types it was chosen for after an @ *)
  let base = match String.index_opt name '@' with Some i -> String.sub name 0 i | None -> name in
  Hashtbl.find_opt table base

let sig_of_callee (a : analysis) (callee : Types.callee) : Types.fsig option =
  match callee with
  | Types.CFn (u, _) -> Option.map (fun (f : Types.tfn) -> f.fsig) (Hashtbl.find_opt a.prog.Types.fns u)
  | Types.CTrait (tr, _, m, _, _) -> Option.bind (Hashtbl.find_opt a.prog.Types.traits tr) (fun (t : Types.trait_info) -> List.assoc_opt m t.trmethods_)
  | _ -> None

(* What a call can fail with. *)
let errors_of_call (c : compiler) (a : analysis) (x : Types.texpr) : string list =
  match x.e with
  | Types.XCall (Types.CClosure f, _, _) -> (match Types.repr f.ty with Types.TFn fn -> List.map Types.show_ty fn.feff.errs | _ -> [])
  | Types.XCall (Types.CBuiltin (n, _), _, _) -> (match builtin c n with Some (_, errs) -> errs | None -> [])
  | Types.XCall (callee, _, _) -> (match sig_of_callee a callee with Some sg -> List.map Types.show_ty sg.seff.errs | None -> [])
  | _ -> []

(* The typed expression a name stands for: a variable, a call or a field that is written with it.
   A method or a field is recorded where its `.` stands. *)
let typed_at (a : analysis) (d : doc) (line0 : int) (col : int) (name : string) : Types.texpr option =
  match typed_of d with
  | None -> None
  | Some t ->
      let text = line_text d line0 in
      let at = Hashtbl.find_all t (line0 + 1, col + 1) in
      let dot = if col > 0 && text.[col - 1] = '.' then Hashtbl.find_all t (line0 + 1, col) else [] in
      (* what is written with this name, and not what was put around it: the text of a value in an
         f-string is a call of show at the place of the value *)
      let starts_with n = String.length n >= String.length name && String.sub n 0 (String.length name) = name
                          && (String.length n = String.length name || n.[String.length name] = '@') in
      let named (x : Types.texpr) =
        match x.e with
        | Types.XVar v -> v.vname = name
        | Types.XField (_, _, n) -> n = name
        | Types.XCall (Types.CBuiltin (n, _), _, _) -> starts_with n
        | Types.XCall (Types.CTrait (_, _, m, _, _), _, _) -> m = name
        | Types.XCall ((Types.CFn _ as callee), _, _) -> (match sig_of_callee a callee with Some sg -> sg.sdisplay = name | None -> false)
        | Types.XFnRef (u, _) -> (match Hashtbl.find_opt a.prog.Types.fns u with Some fn -> fn.fsig.sdisplay = name | None -> false)
        | Types.XStruct (n, _, _) | Types.XVariant (n, _, _, _) ->
            (* the name of the type, or of its module's type, or of one of its variants *)
            n = name || (String.length n > String.length name && String.sub n (String.length n - String.length name - 1) (String.length name + 1) = "." ^ name)
            || (match Hashtbl.find_opt a.prog.Types.decls n with
                | Some { dbody = Types.DData vs; _ } -> List.exists (fun (v : Types.variant_info) -> v.vname_ = name) vs
                | _ -> false)
        | _ -> false in
      let pick xs = match List.filter named xs with x :: _ -> Some x | [] -> None in
      (match pick (List.rev dot) with Some x -> Some x | None -> pick (List.rev at))

let items_named (f : Syntax.file) (name : string) : loc option =
  List.find_map (function
      | IFn fd when fd.fname = name -> Some fd.floc
      | IType td when td.tname = name -> Some td.tloc
      | IType { tbody = BData vs; _ } -> List.find_map (fun (v : variant) -> if v.vname = name then Some v.vloc else None) vs
      | ITrait tr when tr.trname = name -> Some tr.trloc
      | IConst (n, _, _, _, l) when n = name -> Some l
      | _ -> None) f.items

let location (file : string) (line : int) (col : int) (name : string) : Json.t =
  let lines = file_lines file in
  let line, col = match find_word lines line col name with Some at -> at | None -> (line, col) in
  let text = if line >= 1 && line <= Array.length lines then lines.(line - 1) else "" in
  let pos c = Json.Obj [ ("line", Json.Int (line - 1)); ("character", Json.Int (utf16_of_bytes text (c - 1))) ] in
  Json.Obj [ ("uri", Json.Str (uri_of_path file)); ("range", Json.Obj [ ("start", pos col); ("end", pos (col + String.length name)) ]) ]

let real_file (l : loc) = l.line > 0 && l.file <> "" && l.file.[0] <> '<'

let definition (c : compiler) (d : doc) (line0 : int) (col : int) : Json.t =
  fresh c d;
  match word_at d line0 col with
  | None -> Json.Null
  | Some (start, name) ->
      let local = match resolved_of d with
        | Some (uses, binders) ->
            (match Hashtbl.find_opt uses (line0 + 1, start + 1) with
             | Some at -> Some at
             | None -> if Hashtbl.mem binders (line0 + 1, start + 1) then Some (line0 + 1, start + 1) else None)
        | None -> None in
      (match local with
       | Some (l, cl) -> Json.Obj [ ("uri", Json.Str d.uri); ("range", range d l cl (String.length name)) ]
       | None ->
           let text = line_text d line0 in
           (* the item of a module: vec.add, vec.Vec3 *)
           let qualifier =
             if start > 0 && text.[start - 1] = '.' then (match word_at d line0 (start - 1) with Some (_, q) -> Some q | None -> None) else None in
           let in_module =
             match qualifier, d.analysis, d.syntax with
             | Some q, Some a, Some syn ->
                 List.find_map (function
                     | IImport (p, alias, _) when (match alias with Some al -> al = q | None -> List.nth p (List.length p - 1) = q) ->
                         Option.bind (List.assoc_opt (String.concat "." p) a.imported) (fun (m : Syntax.file) ->
                             Option.map (fun (l : loc) -> location m.path l.line l.col name) (items_named m name))
                     | _ -> None) syn.items
             | _ -> None in
           (match in_module with
            | Some loc -> loc
            | None ->
                let typed = match d.analysis with
                  | Some a ->
                      (match typed_at a d line0 start name with
                       | None -> None
                       | Some x ->
                      (match x.e with
                       | Types.XCall (callee, _, _) ->
                           (match sig_of_callee a callee with
                            | Some sg when sg.sdisplay = name && real_file sg.sloc -> Some (location sg.sloc.file sg.sloc.line sg.sloc.col name)
                            | _ -> None)
                       | Types.XFnRef (u, _) ->
                           (match Hashtbl.find_opt a.prog.Types.fns u with
                            | Some fn when real_file fn.fsig.sloc -> Some (location fn.fsig.sloc.file fn.fsig.sloc.line fn.fsig.sloc.col name)
                            | _ -> None)
                       | Types.XField (base, _, _) ->
                           (* the type the field is of *)
                           (match Types.repr base.ty with
                            | Types.TNamed (n, _) ->
                                (match Hashtbl.find_opt a.prog.Types.decls n with
                                 | Some dc when real_file dc.dloc -> Some (location dc.dloc.file dc.dloc.line dc.dloc.col name)
                                 | _ -> None)
                            | _ -> None)
                       | _ -> None))
                  | None -> None in
                (match typed with
                 | Some loc -> loc
                 | None ->
                     (* an item of this file by its name: a function, a type, a variant, a trait, a constant *)
                     (match Option.bind d.syntax (fun syn -> items_named syn name) with
                      | Some l -> location d.path l.line l.col name
                      | None -> Json.Null))))

let hover (c : compiler) (d : doc) (line0 : int) (col : int) : Json.t =
  fresh c d;
  match word_at d line0 col with
  | None -> Json.Null
  | Some (start, name) ->
      let code text = "```starnite\n" ^ text ^ "\n```" in
      let answer text =
        Json.Obj [ ("contents", Json.Obj [ ("kind", Json.Str "markdown"); ("value", Json.Str text) ]);
                   ("range", range d (line0 + 1) (start + 1) (String.length name)) ] in
      let with_doc head (l : loc) =
        let doc = if real_file l then Doc.doc_above (file_lines l.file) l.line else [] in
        code head ^ (if doc = [] then "" else "\n\n" ^ String.concat "\n" doc) in
      (* a variable, where it is used or where it is bound: its type is that of any use *)
      let variable =
        match resolved_of d with
        | Some (uses, binders) ->
            let binder = match Hashtbl.find_opt uses (line0 + 1, start + 1) with
              | Some b -> Some b
              | None -> if Hashtbl.mem binders (line0 + 1, start + 1) then Some (line0 + 1, start + 1) else None in
            Option.map (fun b ->
                let ty = match typed_of d with
                  | None -> None
                  | Some t ->
                      Hashtbl.fold (fun use b' acc ->
                          if acc <> None || b' <> b then acc
                          else List.find_map (fun (x : Types.texpr) -> match x.e with Types.XVar v when v.vname = name -> Some v | _ -> None) (Hashtbl.find_all t use)) uses None in
                match ty with
                | Some v -> code ((if v.vmut then "var " else match v.vkind with Types.VParam Syntax.MMut -> "mut " | Types.VParam Syntax.MTake -> "take " | _ -> "") ^ name ^ ": " ^ Types.show_ty v.vty)
                | None -> code name) binder
        | None -> None in
      (match variable with
       | Some text -> answer text
       | None ->
           (match (match d.analysis with Some a -> Option.map (fun x -> (a, x)) (typed_at a d line0 start name) | None -> None) with
            | Some (a, x) ->
                (match x.e with
                 | Types.XCall (callee, _, _) when (match sig_of_callee a callee with Some sg -> sg.sdisplay = name | None -> false) ->
                     let sg = Option.get (sig_of_callee a callee) in
                     answer (with_doc (show_sig sg) sg.sloc)
                 | Types.XFnRef (u, _) when Hashtbl.mem a.prog.Types.fns u ->
                     let sg = (Hashtbl.find a.prog.Types.fns u).fsig in
                     answer (with_doc (show_sig sg) sg.sloc)
                 | Types.XCall (Types.CBuiltin (n, _), _, _) when (match builtin c n with Some (heads, _) -> heads <> [] | None -> false) ->
                     let heads, _ = Option.get (builtin c n) in
                     (* a name the prelude declares more than once: each head, and what this call gives *)
                     answer (code (String.concat "\n" heads) ^ (if List.length heads > 1 then "\n\nHere it gives `" ^ Types.show_ty x.ty ^ "`." else ""))
                 | (Types.XStruct (n, _, _) | Types.XVariant (n, _, _, _)) when Hashtbl.mem a.prog.Types.decls n && real_file (Hashtbl.find a.prog.Types.decls n).dloc ->
                     (* the type a constructor makes: its definition *)
                     let dl = (Hashtbl.find a.prog.Types.decls n).dloc in
                     answer (with_doc (Doc.head_of (Array.of_list (Fmt.scan (String.concat "\n" (Array.to_list (file_lines dl.file))))) dl.line) dl)
                 | _ -> answer (code (name ^ ": " ^ Types.show_ty x.ty)))
            | _ ->
                (* an item of this file: its head as it is written *)
                (match Option.bind d.syntax (fun syn -> items_named syn name) with
                 | Some l -> answer (with_doc (Doc.head_of (scanned_of d) l.line) l)
                 | None -> Json.Null)))

(* Where the call that starts at (line, col), both from 1, ends: after the bracket that closes its
   arguments. A call starts at its name, or at the `.` before the name of a method. *)
let call_end (d : doc) (line : int) (col : int) : (int * int) option =
  let s = scanned_of d in
  if line < 1 || line > Array.length s then None
  else begin
    let toks = s.(line - 1).Fmt.toks in
    let n = Array.length toks in
    let i = ref 0 in
    while !i < n && toks.(!i).Fmt.col < col - 1 do incr i done;
    if !i >= n || toks.(!i).Fmt.col <> col - 1 then None
    else begin
      if Fmt.is_op toks.(!i) "." then incr i;
      if !i < n && toks.(!i).Fmt.k = Fmt.Word then begin
        incr i;
        (* type arguments, then the arguments; all on this line *)
        let skip op cl =
          if !i < n && Fmt.is_op toks.(!i) op then begin
            let depth = ref 0 and fin = ref false in
            while not !fin && !i < n do
              if Fmt.opener toks.(!i) then incr depth else if Fmt.closer toks.(!i) then decr depth;
              if !depth = 0 then fin := true;
              incr i
            done;
            !fin && Fmt.is_op toks.(!i - 1) cl
          end else false in
        ignore (skip "[" "]");
        if skip "(" ")" then (let t = toks.(!i - 1) in Some (line, t.Fmt.col + 2)) else None
      end else None
    end
  end

let inlay_hints (c : compiler) (d : doc) (first0 : int) (last0 : int) : Json.t =
  fresh c d;
  match d.analysis, typed_of d with
  | Some a, Some typed ->
      let hints = ref [] in
      let add line col label tooltip ~left =
        if line - 1 >= first0 && line - 1 <= last0 then
          hints := (line, col, Json.Obj [ ("position", position d line col); ("label", Json.Str label); ("tooltip", Json.Str tooltip);
                                          ((if left then "paddingLeft" else "paddingRight"), Json.Bool true) ]) :: !hints in
      (* a call that can fail is an exit of its function (section 5.4) *)
      let seen = Hashtbl.create 64 in
      Hashtbl.iter (fun (line, col) (x : Types.texpr) ->
          if line - 1 >= first0 && line - 1 <= last0 && not (Hashtbl.mem seen (line, col)) then
            match errors_of_call c a x with
            | [] -> ()
            | errs ->
                (match call_end d line col with
                 | Some (el, ec) ->
                     Hashtbl.replace seen (line, col) ();
                     add el ec "!" ("can fail with " ^ String.concat ", " errs) ~left:false
                 | None -> ())) typed;
      (* what the compiler worked out for a function that lists no effects (section 7.2) *)
      let scanned = scanned_of d in
      let sigs = Hashtbl.create 64 in
      Hashtbl.iter (fun _ (f : Types.tfn) -> if f.fsig.sloc.file = d.path then Hashtbl.replace sigs (f.fsig.sloc.line, f.fsig.sloc.col) f.fsig) a.prog.Types.fns;
      let fn_hint (fd : fn_def) =
        if fd.feffects = None && not fd.fexport && fd.floc.line - 1 >= first0 && fd.floc.line - 1 <= last0 then
          match Hashtbl.find_opt sigs (fd.floc.line, fd.floc.col) with
          | Some (sg : Types.fsig) when sg.seff.io || sg.seff.errs <> [] ->
              (* before the `:` that ends the head, when the head is on one line *)
              let toks = scanned.(fd.floc.line - 1).Fmt.toks in
              let depth = ref 0 and seen_paren = ref false and at = ref None in
              Array.iter (fun (t : Fmt.tok) ->
                  if !at = None then begin
                    if Fmt.opener t then (incr depth; seen_paren := true)
                    else if Fmt.closer t then decr depth
                    else if Fmt.is_op t ":" && !depth = 0 && !seen_paren then at := Some t.Fmt.col
                  end) toks;
              (match !at with
               | Some col ->
                   let effs = (if sg.seff.io then [ "io" ] else []) @ List.map Types.show_ty sg.seff.errs in
                   add fd.floc.line (col + 1) ("! " ^ String.concat ", " effs) "the effects the compiler worked out for this function" ~left:true
               | None -> ())
          | _ -> () in
      List.iter (function
          | IFn fd -> fn_hint fd
          | IImpl i -> List.iter fn_hint i.imethods
          | _ -> ()) a.user.items;
      (* where a write may copy a shared value (section 4.5) *)
      let copies = match d.copies with
        | Some cs -> cs
        | None -> let cs = (try c.copies a.prog with _ -> []) in d.copies <- Some cs; cs in
      List.iter (fun ((l : loc), msg) -> if l.file = d.path then add l.line l.col "copy" msg ~left:false) copies;
      Json.List (List.map (fun (_, _, h) -> h) (List.sort compare !hints))
  | _ -> Json.List []

let symbols (c : compiler) (d : doc) : Json.t =
  fresh c d;
  match (if d.syntax <> None then d.syntax else d.outline) with
  | None -> Json.List []
  | Some syn ->
      let lines = lines_of d in
      let line_of = function
        | IFn f -> f.floc.line | IType t -> t.tloc.line | ITrait t -> t.trloc.line | IImpl i -> i.iloc.line
        | IConst (_, _, _, _, l) -> l.line | ITest t -> t.tsloc.line | IImport (_, _, l) -> l.line in
      let next_start = Hashtbl.create 64 in
      let rec link = function a :: (b :: _ as rest) -> Hashtbl.replace next_start a b; link rest | _ -> () in
      link (List.sort_uniq compare (List.map line_of syn.items));
      let last_of line =
        (* the outline may be that of an earlier text, with more lines than this one *)
        let e = ref (min (Array.length lines) (match Hashtbl.find_opt next_start line with Some s -> s - 1 | None -> Array.length lines)) in
        let skip i = let t = String.trim lines.(i - 1) in t = "" || t.[0] = '#' in
        while !e > line && skip !e do decr e done;
        !e in
      let symbol ?(children = []) name kind (l : loc) ~last ~find =
        let last = max l.line last in
        let sl, sc = match (if find = "" then None else find_word lines l.line l.col find) with Some at -> at | None -> (l.line, l.col) in
        Json.Obj ([ ("name", Json.Str name); ("kind", Json.Int kind);
                    ("range", Json.Obj [ ("start", position d l.line 1); ("end", position d last (String.length (line_text d (last - 1)) + 1)) ]);
                    ("selectionRange", range d sl sc (max 1 (String.length find))) ]
                  @ (if children = [] then [] else [ ("children", Json.List children) ])) in
      let methods (ms : fn_def list) ~last =
        let rec go = function
          | [] -> []
          | (m : fn_def) :: rest ->
              let e = match rest with (n : fn_def) :: _ -> n.floc.line - 1 | [] -> last in
              symbol m.fname 6 m.floc ~last:e ~find:m.fname :: go rest in
        go ms in
      let seen_impl = Hashtbl.create 8 in
      Json.List (List.filter_map (fun it ->
          let last = last_of (line_of it) in
          match it with
          (* a bench block is read as a function with a name of the compiler's own *)
          | IFn f when String.length f.fname >= 2 && String.sub f.fname 0 2 = "__" -> None
          | IFn f -> Some (symbol f.fname 12 f.floc ~last ~find:f.fname)
          | IType t ->
              let kind = match t.tbody with BStruct _ -> 23 | BData _ -> 10 | _ -> 5 in
              let children = match t.tbody with
                | BData vs -> List.map (fun (v : variant) -> symbol v.vname 22 v.vloc ~last:v.vloc.line ~find:v.vname) vs
                | _ -> [] in
              Some (symbol ~children t.tname kind t.tloc ~last ~find:t.tname)
          | ITrait t -> Some (symbol ~children:(methods t.trmethods ~last) t.trname 11 t.trloc ~last ~find:t.trname)
          | IImpl i when i.imethods <> [] && not (Hashtbl.mem seen_impl (i.iloc.line, i.itrait)) ->
              Hashtbl.replace seen_impl (i.iloc.line, i.itrait) ();
              let tr = String.concat "." i.itrait in
              let ty = match i.ifor with TyPath (p, _, _) -> String.concat "." p | _ -> "" in
              Some (symbol ~children:(methods i.imethods ~last) (tr ^ " for " ^ ty) 19 i.iloc ~last ~find:"")
          | IConst (n, _, _, _, l) -> Some (symbol n 14 l ~last ~find:n)
          | ITest t -> Some (symbol ("test " ^ t.tsname) 12 t.tsloc ~last ~find:"")
          | _ -> None) syn.items)

exception Refused of string

(* The whole of a document as one edit. *)
let whole (d : doc) (text : string) : Json.t =
  let lines = lines_of d in
  let n = Array.length lines in
  Json.List [ Json.Obj [ ("range", Json.Obj [ ("start", Json.Obj [ ("line", Json.Int 0); ("character", Json.Int 0) ]);
                                              ("end", Json.Obj [ ("line", Json.Int (n - 1)); ("character", Json.Int (utf16_of_bytes lines.(n - 1) (String.length lines.(n - 1)))) ]) ]);
                         ("newText", Json.Str text) ] ]

let formatting (c : compiler) (d : doc) : Json.t =
  match (ignore (c.parse d.path); Fmt.format d.path d.text) with
  | out -> if out = d.text then Json.List [] else whole d out
  | exception Error (_, l, msg) -> raise (Refused (Printf.sprintf "line %d: %s" l.line msg))
  | exception Fmt.Unstable why -> raise (Refused ("the formatter would change what this file means (" ^ why ^ "); nothing was changed"))

(* The variable a position names: where it is bound, and every place it is written. *)
let variable_sites (d : doc) (line0 : int) (col : int) : (string * (int * int) * (int * int) list) option =
  match word_at d line0 col, resolved_of d with
  | Some (start, name), Some (uses, binders) ->
      let here = (line0 + 1, start + 1) in
      let binder = match Hashtbl.find_opt uses here with Some b -> Some b | None -> if Hashtbl.mem binders here then Some here else None in
      Option.map (fun b -> (name, b, b :: Hashtbl.fold (fun use b' acc -> if b' = b then use :: acc else acc) uses [])) binder
  | _ -> None

let valid_name (s : string) =
  s <> "" && ((s.[0] >= 'a' && s.[0] <= 'z') || s.[0] = '_') && String.for_all is_word_char s
  && not (Lexer.is_kw s) && not (String.length s >= 2 && String.sub s 0 2 = "__") && s <> "_"

let files_of (a : analysis) : (string * Syntax.file) list =
  (a.user.path, a.user) :: List.map (fun (_, (m : Syntax.file)) -> (m.path, m)) a.imported

(* The function a position names, where it is defined or where it is called: a function written
   at the top of a file of the program, not a method of a trait or an impl. Its name, where it is
   defined, and whether it is exported. *)
let function_target (d : doc) (a : analysis) (line0 : int) (col : int) : (string * loc * bool) option =
  match word_at d line0 col with
  | None -> None
  | Some (start, name) ->
      let top (l : loc) =
        List.find_map (fun (path, (m : Syntax.file)) ->
            if path <> l.file then None
            else List.find_map (function IFn fd when fd.fname = name && fd.floc.line = l.line && fd.floc.col = l.col -> Some fd.fexport | _ -> None) m.items) (files_of a) in
      let target =
        (* at its definition *)
        match List.find_map (function
            | IFn fd when fd.fname = name && find_word (lines_of d) fd.floc.line fd.floc.col name = Some (line0 + 1, start + 1) -> Some fd.floc
            | _ -> None) a.user.items with
        | Some l -> Some l
        | None ->
            (match typed_at a d line0 start name with
             | Some { e = Types.XCall ((Types.CFn _ as callee), _, _); _ } -> Option.map (fun (sg : Types.fsig) -> sg.sloc) (sig_of_callee a callee)
             | Some { e = Types.XFnRef (u, _); _ } -> Option.map (fun (fn : Types.tfn) -> fn.fsig.sloc) (Hashtbl.find_opt a.prog.Types.fns u)
             | _ -> None) in
      match target with
      | Some target when real_file target -> Option.map (fun exported -> (name, target, exported)) (top target)
      | _ -> None

(* Every place the name of a function is written in the files of one program: its definition, its
   calls and its uses as a value, as the checker has them, and the examples of the doc comments of
   its own file. Refuses where the name is written anywhere else that is not a local variable. *)
let function_sites (a : analysis) (name : string) (target : loc) : (string * int * int) list =
  let sites = ref [] in
  let cache = Hashtbl.create 4 in
  let lines_of_file file = match Hashtbl.find_opt cache file with Some l -> l | None -> let l = file_lines file in Hashtbl.replace cache file l; l in
  let k = String.length name in
  let word_is lines line col = (* the name stands whole at (line, col), both from 1 *)
    line >= 1 && line <= Array.length lines
    && (let text = lines.(line - 1) in
        col >= 1 && col - 1 + k <= String.length text && String.sub text (col - 1) k = name
        && (col - 1 + k = String.length text || not (is_word_char text.[col - 1 + k])) && (col = 1 || not (is_word_char text.[col - 2]))) in
  let add (l : loc) =
    let lines = lines_of_file l.file in
    if word_is lines l.line l.col then sites := (l.file, l.line, l.col) :: !sites
    (* a call written module.name starts at its `.` *)
    else if l.line >= 1 && l.line <= Array.length lines && l.col >= 1 && l.col <= String.length lines.(l.line - 1) && lines.(l.line - 1).[l.col - 1] = '.' && word_is lines l.line (l.col + 1)
    then sites := (l.file, l.line, l.col + 1) :: !sites
    else raise (Refused "the places this name is used could not all be found") in
  (match find_word (lines_of_file target.file) target.line target.col name with
   | Some (l, cl) -> sites := (target.file, l, cl) :: !sites
   | None -> raise (Refused "the places this name is used could not all be found"));
  let same u = match Hashtbl.find_opt a.prog.Types.fns u with
    | Some (fn : Types.tfn) -> fn.fsig.sdisplay = name && fn.fsig.sloc.file = target.file && fn.fsig.sloc.line = target.line && fn.fsig.sloc.col = target.col
    | None -> false in
  let visit (body : Types.texpr) =
    Cgen.walk_texpr (fun (x : Types.texpr) ->
        match x.e with
        | Types.XCall (Types.CFn (u, _), _, _) | Types.XFnRef (u, _) when same u && real_file x.l -> add x.l
        | _ -> ()) (fun _ -> ()) body in
  Hashtbl.iter (fun _ (fn : Types.tfn) -> visit fn.fbody) a.prog.Types.fns;
  List.iter (fun (_, body, _, _, _) -> visit body) a.prog.Types.tests;
  (* the examples of its own file's doc comments call it by its name alone *)
  Array.iteri (fun i text ->
      let t = String.trim text in
      if String.length t >= 2 && String.sub t 0 2 = "##" && (let rec has j = j + 3 <= String.length t && (String.sub t j 3 = ">>>" || has (j + 1)) in has 2) then begin
        let from = ref 1 in
        let fin = ref false in
        while not !fin do
          match find_word [| text |] 1 !from name with
          | Some (_, cl) ->
              if not (cl >= 2 && text.[cl - 2] = '.') then sites := (target.file, i + 1, cl) :: !sites;
              from := cl + k
          | None -> fin := true
        done
      end) (lines_of_file target.file);
  let sites = List.sort_uniq compare !sites in
  (* every other place the name is written must be a local variable of that name: what the
     rename cannot account for, it does not guess at *)
  List.iter (fun (path, (m : Syntax.file)) ->
      let lines = lines_of_file path in
      let uses, binders = resolve_file lines m in
      List.iteri (fun i (l : Fmt.line) ->
          Array.iter (fun (t : Fmt.tok) ->
              if t.k = Fmt.Word && t.text = name then begin
                let at = (i + 1, t.col + 1) in
                if not (List.mem (path, i + 1, t.col + 1) sites || Hashtbl.mem uses at || Hashtbl.mem binders at) then
                  raise (Refused (Printf.sprintf "'%s' is also written at %s:%d, where it is not a call of this function that the checker knows; rename it by hand" name (Filename.basename path) (i + 1)))
              end) l.Fmt.toks) (Fmt.scan (String.concat "\n" (Array.to_list lines)))) (files_of a);
  sites

let has_examples (lines : string array) =
  Array.exists (fun text ->
      let t = String.trim text in
      String.length t >= 5 && String.sub t 0 2 = "##" && (let rec has j = j + 3 <= String.length t && (String.sub t j 3 = ">>>" || has (j + 1)) in has 2)) lines

let rename_function (c : compiler) (d : doc) (a : analysis) (name, (target : loc), exported) (new_name : string) : Json.t =
  if name = "main" then raise (Refused "main is where a program starts; it keeps its name");
  (* the programs the rename is made in: the one asked from, and every other open document that has
     the function's file among its modules. A program that is not open is not seen. *)
  let same_file x y = Loader.canonical x = Loader.canonical y in
  let programs =
    (d, a) :: Hashtbl.fold (fun _ (o : doc) acc ->
        if o == d then acc
        else begin
          fresh c o;
          match o.analysis with
          | Some oa when List.exists (fun (path, _) -> same_file path target.file) (files_of oa) -> (o, oa) :: acc
          | _ -> acc
        end) docs [] in
  if exported && same_file d.path target.file && List.length programs = 1 then
    raise (Refused (Printf.sprintf "'%s' is exported, and only its own module is open: open a program that imports it too, so that its calls there are renamed with it" name));
  (* a file is named as each program names it; the edits are made by its canonical name *)
  let canon_target = { target with file = target.file } in
  let sites = List.concat_map (fun ((_ : doc), (pa : analysis)) ->
      (* the place of the definition as this program has it *)
      let here = match List.find_opt (fun (path, _) -> same_file path target.file) (files_of pa) with Some (path, _) -> { canon_target with file = path } | None -> canon_target in
      List.map (fun (f, l, cl) -> (Loader.canonical f, l, cl)) (function_sites pa name here)) programs
              |> List.sort_uniq compare in
  let files = List.concat_map (fun (_, pa) -> List.map fst (files_of pa)) programs |> List.map Loader.canonical |> List.sort_uniq compare in
  let texts = List.map (fun path -> (path, file_lines path)) files in
  (* the new name is written nowhere in the programs: it could be, or hide, something else *)
  List.iter (fun (path, lines) ->
      Array.iteri (fun i _ ->
          match find_word lines (i + 1) 1 new_name with
          | Some (l, _) when l = i + 1 -> raise (Refused (Printf.sprintf "'%s' is already written in the program (%s:%d)" new_name (Filename.basename path) l))
          | _ -> ()) lines) texts;
  let edited = List.map (fun (path, lines) ->
      let b = Buffer.create 4096 in
      Array.iteri (fun i text ->
          if i > 0 then Buffer.add_char b '\n';
          let here = List.filter_map (fun (f, l, cl) -> if f = path && l = i + 1 then Some cl else None) sites |> List.sort compare in
          let pos = ref 0 in
          List.iter (fun cl ->
              Buffer.add_string b (String.sub text !pos (cl - 1 - !pos));
              Buffer.add_string b new_name;
              pos := cl - 1 + String.length name) here;
          Buffer.add_string b (String.sub text !pos (String.length text - !pos))) lines;
      (path, Buffer.contents b)) texts in
  (* every program must check after the edit, with the examples of its doc comments; the texts are
     put back whatever it says *)
  let keys = List.map (fun (path, text) -> (path, text, Hashtbl.find_opt Loader.overlay path)) edited in
  List.iter (fun (key, text, _) -> Hashtbl.replace Loader.overlay key text) keys;
  let ok =
    (try
       List.iter (fun ((o : doc), (pa : analysis)) ->
           ignore (c.check ?root:o.root o.path);
           List.iter (fun (path, _) -> if has_examples (file_lines path) then c.check_examples ?root:o.root path) (files_of pa)) programs;
       None
     with
     | Error (_, l, msg) -> Some (Printf.sprintf "%s:%d: %s" (Filename.basename l.file) l.line msg)
     | e -> Some (Printexc.to_string e)) in
  List.iter (fun (key, _, was) -> match was with Some text -> Hashtbl.replace Loader.overlay key text | None -> Hashtbl.remove Loader.overlay key) keys;
  (match ok with Some why -> raise (Refused ("the program would not compile after this rename: " ^ why)) | None -> ());
  let changes = List.filter_map (fun (path, lines) ->
      match List.filter (fun (f, _, _) -> f = path) sites with
      | [] -> None
      | here ->
          let pos l cl = Json.Obj [ ("line", Json.Int (l - 1)); ("character", Json.Int (utf16_of_bytes lines.(l - 1) (cl - 1))) ] in
          (* by the address the editor has for the file, when it is open *)
          let uri = match Hashtbl.fold (fun _ (o : doc) acc -> if Loader.canonical o.path = path then Some o.uri else acc) docs None with Some u -> u | None -> uri_of_path path in
          Some (uri, Json.List (List.map (fun (_, l, cl) ->
              Json.Obj [ ("range", Json.Obj [ ("start", pos l cl); ("end", pos l (cl + String.length name)) ]); ("newText", Json.Str new_name) ]) here))) texts in
  Json.Obj [ ("changes", Json.Obj changes) ]

let rename (c : compiler) (d : doc) (line0 : int) (col : int) (new_name : string) : Json.t =
  fresh c d;
  if d.analysis = None then raise (Refused "the program has an error; a rename is checked against a program that compiles");
  if not (valid_name new_name) then raise (Refused (Printf.sprintf "'%s' is not a name a variable or a function can have" new_name));
  match variable_sites d line0 col with
  | None ->
      (match function_target d (Option.get d.analysis) line0 col with
       | Some found -> rename_function c d (Option.get d.analysis) found new_name
       | None -> raise (Refused "only a variable, a parameter or a function written at the top of a file can be renamed yet"))
  | Some (name, binder, sites) ->
      let lines = lines_of d in
      let sites = List.sort_uniq compare sites in
      (* every place holds the name, whole *)
      List.iter (fun (l, cl) ->
          let text = lines.(l - 1) in
          let k = String.length name in
          if not (cl - 1 + k <= String.length text && String.sub text (cl - 1) k = name
                  && (cl - 1 + k = String.length text || not (is_word_char text.[cl - 1 + k])) && (cl = 1 || not (is_word_char text.[cl - 2])))
          then raise (Refused "the places this name is used could not all be found")) sites;
      (* every use the checker has of this variable is among them *)
      (match typed_of d with
       | Some t ->
           let vid = List.find_map (fun site -> List.find_map (fun (x : Types.texpr) -> match x.e with Types.XVar v when v.vname = name -> Some v.vid | _ -> None) (Hashtbl.find_all t site)) sites in
           Option.iter (fun vid ->
               Hashtbl.iter (fun at (x : Types.texpr) ->
                   match x.e with
                   | Types.XVar v when v.vid = vid && not (List.mem at sites) -> raise (Refused "the places this name is used could not all be found")
                   | _ -> ()) t) vid
       | None -> ());
      (* the new name is not one the function already has: the program would still compile and mean something else *)
      let syn = Option.get d.syntax in
      let line_of = function
        | IFn f -> f.floc.line | IType t -> t.tloc.line | ITrait t -> t.trloc.line | IImpl i -> i.iloc.line
        | IConst (_, _, _, _, l) -> l.line | ITest t -> t.tsloc.line | IImport (_, _, l) -> l.line in
      let starts = List.sort_uniq compare (List.map line_of syn.items) in
      let first = List.fold_left (fun acc s -> if s <= fst binder then max acc s else acc) 1 starts in
      let last = match List.find_opt (fun s -> s > fst binder) starts with Some s -> s - 1 | None -> Array.length lines in
      for l = first to last do
        if find_word lines l 1 new_name <> None && (match find_word lines l 1 new_name with Some (fl, _) -> fl = l | None -> false) then
          raise (Refused (Printf.sprintf "'%s' is already a name in this function (line %d)" new_name l))
      done;
      (* and it is a name of nothing else the function can see *)
      if items_named syn new_name <> None then raise (Refused (Printf.sprintf "'%s' is already the name of an item of this file" new_name));
      (* the text after the edit must check *)
      let b = Buffer.create (String.length d.text + 64) in
      Array.iteri (fun i text ->
          if i > 0 then Buffer.add_char b '\n';
          let here = List.filter (fun (l, _) -> l = i + 1) sites |> List.map snd |> List.sort compare in
          let pos = ref 0 in
          List.iter (fun cl ->
              Buffer.add_string b (String.sub text !pos (cl - 1 - !pos));
              Buffer.add_string b new_name;
              pos := cl - 1 + String.length name) here;
          Buffer.add_string b (String.sub text !pos (String.length text - !pos))) lines;
      let key = Loader.canonical d.path in
      Hashtbl.replace Loader.overlay key (Buffer.contents b);
      let ok = (try ignore (c.check ?root:d.root d.path); None with
                | Error (_, l, msg) -> Some (Printf.sprintf "line %d: %s" l.line msg)
                | e -> Some (Printexc.to_string e)) in
      Hashtbl.replace Loader.overlay key d.text;
      (match ok with Some why -> raise (Refused ("the program would not compile after this rename: " ^ why)) | None -> ());
      Json.Obj [ ("changes", Json.Obj [ (d.uri, Json.List (List.map (fun (l, cl) -> Json.Obj [ ("range", range d l cl (String.length name)); ("newText", Json.Str new_name) ]) sites)) ]) ]

(* ---------- the protocol ---------- *)

let version = "0.1"

let capabilities =
  Json.Obj [
    ("positionEncoding", Json.Str "utf-16");
    ("textDocumentSync", Json.Obj [ ("openClose", Json.Bool true); ("change", Json.Int 2); ("save", Json.Bool true) ]);
    ("hoverProvider", Json.Bool true);
    ("definitionProvider", Json.Bool true);
    ("documentSymbolProvider", Json.Bool true);
    ("documentFormattingProvider", Json.Bool true);
    ("inlayHintProvider", Json.Bool true);
    ("renameProvider", Json.Obj [ ("prepareProvider", Json.Bool true) ]);
  ]

(* Input: messages framed by a Content-Length header. The server reads the descriptor itself, so
   that it can tell an editor that has gone quiet from one that is still typing. *)
let inbuf = Buffer.create 65536
let chunk = Bytes.create 65536
let eof = ref false

(* More input, waiting at most [timeout] seconds for it (a negative time waits for as long as it
   takes). False when none came. *)
let fill (timeout : float) : bool =
  if !eof then false
  else
    match Unix.select [ Unix.stdin ] [] [] timeout with
    | [], _, _ -> false
    | _ ->
        let n = Unix.read Unix.stdin chunk 0 (Bytes.length chunk) in
        if n = 0 then (eof := true; false) else (Buffer.add_subbytes inbuf chunk 0 n; true)
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> true

(* The largest message taken: a document is sent whole when it is opened. *)
let max_message = 256 * 1024 * 1024

(* The next whole message in the buffer, if there is one. *)
let take_message () : string option =
  let s = Buffer.contents inbuf in
  let n = String.length s in
  let rec find i = if i + 3 >= n then None else if s.[i] = '\r' && s.[i + 1] = '\n' && s.[i + 2] = '\r' && s.[i + 3] = '\n' then Some i else find (i + 1) in
  match find 0 with
  | None -> if n > 65536 then (log "a header that does not end"; eof := true); None
  | Some h ->
      let header = String.sub s 0 h in
      let len =
        List.find_map (fun line ->
            match String.index_opt line ':' with
            | Some i when String.lowercase_ascii (String.trim (String.sub line 0 i)) = "content-length" ->
                int_of_string_opt (String.trim (String.sub line (i + 1) (String.length line - i - 1)))
            | _ -> None) (String.split_on_char '\n' header) in
      (match len with
       | Some len when len >= 0 && len <= max_message ->
           if n >= h + 4 + len then begin
             let body = String.sub s (h + 4) len in
             Buffer.clear inbuf;
             Buffer.add_substring inbuf s (h + 4 + len) (n - h - 4 - len);
             Some body
           end else None
       | _ -> log "a message with no usable Content-Length"; eof := true; None)

let rec next_message (timeout : float) : string option =
  match take_message () with
  | Some m -> Some m
  | None -> if !eof then None else if fill timeout then next_message timeout else None

let doc_of_params (params : Json.t) : doc option =
  Option.bind (Json.str (Json.member "uri" (Json.member "textDocument" params))) (Hashtbl.find_opt docs)

let position_of (d : doc) (params : Json.t) : int * int =
  let p = Json.member "position" params in
  let line = Option.value ~default:0 (Json.int (Json.member "line" p)) in
  let ch = Option.value ~default:0 (Json.int (Json.member "character" p)) in
  (line, bytes_of_utf16 (line_text d line) ch)

(* How long the editor must be quiet before a changed document is checked. *)
let quiet = 0.12

let main (c : compiler) (_args : string list) : int =
  set_binary_mode_out stdout true;
  let shutdown = ref false and status = ref None in
  let reply id result = send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("id", id); ("result", result) ]) in
  let fail id code msg = send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("id", id); ("error", Json.Obj [ ("code", Json.Int code); ("message", Json.Str msg) ]) ]) in
  let handle (msg : Json.t) =
    let id = Json.member "id" msg and params = Json.member "params" msg in
    let request = id <> Json.Null in
    let with_doc f = match doc_of_params params with Some d -> f d | None -> if request then reply id Json.Null in
    match Json.str (Json.member "method" msg) with
    | None -> ()   (* an answer to a request: the server makes none *)
    | Some meth ->
        (match meth with
         | "initialize" ->
             let root = match Json.str (Json.member "rootUri" params) with
               | Some u -> path_of_uri u
               | None -> Json.str (Json.member "rootPath" params) in
             workspace := root;
             reply id (Json.Obj [ ("capabilities", capabilities); ("serverInfo", Json.Obj [ ("name", Json.Str "starnite"); ("version", Json.Str version) ]) ])
         | "initialized" -> ()
         | "shutdown" -> shutdown := true; reply id Json.Null
         | "exit" -> status := Some (if !shutdown then 0 else 1)
         | "textDocument/didOpen" ->
             let td = Json.member "textDocument" params in
             (match Json.str (Json.member "uri" td), Json.str (Json.member "text" td) with
              | Some uri, Some text ->
                  (match path_of_uri uri with
                   | Some path ->
                       let d = { uri; path; text = ""; version = Json.int (Json.member "version" td); outline = None; dirty = true; unverified = false; lines = None; scanned = None; syntax = None; analysis = None; root = None;
                                 published = []; resolved = None; typed = None; copies = None } in
                       Hashtbl.replace docs uri d;
                       set_text d text
                   | None -> ())
              | _ -> ())
         | "textDocument/didChange" ->
             with_doc (fun d ->
                 d.version <- Json.int (Json.member "version" (Json.member "textDocument" params));
                 List.iter (fun change ->
                     match Json.str (Json.member "text" change), Json.member "range" change with
                     | Some text, Json.Null -> set_text d text
                     | Some text, r ->
                         let at p = offset_of d.text (Option.value ~default:0 (Json.int (Json.member "line" p))) (Option.value ~default:0 (Json.int (Json.member "character" p))) in
                         let a = at (Json.member "start" r) and b = at (Json.member "end" r) in
                         let a = min a b and b = max a b in
                         set_text d (String.sub d.text 0 a ^ text ^ String.sub d.text b (String.length d.text - b))
                     | None, _ -> ()) (Json.list (Json.member "contentChanges" params));
                 (* a document that imports this one is checked again too *)
                 Hashtbl.iter (fun _ (o : doc) -> o.dirty <- true) docs)
         | "textDocument/didSave" -> Hashtbl.iter (fun _ (o : doc) -> o.dirty <- true) docs
         | "textDocument/didClose" ->
             with_doc (fun d ->
                 Hashtbl.remove docs d.uri;
                 Hashtbl.remove Loader.overlay (Loader.canonical d.path);
                 report_for ~closing:true d [];
                 Hashtbl.iter (fun _ (o : doc) -> o.dirty <- true) docs)
         | "textDocument/hover" -> with_doc (fun d -> let line, col = position_of d params in reply id (hover c d line col))
         | "textDocument/definition" -> with_doc (fun d -> let line, col = position_of d params in reply id (definition c d line col))
         | "textDocument/documentSymbol" -> with_doc (fun d -> reply id (symbols c d))
         | "textDocument/formatting" -> with_doc (fun d -> reply id (formatting c d))
         | "textDocument/inlayHint" ->
             with_doc (fun d ->
                 let r = Json.member "range" params in
                 let line k = Option.value ~default:(if k = "start" then 0 else max_int) (Json.int (Json.member "line" (Json.member k r))) in
                 reply id (inlay_hints c d (line "start") (line "end")))
         | "textDocument/prepareRename" ->
             with_doc (fun d ->
                 let line, col = position_of d params in
                 fresh c d;
                 let named = match variable_sites d line col, d.analysis with
                   | Some (name, _, _), _ -> Some name
                   | None, Some a -> Option.map (fun (name, _, _) -> name) (function_target d a line col)
                   | None, None -> None in
                 match named, word_at d line col with
                 | Some name, Some (start, _) -> reply id (range d (line + 1) (start + 1) (String.length name))
                 | _ -> reply id Json.Null)
         | "textDocument/rename" ->
             with_doc (fun d ->
                 let line, col = position_of d params in
                 reply id (rename c d line col (Option.value ~default:"" (Json.str (Json.member "newName" params)))))
         | _ -> if request then fail id (-32601) ("starnite lsp does not answer " ^ meth)) in
  while !status = None do
    let dirty = Hashtbl.fold (fun _ (d : doc) acc -> acc || d.dirty) docs false in
    let unverified = Hashtbl.fold (fun _ (d : doc) acc -> acc || d.unverified) docs false in
    (* a changed document waits for the editor to go quiet; the second step of a check only for
       what has already arrived *)
    match next_message (if dirty then quiet else if unverified then 0.0 else -1.0) with
    | Some text ->
        (match Json.parse text with
         | msg ->
             (try handle msg with
              | Refused why -> fail (Json.member "id" msg) (-32803) why
              | e ->
                  log "%s raised %s" (Option.value ~default:"a message" (Json.str (Json.member "method" msg))) (Printexc.to_string e);
                  if Json.member "id" msg <> Json.Null then fail (Json.member "id" msg) (-32603) "starnite lsp failed on this request")
         | exception Json.Bad why -> log "a message that is not JSON: %s" why; send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("id", Json.Null); ("error", Json.Obj [ ("code", Json.Int (-32700)); ("message", Json.Str why) ]) ]))
    | None ->
        if !eof then status := Some (if !shutdown then 0 else 1)
        else if dirty then Hashtbl.iter (fun _ (d : doc) -> if d.dirty then (try check_doc c d with e -> log "the check of %s raised %s" d.path (Printexc.to_string e))) docs
        else
          (* one document, then a look at what the editor has sent meanwhile *)
          (match Hashtbl.fold (fun _ (d : doc) acc -> if acc = None && d.unverified then Some d else acc) docs None with
           | Some d -> (try verify_doc c d with e -> log "the check of %s raised %s" d.path (Printexc.to_string e))
           | None -> ())
  done;
  Option.get !status
