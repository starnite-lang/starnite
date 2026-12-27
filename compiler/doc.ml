(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* starnite doc (section 19.5): HTML documentation from `##` comments.

   One page for each module of the program: the file it is given and every module that file
   imports, directly or not. An item is listed with the head it was written with, laid out in the
   formatter's style, and the doc comment that stands above it. A function also says what the
   compiler worked out and the head does not: the effects and the errors of a function that lists
   none. The examples of a doc comment, its `>>>` lines, are run as doc tests before anything is
   written (section 20.2).

   The pages are static and share one small style sheet. Nothing in them depends on when they were
   made, and a file whose text has not changed is not written again. *)

open Syntax

let read_file f = In_channel.with_open_bin f In_channel.input_all

let html_escape_to (b : Buffer.t) (s : string) =
  String.iter (fun c ->
      match c with
      | '&' -> Buffer.add_string b "&amp;"
      | '<' -> Buffer.add_string b "&lt;"
      | '>' -> Buffer.add_string b "&gt;"
      | '"' -> Buffer.add_string b "&quot;"
      | c -> Buffer.add_char b c) s

let esc (s : string) : string =
  let b = Buffer.create (String.length s + 16) in
  html_escape_to b s;
  Buffer.contents b

(* A name as part of an address or an id: its letters, digits, dots, hyphens and underscores. *)
let slug (s : string) : string =
  String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '.' | '-' | '_' -> c | _ -> '_') s

(* The text of a doc comment: the `##` lines that stand directly above line [line] (from 1), each
   without its marker and the one space after it. *)
let doc_above (lines : string array) (line : int) : string list =
  let body i =
    let t = String.trim lines.(i) in
    if String.length t >= 2 && String.sub t 0 2 = "##" then
      let r = String.sub t 2 (String.length t - 2) in
      Some (if r <> "" && r.[0] = ' ' then String.sub r 1 (String.length r - 1) else r)
    else None in
  let rec up i acc = if i < 0 then acc else match body i with Some t -> up (i - 1) (t :: acc) | None -> acc in
  (* a place may be that of an earlier text of the file, past the end of this one *)
  if line - 2 >= Array.length lines then [] else up (line - 2) []

(* The doc comment of a module: a block of `##` lines at the top of the file with an empty line
   after it, so that it is not the comment of the first item. *)
let module_doc (lines : string array) : string list =
  let n = Array.length lines in
  let is_doc i = let t = String.trim lines.(i) in String.length t >= 2 && String.sub t 0 2 = "##" in
  let plain i = let t = String.trim lines.(i) in t = "" || (t.[0] = '#' && not (is_doc i)) in
  let i = ref 0 in
  while !i < n && plain !i do incr i done;
  let st = !i in
  while !i < n && is_doc !i do incr i done;
  if !i > st && (!i >= n || String.trim lines.(!i) = "") then doc_above lines (!i + 1) else []

(* A line of a doc comment as HTML: `text` between backquotes is code. *)
let inline (b : Buffer.t) (s : string) =
  let parts = String.split_on_char '`' s in
  (* an odd count of backquotes leaves the last one as it is *)
  let closed = List.length parts mod 2 = 1 in
  List.iteri (fun i p ->
      if i mod 2 = 1 && (closed || i < List.length parts - 1) then (Buffer.add_string b "<code>"; html_escape_to b p; Buffer.add_string b "</code>")
      else begin
        if i mod 2 = 1 then Buffer.add_char b '`';
        html_escape_to b p
      end) parts

(* A doc comment as HTML: paragraphs, with the lines written four or more spaces in as they
   stand (the examples). *)
let doc_html (b : Buffer.t) (doc : string list) =
  let inline = inline b in
  let indented l = String.length l >= 4 && String.sub l 0 4 = "    " in
  let rec go = function
    | [] -> ()
    | l :: rest when String.trim l = "" -> go rest
    | l :: _ as ls when indented l ->
        let rec take acc = function
          | l :: rest when indented l || (String.trim l = "" && (match rest with n :: _ -> indented n | [] -> false)) -> take (l :: acc) rest
          | rest -> (List.rev acc, rest) in
        let block, rest = take [] ls in
        Buffer.add_string b "<pre>";
        List.iteri (fun i l ->
            if i > 0 then Buffer.add_char b '\n';
            html_escape_to b (if String.length l >= 4 then String.sub l 4 (String.length l - 4) else "")) block;
        Buffer.add_string b "</pre>\n";
        go rest
    | ls ->
        let rec take acc = function
          | l :: rest when String.trim l <> "" && not (indented l) -> take (l :: acc) rest
          | rest -> (List.rev acc, rest) in
        let para, rest = take [] ls in
        Buffer.add_string b "<p>";
        List.iteri (fun i l -> if i > 0 then Buffer.add_char b '\n'; inline (String.trim l)) para;
        Buffer.add_string b "</p>\n";
        go rest in
  go doc

(* The first sentence of a doc comment, for a list of names. *)
let summary (doc : string list) : string =
  match List.find_opt (fun l -> String.trim l <> "") doc with
  | None -> ""
  | Some l ->
      let l = String.trim l in
      (match String.index_opt l '.' with
       | Some i when i + 1 = String.length l || l.[i + 1] = ' ' -> String.sub l 0 (i + 1)
       | _ -> l)

(* The head of the item that starts on line [line] (from 1), on one line in the formatter's
   style: its tokens up to the `:` that opens its body, or to the end of its statement. *)
let head_of (scanned : Fmt.line array) (line : int) : string =
  let toks = ref [] and depth = ref 0 and i = ref (line - 1) and fin = ref false in
  while not !fin && !i < Array.length scanned do
    let l = scanned.(!i) in
    Array.iter (fun (t : Fmt.tok) ->
        if Fmt.opener t then incr depth else if Fmt.closer t then decr depth;
        toks := t :: !toks) l.Fmt.toks;
    incr i;
    if !depth <= 0 && (!toks <> [] || !i >= Array.length scanned) then fin := true
  done;
  let toks = Array.of_list (List.rev !toks) in
  (* the `:` of the body: the first one outside brackets after the parameters *)
  let n = Array.length toks in
  let cut = ref n and depth = ref 0 and seen = ref false in
  (try
     Array.iteri (fun j (t : Fmt.tok) ->
         if Fmt.opener t then (incr depth; seen := true)
         else if Fmt.closer t then decr depth
         else if Fmt.is_op t ":" && !depth = 0 && !seen then (cut := j; raise Exit)) toks
   with Exit -> ());
  (* a head with no parameters, such as a trait's, ends with the `:` of its block *)
  if !cut = n && n > 0 && Fmt.is_op toks.(n - 1) ":" then cut := n - 1;
  Fmt.render (Array.sub toks 0 !cut) ~first:true ~depth:0 ~after_operand:false ~tables:(ref [])

(* The lines [first, last] of a file (from 1) in the formatter's style, without the comments and
   the empty lines at their end. *)
let slice (lines : string array) (first : int) (last : int) : string =
  let last = ref (min last (Array.length lines)) in
  let skip i = let t = String.trim lines.(i - 1) in t = "" || t.[0] = '#' in
  while !last > first && skip !last do decr last done;
  let text = String.concat "\n" (Array.to_list (Array.sub lines (first - 1) (!last - first + 1))) in
  String.trim (try Fmt.layout_text text with _ -> text)

type entry = { kind : string; name : string; id : string; exported : bool; body : Buffer.t -> unit; sum : string }

let style = {|:root{--fg:#1b1f24;--bg:#fff;--dim:#57606a;--line:#d0d7de;--code:#f6f8fa;--link:#0550ae}
@media(prefers-color-scheme:dark){:root{--fg:#e6edf3;--bg:#0d1117;--dim:#8b949e;--line:#30363d;--code:#161b22;--link:#58a6ff}}
body{color:var(--fg);background:var(--bg);font:16px/1.5 system-ui,sans-serif;max-width:52rem;margin:0 auto;padding:1rem}
a{color:var(--link);text-decoration:none}a:hover{text-decoration:underline}
nav{color:var(--dim);border-bottom:1px solid var(--line);padding-bottom:.5rem;margin-bottom:1rem}
h1{font-size:1.6rem}h2{font-size:1.2rem;border-bottom:1px solid var(--line);margin-top:2rem}
code,pre{font:.9em ui-monospace,monospace;background:var(--code);border-radius:4px}
code{padding:.1em .3em}pre{padding:.6rem;overflow-x:auto}pre code{padding:0}
section{margin:1.2rem 0}section>h3{font-size:1rem;margin:0}section>h3 code{display:block;padding:.5rem;white-space:pre-wrap}
.fx{color:var(--dim);margin:.3rem 0}.priv{color:var(--dim);font-size:.8em}
ul.idx{list-style:none;padding:0}ul.idx li{margin:.2rem 0}
|}

(* What a function does that its head may not say: effects and errors, as the checker has them. *)
let effects_line (fd : fn_def) (sg : Types.fsig option) : string =
  match sg with
  | None -> ""
  | Some sg ->
      let eff = sg.Types.seff in
      let errs = List.map Types.show_ty eff.Types.errs in
      (* an exported function lists what it does (section 5.4); for any other the compiler works it out *)
      let how = if fd.feffects = None && not fd.fexport then " (worked out by the compiler)" else "" in
      let parts =
        (if eff.Types.io then [ "performs <code>io</code>" ] else [])
        @ (if errs = [] then [] else [ "can fail with " ^ String.concat ", " (List.map (fun e -> "<code>" ^ esc e ^ "</code>") errs) ]) in
      if parts = [] then "<p class=\"fx\">Effects: none" ^ how ^ ".</p>\n"
      else "<p class=\"fx\">Effects: " ^ String.concat "; " parts ^ how ^ ".</p>\n"

(* The entries of one module, in the order they are written. *)
let entries_of ~(all : bool) (file : Syntax.file) (src : string) (prog : Types.tprog) : entry list * string list =
  let lines = Array.of_list (String.split_on_char '\n' src) in
  let scanned = Array.of_list (Fmt.scan src) in
  let sigs : (int * int * string, Types.fsig) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter (fun _ (f : Types.tfn) ->
      let sg = f.Types.fsig in
      if sg.Types.sloc.file = file.path then Hashtbl.replace sigs (sg.Types.sloc.line, sg.Types.sloc.col, sg.Types.sdisplay) sg) prog.Types.fns;
  let sig_of (fd : fn_def) = Hashtbl.find_opt sigs (fd.floc.line, fd.floc.col, fd.fname) in
  let line_of = function
    | IFn f -> f.floc.line | IType t -> t.tloc.line | ITrait t -> t.trloc.line | IImpl i -> i.iloc.line
    | IConst (_, _, _, _, l) -> l.line | ITest t -> t.tsloc.line | IImport (_, _, l) -> l.line in
  (* where each item ends: the line before the next one starts *)
  let next_start = Hashtbl.create 64 in
  let rec link = function a :: (b :: _ as rest) -> Hashtbl.replace next_start a b; link rest | _ -> () in
  link (List.sort_uniq compare (List.map line_of file.items));
  let end_of line = match Hashtbl.find_opt next_start line with Some s -> s - 1 | None -> Array.length lines in
  let code text b = Buffer.add_string b "<pre><code>"; html_escape_to b text; Buffer.add_string b "</code></pre>\n" in
  let fn_body (fd : fn_def) doc b =
    Buffer.add_string b (effects_line fd (sig_of fd));
    doc_html b doc in
  let impls = Hashtbl.create 16 in
  List.iter (function
      | IImpl i when i.isugar <> SNot ->
          let ty = match i.ifor with TyPath (p, _, _) -> String.concat "." p | _ -> "" in
          Hashtbl.replace impls ty ((String.concat "." i.itrait) :: (try Hashtbl.find impls ty with Not_found -> []))
      | _ -> ()) file.items;
  let entries =
    List.filter_map (fun it ->
        match it with
        (* a bench block is read as a function with a name of the compiler's own *)
        | IFn fd when String.length fd.fname >= 2 && String.sub fd.fname 0 2 = "__" -> None
        | IFn fd when all || fd.fexport ->
            let doc = doc_above lines fd.floc.line in
            let head = head_of scanned fd.floc.line in
            Some { kind = "Functions"; name = fd.fname; id = "fn." ^ slug fd.fname; exported = fd.fexport; sum = summary doc;
                   body = (fun b -> Buffer.add_string b "<h3><code>"; html_escape_to b head; Buffer.add_string b "</code></h3>\n"; fn_body fd doc b) }
        | IType td when all || td.texport ->
            let doc = doc_above lines td.tloc.line in
            let text = slice lines td.tloc.line (end_of td.tloc.line) in
            let traits = List.sort_uniq compare (try Hashtbl.find impls td.tname with Not_found -> []) in
            Some { kind = "Types"; name = td.tname; id = "type." ^ slug td.tname; exported = td.texport; sum = summary doc;
                   body = (fun b ->
                     code text b;
                     if traits <> [] then begin
                       Buffer.add_string b "<p class=\"fx\">Implements: ";
                       Buffer.add_string b (String.concat ", " (List.map (fun t -> "<code>" ^ esc t ^ "</code>") traits));
                       Buffer.add_string b ".</p>\n"
                     end;
                     doc_html b doc) }
        | ITrait tr when all || tr.trexport ->
            let doc = doc_above lines tr.trloc.line in
            let head = head_of scanned tr.trloc.line in
            Some { kind = "Traits"; name = tr.trname; id = "trait." ^ slug tr.trname; exported = tr.trexport; sum = summary doc;
                   body = (fun b ->
                     Buffer.add_string b "<h3><code>"; html_escape_to b head; Buffer.add_string b "</code></h3>\n";
                     doc_html b doc;
                     List.iter (fun (m : fn_def) ->
                         Buffer.add_string b "<pre><code>"; html_escape_to b (head_of scanned m.floc.line); Buffer.add_string b "</code></pre>\n";
                         doc_html b (doc_above lines m.floc.line)) tr.trmethods) }
        | IConst (name, exported, _, _, l) when all || exported ->
            let doc = doc_above lines l.line in
            let text = slice lines l.line (end_of l.line) in
            Some { kind = "Constants"; name; id = "const." ^ slug name; exported; sum = summary doc;
                   body = (fun b -> code text b; doc_html b doc) }
        | _ -> None) file.items in
  (entries, module_doc lines)

let page ~(title : string) ~(nav : string) (body : Buffer.t -> unit) : string =
  let b = Buffer.create 4096 in
  Buffer.add_string b "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<title>";
  html_escape_to b title;
  Buffer.add_string b "</title>\n<link rel=\"stylesheet\" href=\"starnite-doc.css\">\n</head>\n<body>\n<nav>";
  Buffer.add_string b nav;
  Buffer.add_string b "</nav>\n<main>\n";
  body b;
  Buffer.add_string b "</main>\n</body>\n</html>\n";
  Buffer.contents b

let rec mkdirs d = if d <> "" && d <> "." && d <> "/" && not (Sys.file_exists d) then (mkdirs (Filename.dirname d); Unix.mkdir d 0o755)

(* A file is written only when its text is new, so that a second run touches nothing. Returns the
   bytes of the file. *)
let write_if_changed (path : string) (text : string) : int =
  let same = Sys.file_exists path && (try read_file path = text with Sys_error _ -> false) in
  if not same then Out_channel.with_open_bin path (fun oc -> output_string oc text);
  String.length text

let usage = {|usage: starnite doc <file.stn> [-o <directory>] [--all] [--no-test]

  -o <directory>  where the pages go (default: doc)
  --all           list the items that are not exported too
  --no-test       do not run the examples of the doc comments first
|}

(* [front_end file] checks a program and gives its syntax, the modules it imports and its typed
   form; [doc_tests file] runs the examples of the doc comments of one module and says whether any
   failed. Returns the exit status. *)
let main ~(front_end : string -> Syntax.file * (string * Syntax.file) list * Types.tprog)
    ~(doc_tests : root:string -> string -> bool) (args : string list) : int =
  let out = ref "doc" and all = ref false and test = ref true and files = ref [] and bad = ref false in
  let rec opts = function
    | "-o" :: d :: rest -> out := d; opts rest
    | "--all" :: rest -> all := true; opts rest
    | "--no-test" :: rest -> test := false; opts rest
    | x :: rest -> if x <> "" && x.[0] = '-' then bad := true else files := x :: !files; opts rest
    | [] -> () in
  opts args;
  match !files with
  | [ file ] when not !bad ->
      let user, imported, prog = front_end file in
      let entry_name = Filename.remove_extension (Filename.basename file) in
      let modules = (entry_name, user) :: imported in
      (* the examples first: documentation whose examples are wrong is not written *)
      (* each module is checked from where the program is, as it was when the program was *)
      let failed = !test && List.fold_left (fun acc (_, (m : Syntax.file)) -> doc_tests ~root:(Filename.dirname file) m.path || acc) false modules in
      if failed then (prerr_endline "error: an example in a doc comment failed; nothing was written (--no-test writes the pages anyway)"; 1)
      else begin
        mkdirs !out;
        let bytes = ref 0 and count = ref 0 in
        let emit name text = bytes := !bytes + write_if_changed (Filename.concat !out name) text; incr count in
        emit "starnite-doc.css" style;
        let index = ref [] in
        List.iter (fun (name, (m : Syntax.file)) ->
            let src = read_file m.path in
            (* a module that exports nothing is a program: all of it is listed *)
            let exports = List.exists (function IFn f -> f.fexport | IType t -> t.texport | ITrait t -> t.trexport | IConst (_, e, _, _, _) -> e | _ -> false) m.items in
            let entries, mdoc = entries_of ~all:(!all || not exports) m src prog in
            (* index.html is the list of modules, and a module may be named index *)
            let file_name = (if slug name = "index" then "index.module" else slug name) ^ ".html" in
            index := (name, file_name, summary mdoc, entries) :: !index;
            emit file_name
              (page ~title:(name ^ " - Starnite documentation") ~nav:"<a href=\"index.html\">All modules</a>" (fun b ->
                   Buffer.add_string b "<h1>Module <code>"; html_escape_to b name; Buffer.add_string b "</code></h1>\n";
                   doc_html b mdoc;
                   List.iter (fun kind ->
                       match List.filter (fun e -> e.kind = kind) entries with
                       | [] -> ()
                       | es ->
                           Printf.bprintf b "<h2>%s</h2>\n" kind;
                           List.iter (fun e ->
                               Printf.bprintf b "<section id=\"%s\">\n" (esc e.id);
                               e.body b;
                               if not e.exported && exports then Buffer.add_string b "<p class=\"priv\">Not exported.</p>\n";
                               Buffer.add_string b "</section>\n") es) [ "Functions"; "Types"; "Traits"; "Constants" ])))
          modules;
        emit "index.html"
          (page ~title:(entry_name ^ " - Starnite documentation") ~nav:"Starnite documentation" (fun b ->
               Buffer.add_string b "<h1>Modules</h1>\n";
               List.iter (fun (name, file_name, sum, entries) ->
                   Printf.bprintf b "<h2><a href=\"%s\"><code>%s</code></a></h2>\n" (esc file_name) (esc name);
                   if sum <> "" then (Buffer.add_string b "<p>"; inline b sum; Buffer.add_string b "</p>\n");
                   if entries <> [] then begin
                     Buffer.add_string b "<ul class=\"idx\">\n";
                     List.iter (fun e ->
                         Printf.bprintf b "<li><a href=\"%s#%s\"><code>%s</code></a>" (esc file_name) (esc e.id) (esc e.name);
                         if e.sum <> "" then (Buffer.add_string b " "; inline b e.sum);
                         Buffer.add_string b "</li>\n") entries;
                     Buffer.add_string b "</ul>\n"
                   end) (List.rev !index)));
        Printf.printf "%d files, %d bytes, in %s\n" !count !bytes !out;
        0
      end
  | _ -> print_string usage; 2
