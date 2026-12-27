(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* A client of `starnite lsp` for tests and measurements (section 19.5).

     client <starnite> <script>

   It starts the server, opens the session, and does what each line of the script says, in the
   directory it is run in. What the server answers is printed, one line for each answer, with the
   address of that directory written as $ROOT, so that a run can be compared with a reviewed copy.

     open FILE                      the document is opened with the text of the file
     edit FILE L:C-L:C TEXT         the range is replaced (TEXT is a JSON string)
     replace FILE OTHER             the whole text becomes that of OTHER
     close FILE
     diagnostics FILE               waits for what the next check says of FILE
     hover FILE L:C                 a line from 1, a column from 1 in UTF-16 units
     definition FILE L:C
     prepare FILE L:C
     rename FILE L:C NAME
     symbols FILE
     format FILE
     hints FILE
     raw TEXT                       the bytes of TEXT (a JSON string) as they are
     flush                          prints what the server said that no line asked for
     request METHOD PARAMS          any request
     time FILE N                    N rounds of an edit that puts an error in FILE and one that takes
                                    it out: the time from each to its diagnostics, and the server's
                                    memory (for bench/tools/run.sh)
   A line that starts with # is a comment. *)

let root = Sys.getcwd ()
let uri file = "file://" ^ Filename.concat root file
let read_file f = In_channel.with_open_bin f In_channel.input_all

let replace_all (s : string) (sub : string) (by : string) : string =
  let b = Buffer.create (String.length s) in
  let k = String.length sub and n = String.length s in
  let i = ref 0 in
  while !i < n do
    if !i + k <= n && String.sub s !i k = sub then (Buffer.add_string b by; i := !i + k)
    else (Buffer.add_char b s.[!i]; incr i)
  done;
  Buffer.contents b

let () =
  let starnite = Sys.argv.(1) and script = Sys.argv.(2) in
  let to_r, to_w = Unix.pipe () and from_r, from_w = Unix.pipe () in
  Unix.set_close_on_exec to_w; Unix.set_close_on_exec from_r;
  let pid = Unix.create_process starnite [| starnite; "lsp" |] to_r from_w Unix.stderr in
  Unix.close to_r; Unix.close from_w;
  let send_raw (s : string) = ignore (Unix.write_substring to_w s 0 (String.length s)) in
  let send (v : Json.t) = let body = Json.to_string v in send_raw (Printf.sprintf "Content-Length: %d\r\n\r\n%s" (String.length body) body) in
  let buf = Buffer.create 65536 and chunk = Bytes.create 65536 in
  (* the next message of the server, or None when it has closed its output or says nothing for 20 s *)
  let rec recv () : Json.t option =
    let s = Buffer.contents buf in
    let n = String.length s in
    let rec find i = if i + 3 >= n then None else if String.sub s i 4 = "\r\n\r\n" then Some i else find (i + 1) in
    let whole = match find 0 with
      | Some h ->
          let len = Scanf.sscanf (String.sub s 0 h) "Content-Length: %d" (fun d -> d) in
          if n >= h + 4 + len then begin
            Buffer.clear buf; Buffer.add_substring buf s (h + 4 + len) (n - h - 4 - len);
            Some (String.sub s (h + 4) len)
          end else None
      | None -> None in
    match whole with
    | Some body -> Some (Json.parse body)
    | None ->
        (match Unix.select [ from_r ] [] [] 20.0 with
         | [], _, _ -> None
         | _ -> let k = Unix.read from_r chunk 0 (Bytes.length chunk) in if k = 0 then None else (Buffer.add_subbytes buf chunk 0 k; recv ())) in
  let next_id = ref 0 in
  let show (v : Json.t) = replace_all (Json.to_string v) ("file://" ^ root) "$ROOT" in
  (* the answer to a request; what the server says on its own before it is printed as it comes *)
  let pending : Json.t list ref = ref [] in
  let rec answer id : Json.t =
    match recv () with
    | None -> Json.Str "no answer"
    | Some m when Json.member "id" m = Json.Int id -> if Json.member "error" m <> Json.Null then Json.Obj [ ("error", Json.member "message" (Json.member "error" m)) ] else Json.member "result" m
    | Some m -> pending := m :: !pending; answer id in
  let request meth params = incr next_id; send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("id", Json.Int !next_id); ("method", Json.Str meth); ("params", params) ]); answer !next_id in
  let notify meth params = send (Json.Obj [ ("jsonrpc", Json.Str "2.0"); ("method", Json.Str meth); ("params", params) ]) in
  (* what the server says of a file for the text it now has: the diagnostics that carry the number
     of that text, or, for a file that is not open, the next ones. Older ones are dropped. *)
  let versions : (string, int) Hashtbl.t = Hashtbl.create 8 in
  let rec diagnostics_of u : Json.t =
    let mine m = Json.member "method" m = Json.Str "textDocument/publishDiagnostics" && Json.member "uri" (Json.member "params" m) = Json.Str u in
    let current m = match Hashtbl.find_opt versions u with
      | Some v -> Json.member "version" (Json.member "params" m) = Json.Int v
      | None -> Json.member "version" (Json.member "params" m) = Json.Null in
    let found = List.find_opt (fun m -> mine m && current m) (List.rev !pending) in
    pending := List.filter (fun m -> not (mine m)) !pending;
    match found with
    | Some m -> Json.member "diagnostics" (Json.member "params" m)
    | None -> (match recv () with None -> Json.Str "no diagnostics" | Some m -> pending := m :: !pending; diagnostics_of u) in
  let td file = ("textDocument", Json.Obj [ ("uri", Json.Str (uri file)) ]) in
  let pos s = Scanf.sscanf s "%d:%d" (fun l c -> Json.Obj [ ("line", Json.Int (l - 1)); ("character", Json.Int (c - 1)) ]) in
  ignore (request "initialize" (Json.Obj [ ("processId", Json.Null); ("rootUri", Json.Str ("file://" ^ root)); ("capabilities", Json.Obj []) ]));
  notify "initialized" (Json.Obj []);
  let change file changes =
    let v = 1 + (try Hashtbl.find versions (uri file) with Not_found -> 1) in
    Hashtbl.replace versions (uri file) v;
    notify "textDocument/didChange" (Json.Obj [ ("textDocument", Json.Obj [ ("uri", Json.Str (uri file)); ("version", Json.Int v) ]); ("contentChanges", Json.List changes) ]) in
  let range_of s = Scanf.sscanf s "%d:%d-%d:%d" (fun a b c d -> Json.Obj [ ("start", pos (Printf.sprintf "%d:%d" a b)); ("end", pos (Printf.sprintf "%d:%d" c d)) ]) in
  List.iter (fun line ->
      let line = String.trim line in
      if line <> "" && line.[0] <> '#' then begin
        let words = String.split_on_char ' ' line in
        let rest k = String.concat " " (List.filteri (fun i _ -> i >= k) words) in
        let out v = print_endline (line ^ "\n  " ^ show v) in
        match words with
        | [ "open"; f ] -> Hashtbl.replace versions (uri f) 1; notify "textDocument/didOpen" (Json.Obj [ ("textDocument", Json.Obj [ ("uri", Json.Str (uri f)); ("languageId", Json.Str "starnite"); ("version", Json.Int 1); ("text", Json.Str (read_file f)) ]) ])
        | "edit" :: f :: r :: _ -> change f [ Json.Obj [ ("range", range_of r); ("text", Json.parse (rest 3)) ] ]
        | [ "replace"; f; g ] -> change f [ Json.Obj [ ("text", Json.Str (read_file g)) ] ]
        | [ "close"; f ] -> Hashtbl.remove versions (uri f); notify "textDocument/didClose" (Json.Obj [ td f ])
        | [ "diagnostics"; f ] -> out (diagnostics_of (uri f))
        | [ "hover"; f; p ] -> out (Json.member "value" (Json.member "contents" (request "textDocument/hover" (Json.Obj [ td f; ("position", pos p) ]))))
        | [ "definition"; f; p ] -> out (request "textDocument/definition" (Json.Obj [ td f; ("position", pos p) ]))
        | [ "prepare"; f; p ] -> out (request "textDocument/prepareRename" (Json.Obj [ td f; ("position", pos p) ]))
        | [ "rename"; f; p; name ] -> out (request "textDocument/rename" (Json.Obj [ td f; ("position", pos p); ("newName", Json.Str name) ]))
        | [ "symbols"; f ] -> out (request "textDocument/documentSymbol" (Json.Obj [ td f ]))
        | [ "format"; f ] -> out (request "textDocument/formatting" (Json.Obj [ td f; ("options", Json.Obj [ ("tabSize", Json.Int 4); ("insertSpaces", Json.Bool true) ]) ]))
        | [ "hints"; f ] -> out (request "textDocument/inlayHint" (Json.Obj [ td f; ("range", Json.Obj [ ("start", pos "1:1"); ("end", pos "100000:1") ]) ]))
        | "raw" :: _ -> (match Json.parse (rest 1) with Json.Str s -> send_raw s | _ -> ())
        | [ "flush" ] ->
            (* what the server said that no line above asked for, diagnostics apart *)
            let others = List.filter (fun m -> Json.member "method" m <> Json.Str "textDocument/publishDiagnostics") (List.rev !pending) in
            pending := List.filter (fun m -> Json.member "method" m = Json.Str "textDocument/publishDiagnostics") !pending;
            print_endline line;
            List.iter (fun m -> print_endline ("  " ^ show m)) others
        | "request" :: meth :: _ -> out (request meth (Json.parse (replace_all (rest 2) "$ROOT" ("file://" ^ root))))
        | [ "time"; f; n ] ->
            (* N rounds of two edits: a line with an unknown name is put at the end of the file, then
               taken out. The first is answered by the first step of the check, with the error; the
               second after the whole check, when the program is known to be clean. *)
            let n = int_of_string n in
            let text = read_file f in
            let lines = List.length (String.split_on_char '\n' text) in
            let last_len = String.length (List.nth (String.split_on_char '\n' text) (lines - 1)) in
            let at = pos (Printf.sprintf "%d:%d" lines (last_len + 1)) in
            let after = pos (Printf.sprintf "%d:1" (lines + 2)) in
            let timed edit =
              let t0 = Unix.gettimeofday () in
              change f [ edit ];
              let d = diagnostics_of (uri f) in
              ((Unix.gettimeofday () -. t0) *. 1000.0, d) in
            let errors = Array.make n 0.0 and clean = Array.make n 0.0 in
            for i = 0 to n - 1 do
              let t, d = timed (Json.Obj [ ("range", Json.Obj [ ("start", at); ("end", at) ]); ("text", Json.Str "\nfn timed_edit_probe() -> Int: no_such_name_anywhere\n") ]) in
              if d = Json.List [] then (prerr_endline "client: the edit was not reported as an error"; exit 2);
              errors.(i) <- t;
              let t, d = timed (Json.Obj [ ("range", Json.Obj [ ("start", at); ("end", after) ]); ("text", Json.Str "") ]) in
              if d <> Json.List [] then (prerr_endline ("client: the program is not clean after the edit was taken back: " ^ Json.to_string d); exit 2);
              clean.(i) <- t
            done;
            Array.sort compare errors; Array.sort compare clean;
            let status = try read_file (Printf.sprintf "/proc/%d/status" pid) with _ -> "" in
            let field name = List.find_map (fun l -> if String.length l > String.length name && String.sub l 0 (String.length name) = name then Some (String.trim (String.sub l (String.length name) (String.length l - String.length name))) else None) (String.split_on_char '\n' status) in
            Printf.printf "time %s (%d lines), %d rounds: an error shows %.0f ms after the edit (median; 95th %.0f), a clean program is confirmed after %.0f ms (95th %.0f); both include the 120 ms the server waits for the editor to go quiet. Server memory %s, peak %s\n"
              f lines n errors.(n / 2) errors.(n * 95 / 100) clean.(n / 2) clean.(n * 95 / 100)
              (Option.value ~default:"?" (field "VmRSS:")) (Option.value ~default:"?" (field "VmHWM:"))
        | _ -> prerr_endline ("client: cannot read the line: " ^ line); exit 2
      end) (String.split_on_char '\n' (read_file script));
  ignore (request "shutdown" Json.Null);
  notify "exit" Json.Null;
  Unix.close to_w;
  let _, st = Unix.waitpid [] pid in
  (match st with Unix.WEXITED 0 -> () | Unix.WEXITED n -> Printf.printf "the server exited with status %d\n" n | _ -> print_endline "the server was killed")
