(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Driving the C compiler (section 11.6). *)

type opts = {
  release : bool; cc : string option; keep_c : bool;
  profile : bool;                                     (* --profile-copies (section 9.8) *)
  counters : bool;                                    (* the counting build of a bench (section 20.3) *)
  explain : (Syntax.loc * string) list ref option;    (* --explain-copies: where the list goes *)
}

(* A fresh private directory: the name is random, and an existing path is never reused,
   so nobody else can place or swap the files that are compiled and run. *)
let scratch_dir () =
  Random.self_init ();
  let base = Filename.get_temp_dir_name () in
  let rec attempt n =
    let d = Filename.concat base (Printf.sprintf "starnite-%d-%08x%08x" (Unix.getpid ()) (Random.bits ()) (Random.bits ())) in
    match Unix.mkdir d 0o700 with
    | () -> d
    | exception Unix.Unix_error (Unix.EEXIST, _, _) when n < 100 -> attempt (n + 1)
  in
  attempt 0

let write path s = Out_channel.with_open_bin path (fun oc -> output_string oc s)

let cc_cmd o =
  match o.cc with
  | Some c -> c
  | None -> (match Sys.getenv_opt "CC" with Some c when c <> "" -> c | _ -> "cc")

(* Whether the C compiler is clang, asked once of the compiler itself. *)
let is_clang =
  let memo = Hashtbl.create 2 in
  fun o ->
    let cc = cc_cmd o in
    match Hashtbl.find_opt memo cc with
    | Some b -> b
    | None ->
        let b =
          try
            let ic = Unix.open_process_in (Printf.sprintf "%s --version 2>/dev/null" cc) in
            let text = In_channel.input_all ic in
            ignore (Unix.close_process_in ic);
            let n = String.length text in
            let rec has i = i + 5 <= n && (String.sub text i 5 = "clang" || has (i + 1)) in
            has 0
          with _ -> false
        in
        Hashtbl.replace memo cc b;
        b

(* Whether the C compiler takes -fstack-clash-protection, asked once of the compiler by compiling an
   empty file with it. *)
let takes_stack_probes =
  let memo = Hashtbl.create 2 in
  fun o ->
    let cc = cc_cmd o in
    match Hashtbl.find_opt memo cc with
    | Some b -> b
    | None ->
        let b =
          try
            let dir = Filename.get_temp_dir_name () in
            let src = Filename.temp_file ~temp_dir:dir "stn_probe" ".c" in
            let obj = Filename.chop_suffix src ".c" ^ ".o" in
            Out_channel.with_open_bin src (fun oc -> output_string oc "int stn_probe;\n");
            let ok = Sys.command (Printf.sprintf "%s -fstack-clash-protection -c %s -o %s >/dev/null 2>&1" cc (Filename.quote src) (Filename.quote obj)) = 0 in
            (try Sys.remove src with _ -> ());
            (try Sys.remove obj with _ -> ());
            ok
          with _ -> false
        in
        Hashtbl.replace memo cc b;
        b

(* The runtime as the C compiler is to see it: its source, or, when STN_RUNTIME_CACHE names a
   directory, an object compiled from it once for this source, compiler and set of flags and kept
   there. The runtime is most of what a small program compiles (1.3 s of 1.5 at -O2), so a test
   suite that builds hundreds of programs sets it. The name of the object is a digest of all three;
   it is written under a name of its own and then renamed, so that builds running at once share it
   without ever reading half of one. *)
let runtime_object o flags dir =
  let src = Filename.concat dir "stn_runtime.c" in
  match Sys.getenv_opt "STN_RUNTIME_CACHE" with
  | None | Some "" -> src
  | Some cache ->
      let key = Digest.to_hex (Digest.string (String.concat "\000" [ Runtime_src.header; Runtime_src.source; cc_cmd o; flags ])) in
      let obj = Filename.concat cache (key ^ ".o") in
      if Sys.file_exists obj then obj
      else begin
        (try Unix.mkdir cache 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
        let part = Printf.sprintf "%s.%d.part.o" (Filename.concat cache key) (Unix.getpid ()) in
        let cmd = Printf.sprintf "%s -std=c11 %s -w -I%s -c %s -o %s" (cc_cmd o) flags (Filename.quote dir) (Filename.quote src) (Filename.quote part) in
        if Sys.command cmd = 0 then begin
          (try Unix.rename part obj with Unix.Unix_error _ -> ());
          if Sys.file_exists obj then obj else src
        end else begin
          (try Sys.remove part with _ -> ());
          src
        end
      end

(* The native backend (section 11.7): --native, or STN_BACKEND=native, has the program's own code
   compiled by this compiler; the C compiler then only builds the runtime and links. *)
let native = ref (Sys.getenv_opt "STN_BACKEND" = Some "native")

let build o (prog : Types.tprog) (exe : string) =
  let c = Cgen.emit ?explain:o.explain ~profile:o.profile prog ~debug:(not o.release) in
  let dir = scratch_dir () in
  write (Filename.concat dir "stn_runtime.h") Runtime_src.header;
  write (Filename.concat dir "stn_runtime.c") Runtime_src.source;
  let cfile = if o.keep_c then exe ^ ".c" else Filename.concat dir "main.c" in
  write cfile c;
  (* A release build starts every function and loop on a 64-byte boundary. Without it the speed of
     a loop depends on where the code before it happens to end: moving unchanged code by sixteen
     bytes changed single benchmarks by up to 80%. It costs about 5% of the size of the code. *)
  let flags = if o.release then "-O2 -fno-strict-aliasing -falign-functions=64 -falign-loops=64" else "-O0 -g -DSTN_DEBUG" in
  (* Clang unrolls a loop with more than one way out (every overflow check is one) only by testing
     the count after each copy of the body; with this it unrolls such a loop as GCC does, with the
     leftover iterations in a loop of their own. *)
  let flags = if o.release && is_clang o then flags ^ " -mllvm -unroll-runtime-multi-exit=true" else flags in
  (* A function whose frame is larger than a page (a struct of 32 KB held by value, say, or one of
     its copies at -O0) touches the pages of its frame one by one, from the top, so that a stack that
     runs out faults on the page just past its end, where the runtime reports a stack overflow,
     instead of on an address the frame jumped to far below it, where the fault looks like any other
     and the program dies of the signal. GCC does this by default on most systems; clang does not. *)
  let flags = if takes_stack_probes o then flags ^ " -fstack-clash-protection" else flags in
  (* the runtime counts copies only when it is compiled to *)
  let flags = if o.profile then flags ^ " -DSTN_PROFILE_COPIES" else flags in
  let flags = if o.counters then flags ^ " -DSTN_COUNTERS" else flags in
  (* for the tests: a release build that still checks what the compiler took to be unique *)
  let flags = if Sys.getenv_opt "STN_CHECK_UNIQUE" <> None then flags ^ " -DSTN_CHECK_UNIQUE" else flags in
  let runtime = runtime_object o flags dir in
  let main =
    if not !native then cfile
    else begin
      (* what the flags above define for the C compiler, the reader of the native backend is told too *)
      let defines =
        (if o.profile then [ ("STN_PROFILE_COPIES", "1") ] else [])
        @ (if o.counters then [ ("STN_COUNTERS", "1") ] else [])
        @ (if Sys.getenv_opt "STN_CHECK_UNIQUE" <> None then [ ("STN_CHECK_UNIQUE", "1") ] else [])
        (* the checks of ranges left in on request (milestone 5): the flag its build gives the C compiler *)
        @ (if Sys.getenv_opt "STN_CHECK_RANGES" <> None then [ ("STN_CHECK_RANGES", "1") ] else [])
        in
      let obj =
        try Stn_native.Native.compile ~optimize:o.release ~header:Runtime_src.header ~defines ~file:"main.c" c
        with Stn_native.Native.Error m -> Printf.eprintf "error: %s\n" m; exit 1 in
      let ofile = Filename.concat dir "main.o" in
      write ofile obj;
      ofile
    end in
  let cmd =
    Printf.sprintf "%s -std=c11 %s -w -I%s -o %s %s %s -lm" (cc_cmd o) flags (Filename.quote dir) (Filename.quote exe)
      (Filename.quote main) (Filename.quote runtime)
  in
  let status = Sys.command cmd in
  List.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ()) [ "stn_runtime.h"; "stn_runtime.c"; "main.c"; "main.o" ];
  (try Unix.rmdir dir with _ -> ());
  if status <> 0 then begin
    Printf.eprintf "error: the C compiler failed (%s)\n" cmd;
    exit 1
  end

let run ?(args = []) o prog file =
  let dir = scratch_dir () in
  let exe = Filename.concat dir "a.out" in
  build o prog exe;
  let status = Sys.command (String.concat " " (List.map Filename.quote (exe :: args))) in
  (try Sys.remove exe; Unix.rmdir dir with _ -> ());
  status
