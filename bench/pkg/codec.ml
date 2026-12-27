(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* Speed and memory of Sha256, Gzip and Tar on about 16 MiB of text, random
   bytes and zeros, next to sha256sum, gzip and tar on the same data.

     bench.exe                the tables
     bench.exe mem OP FILE    run one operation and print the peak memory
                              of this process (used by the first form) *)

open Stnpkg

let mib = 1024 * 1024
let size = 16 * mib

let read path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let write path s =
  let oc = open_out_bin path in
  output_string oc s;
  close_out oc

let now = Unix.gettimeofday

(* The best of a few runs, in seconds. *)
let best ?(runs = 3) f =
  let b = ref infinity in
  for _ = 1 to runs do
    let t = now () in
    ignore (Sys.opaque_identity (f ()));
    let d = now () -. t in
    if d < !b then b := d
  done;
  !b

let q = Filename.quote

(* A shell command, timed the same way; None when it fails. *)
let best_cmd ?(runs = 3) cmd =
  let ok = ref true in
  let t = best ~runs (fun () -> if Sys.command (cmd ^ " 2>/dev/null") <> 0 then ok := false) in
  if !ok then Some t else None

(* Peak resident memory of this process, in KiB. *)
let peak_kib () =
  try
    let ic = open_in "/proc/self/status" in
    let rec go () =
      match input_line ic with
      | l when String.length l > 6 && String.sub l 0 6 = "VmHWM:" ->
        Scanf.sscanf (String.sub l 6 (String.length l - 6)) " %d" (fun v -> v)
      | _ -> go ()
      | exception End_of_file -> 0
    in
    let v = go () in
    close_in ic;
    v
  with Sys_error _ -> 0

(* ---- data ---- *)

(* Source text: the .ml and .mli files of the compiler's library directory,
   repeated in a different order each round up to the size wanted; made-up
   text when there are none. *)
let text_corpus n =
  let dir = "/usr/lib/ocaml" in
  let files =
    try
      Sys.readdir dir |> Array.to_list
      |> List.filter (fun f -> Filename.check_suffix f ".ml" || Filename.check_suffix f ".mli")
      |> List.sort compare
      |> List.map (fun f -> read (Filename.concat dir f))
      |> Array.of_list
    with Sys_error _ -> [||]
  in
  let b = Buffer.create (n + 65536) in
  if Array.length files > 20 then begin
    let k = Array.length files in
    let round = ref 0 in
    while Buffer.length b < n do
      (* a different stride each round changes which files are neighbours *)
      let step = 1 + (2 * !round) in
      for i = 0 to k - 1 do
        if Buffer.length b < n then Buffer.add_string b files.((i * step + !round) mod k)
      done;
      incr round
    done
  end else begin
    let rng = Random.State.make [| 7 |] in
    let words = [| "let"; "in"; "match"; "with"; "the"; "of"; "and"; "function"; "value"; "region"; "->"; "="; "\n  " |] in
    while Buffer.length b < n do
      Buffer.add_string b words.(Random.State.int rng (Array.length words));
      Buffer.add_char b ' ';
      if Random.State.int rng 20 = 0 then Buffer.add_string b (string_of_int (Random.State.bits rng))
    done
  end;
  Buffer.sub b 0 n

let random_corpus n =
  let rng = Random.State.make [| 11 |] in
  let b = Bytes.create n in
  let i = ref 0 in
  while !i + 3 <= n do
    let v = Random.State.bits rng in
    Bytes.unsafe_set b !i (Char.unsafe_chr (v land 255));
    Bytes.unsafe_set b (!i + 1) (Char.unsafe_chr ((v lsr 8) land 255));
    Bytes.unsafe_set b (!i + 2) (Char.unsafe_chr ((v lsr 16) land 255));
    i := !i + 3
  done;
  while !i < n do Bytes.set b !i 'r'; incr i done;
  Bytes.to_string b

(* ---- one operation in a child, for its peak memory ---- *)

let mem_child op file =
  let s = read file in
  let base = peak_kib () in
  let out =
    match op with
    | "read" -> 0
    | "sha256" -> String.length (Sha256.string s)
    | "compress1" -> String.length (Gzip.compress ~level:1 s)
    | "compress6" -> String.length (Gzip.compress ~level:6 s)
    | "compress9" -> String.length (Gzip.compress ~level:9 s)
    | "decompress" -> (
      match Gzip.decompress s with Ok r -> String.length r | Error m -> failwith m)
    | "unpack" -> (
      match Tar.unpack s with
      | Ok l -> List.fold_left (fun a e -> a + String.length e.Tar.data) 0 l
      | Error m -> failwith m)
    | "repack" -> (
      match Tar.unpack s with
      | Ok l -> (match Tar.pack l with Ok p -> String.length p | Error m -> failwith m)
      | Error m -> failwith m)
    | _ -> failwith "unknown operation"
  in
  Printf.printf "%d %d %d %d\n" (String.length s) out base (peak_kib ())

let mem_row tmp label op file =
  let cmd = Printf.sprintf "%s mem %s %s" (q Sys.executable_name) op (q (Filename.concat tmp file)) in
  let ic = Unix.open_process_in cmd in
  let line = try input_line ic with End_of_file -> "" in
  ignore (Unix.close_process_in ic);
  match Scanf.sscanf line "%d %d %d %d" (fun a b c d -> (a, b, c, d)) with
  | input, output, base, peak ->
    Printf.printf "  %-28s input %6.1f MiB  output %6.1f MiB  peak %6.1f MiB  (%.1f MiB above the input alone)\n"
      label
      (float input /. float mib) (float output /. float mib)
      (float peak /. 1024.) (float (peak - base) /. 1024.)
  | exception _ -> Printf.printf "  %-28s (failed)\n" label

(* ---- the tables ---- *)

let rate n t = float n /. float mib /. t
let opt_rate n = function Some t -> Printf.sprintf "%8.1f" (rate n t) | None -> "     n/a"

let () =
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "mem" then begin
    mem_child Sys.argv.(2) Sys.argv.(3);
    exit 0
  end;
  let tmp =
    let d = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "stncodec-bench-%d" (Unix.getpid ())) in
    Unix.mkdir d 0o700;
    d
  in
  let path f = Filename.concat tmp f in
  let data = [ ("text", text_corpus size); ("random", random_corpus size); ("zeros", String.make size '\000') ] in
  List.iter (fun (name, s) -> write (path name) s) data;
  Printf.printf "inputs: %d MiB each; times are the best of 3; MB/s means MiB of uncompressed data a second\n" (size / mib);
  Printf.printf "system tools are timed as whole commands reading a cached file\n\n";

  Printf.printf "SHA-256                      ours MB/s  sha256sum MB/s\n";
  List.iter
    (fun (name, s) ->
      let t = best (fun () -> Sha256.string s) in
      let tf = best (fun () -> Sha256.file (path name)) in
      let sys = best_cmd (Printf.sprintf "sha256sum %s > /dev/null" (q (path name))) in
      Printf.printf "  %-8s string %14.1f  %s\n  %-8s file   %14.1f\n" name (rate size t) (opt_rate size sys) "" (rate size tf))
    data;

  Printf.printf "\ngzip compress                ours MB/s   gzip MB/s    ours bytes    gzip bytes   ours/gzip\n";
  List.iter
    (fun (name, s) ->
      List.iter
        (fun level ->
          let z = Gzip.compress ~level s in
          let runs = if level = 9 then 1 else 3 in
          let t = best ~runs (fun () -> Gzip.compress ~level s) in
          let out = path (Printf.sprintf "%s.%d.gz" name level) in
          let sys = best_cmd ~runs (Printf.sprintf "gzip -%d -c %s > %s" level (q (path name)) (q out)) in
          let sys_size = try (Unix.stat out).Unix.st_size with Unix.Unix_error _ -> 0 in
          Printf.printf "  %-8s level %d %12.1f  %s  %12d  %12d  %9.4f\n" name level (rate size t)
            (opt_rate size sys) (String.length z) sys_size
            (if sys_size > 0 then float (String.length z) /. float sys_size else nan);
          if level = 6 then write (path (name ^ ".ours.gz")) z)
        [ 1; 6; 9 ])
    data;

  Printf.printf "\ngzip decompress              ours MB/s  gzip -d MB/s   (input made by)\n";
  List.iter
    (fun (name, s) ->
      List.iter
        (fun (who, file) ->
          if Sys.file_exists (path file) then begin
            let z = read (path file) in
            (match Gzip.decompress z with
             | Ok r when r = s -> ()
             | Ok _ -> Printf.printf "  %s: WRONG OUTPUT\n" file
             | Error m -> Printf.printf "  %s: %s\n" file m);
            let t = best (fun () -> Gzip.decompress z) in
            let sys = best_cmd (Printf.sprintf "gzip -dc %s > /dev/null" (q (path file))) in
            Printf.printf "  %-8s %20.1f  %s      %s\n" name (rate size t) (opt_rate size sys) who
          end)
        [ ("ours, level 6", name ^ ".ours.gz"); ("gzip -6", name ^ ".6.gz"); ("gzip -1", name ^ ".1.gz") ])
    data;

  (* tar: the text cut into files of mixed sizes *)
  let text = List.assoc "text" data in
  let entries =
    let acc = ref [] and off = ref 0 and i = ref 0 in
    while !off < size do
      let len = min (size - !off) (match !i mod 4 with 0 -> 700 | 1 -> 6000 | 2 -> 20000 | _ -> 90000) in
      acc :=
        { Tar.path = Printf.sprintf "src/d%02d/file%05d.ml" (!i mod 50) !i;
          data = String.sub text !off len; exec = !i mod 7 = 0 }
        :: !acc;
      off := !off + len;
      incr i
    done;
    List.rev !acc
  in
  let archive = match Tar.pack entries with Ok a -> a | Error m -> failwith m in
  write (path "ours.tar") archive;
  Printf.printf "\ntar (%d files, %.1f MiB of data)   ours MB/s   tar MB/s\n" (List.length entries) (float size /. float mib);
  let tp = best (fun () -> Tar.pack entries) in
  let tu = best (fun () -> Tar.unpack archive) in
  let tc = best (fun () -> Tar.is_canonical archive) in
  (* system tar works on files on disk, so it also pays for reading or
     creating them; ours works on strings in memory *)
  let sys_x =
    best_cmd ~runs:1 (Printf.sprintf "mkdir %s && tar -xf %s -C %s" (q (path "x")) (q (path "ours.tar")) (q (path "x")))
  in
  let sys_c = best_cmd (Printf.sprintf "tar --format=ustar -cf %s -C %s src" (q (path "sys.tar")) (q (path "x"))) in
  Printf.printf "  pack   %28.1f  %s\n" (rate size tp) (opt_rate size sys_c);
  Printf.printf "  unpack %28.1f  %s\n" (rate size tu) (opt_rate size sys_x);
  Printf.printf "  is_canonical %22.1f\n" (rate size tc);
  (if Sys.file_exists (path "sys.tar") then
     let s = read (path "sys.tar") in
     let t = best (fun () -> Tar.unpack s) in
     Printf.printf "  unpack of system tar's archive %4.1f\n" (rate size t));

  Printf.printf "\npeak memory (resident, whole process, the input string included)\n";
  mem_row tmp "read the input only" "read" "text";
  mem_row tmp "sha256, text" "sha256" "text";
  mem_row tmp "compress level 1, text" "compress1" "text";
  mem_row tmp "compress level 6, text" "compress6" "text";
  mem_row tmp "compress level 9, text" "compress9" "text";
  mem_row tmp "compress level 6, random" "compress6" "random";
  mem_row tmp "compress level 6, zeros" "compress6" "zeros";
  mem_row tmp "decompress, text" "decompress" "text.ours.gz";
  mem_row tmp "decompress, random" "decompress" "random.ours.gz";
  mem_row tmp "decompress, zeros" "decompress" "zeros.ours.gz";
  mem_row tmp "tar unpack" "unpack" "ours.tar";
  mem_row tmp "tar unpack and pack" "repack" "ours.tar";
  ignore (Sys.command (Printf.sprintf "rm -rf %s" (q tmp)))
