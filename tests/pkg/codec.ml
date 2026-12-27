(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* Tests for Sha256, Gzip and Tar.  System tools (sha256sum, gzip, tar) are
   run in a temporary directory to check each side against the other. *)

open Stnpkg

let passed = ref 0
let failed = ref 0

let check name ok =
  if ok then incr passed
  else begin
    incr failed;
    Printf.printf "FAIL: %s\n%!" name
  end

(* Run [f]; an exception is a failure of its own. *)
let guard name f =
  match f () with
  | v -> Some v
  | exception e ->
    incr failed;
    Printf.printf "FAIL: %s: exception %s\n%!" name (Printexc.to_string e);
    None

let check_f name f = match guard name f with Some ok -> check name ok | None -> ()

(* ---- helpers ---- *)

let tmp =
  let d =
    Filename.concat (Filename.get_temp_dir_name ())
      (Printf.sprintf "stncodec-test-%d-%d" (Unix.getpid ()) (int_of_float (Unix.time ())))
  in
  Unix.mkdir d 0o700;
  d

let ( // ) = Filename.concat
let q = Filename.quote

let sh fmt =
  Printf.ksprintf
    (fun cmd -> Sys.command (Printf.sprintf "cd %s && { %s ; } 2>/dev/null" (q tmp) cmd) = 0)
    fmt

let read path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let write path s =
  let oc = open_out_bin path in
  output_string oc s;
  close_out oc

let rng = Random.State.make [| 20261227 |]
let rint n = Random.State.int rng n

let random_bytes n = String.init n (fun _ -> Char.chr (rint 256))

let words =
  [| "the"; "of"; "and"; "let"; "in"; "match"; "with"; "function"; "module";
     "type"; "region"; "struct"; "value"; "return"; "while"; "begin"; "end";
     "package"; "archive"; "compress"; "window"; "distance"; "literal";
     "length"; "table"; "buffer"; "string"; "error"; "result"; "starnite";
     "x"; "y"; "i"; "n"; "0"; "1"; "42"; "->"; "="; "("; ")"; ";"; "\n";
     "\n  "; ", "; ". " |]

(* Text with the statistics of prose or source: short repeats, a skewed
   alphabet, an odd rare word. *)
let text n =
  let b = Buffer.create (n + 16) in
  while Buffer.length b < n do
    if rint 50 = 0 then Buffer.add_string b (string_of_int (rint 1000000))
    else Buffer.add_string b words.(rint (Array.length words));
    Buffer.add_char b ' '
  done;
  Buffer.sub b 0 n

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let is_error = function Error _ -> true | Ok _ -> false

(* An Error that is the catch-all for a missed bounds check is a bug even
   though no exception escaped. *)
let internal = function Error m -> contains m "internal error" | Ok _ -> false

(* ======================================================================== *)
(* SHA-256                                                                  *)
(* ======================================================================== *)

let test_sha256 () =
  let v name input want = check ("sha256 " ^ name) (Sha256.string input = want) in
  v "empty" "" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
  v "abc" "abc" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
  v "448 bits" "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
  v "896 bits"
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1";
  v "million a" (String.make 1000000 'a')
    "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";
  (* the same million fed in uneven pieces *)
  let ctx = Sha256.init () in
  let left = ref 1000000 in
  while !left > 0 do
    let n = min !left (1 + rint 300) in
    Sha256.feed ctx (String.make n 'a');
    left := !left - n
  done;
  check "sha256 million a in pieces"
    (Sha256.finish ctx = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
  (* every split point of a 200-byte message *)
  let msg = random_bytes 200 in
  let whole = Sha256.string msg in
  let ok = ref true in
  for k = 0 to 200 do
    let ctx = Sha256.init () in
    Sha256.feed ctx (String.sub msg 0 k);
    Sha256.feed ctx (String.sub msg k (200 - k));
    if Sha256.finish ctx <> whole then ok := false;
    (* and through feed_sub, out of the middle of a larger buffer *)
    let ctx = Sha256.init () in
    let b = Bytes.of_string ("##" ^ msg ^ "##") in
    Sha256.feed_sub ctx b 2 k;
    Sha256.feed_sub ctx b (2 + k) (200 - k);
    if Sha256.finish ctx <> whole then ok := false
  done;
  check "sha256 split at every point" !ok;
  let ok = ref true in
  for k = 0 to 200 do
    (* byte at a time up to k, then the rest *)
    let ctx = Sha256.init () in
    for i = 0 to k - 1 do Sha256.feed ctx (String.make 1 msg.[i]) done;
    Sha256.feed ctx (String.sub msg k (200 - k));
    if Sha256.finish ctx <> whole then ok := false
  done;
  check "sha256 byte at a time" !ok;
  check "sha256 finish can be repeated and fed after"
    (let ctx = Sha256.init () in
     Sha256.feed ctx "ab";
     let a = Sha256.finish ctx in
     let b = Sha256.finish ctx in
     Sha256.feed ctx "c";
     a = b && a = Sha256.string "ab" && Sha256.finish ctx = Sha256.string "abc");
  check "sha256 feed_sub rejects a bad range"
    (List.for_all
       (fun (off, len) ->
         match Sha256.feed_sub (Sha256.init ()) (Bytes.create 10) off len with
         | () -> false
         | exception Invalid_argument _ -> true)
       [ (-1, 1); (0, 11); (5, 6); (11, 0); (0, -1); (max_int, 2) ]);
  check "sha256 file raises Sys_error"
    (match Sha256.file (tmp // "no-such-file") with
     | _ -> false
     | exception Sys_error _ -> true);
  (* agreement with sha256sum around the block boundaries *)
  let lens =
    [ 0; 1; 55; 56; 57; 63; 64; 65; 119; 120; 121; 127; 128; 129; 1000; 65535;
      65536; 65537; 200003 ]
  in
  List.iter (fun n -> write (tmp // Printf.sprintf "sha%d" n) (random_bytes n)) lens;
  let files = String.concat " " (List.map (Printf.sprintf "sha%d") lens) in
  if not (sh "sha256sum %s > sha.out" files) then check "sha256sum runs" false
  else begin
    let lines = String.split_on_char '\n' (read (tmp // "sha.out")) in
    List.iter
      (fun n ->
        let name = Printf.sprintf "sha%d" n in
        let want =
          List.find_map
            (fun l ->
              if String.length l > 66 && String.sub l 66 (String.length l - 66) = name then
                Some (String.sub l 0 64)
              else None)
            lines
        in
        check_f ("sha256 file vs sha256sum, " ^ name) (fun () ->
            want = Some (Sha256.file (tmp // name)));
        check ("sha256 string vs sha256sum, " ^ name)
          (want = Some (Sha256.string (read (tmp // name)))))
      lens
  end

(* ======================================================================== *)
(* gzip                                                                     *)
(* ======================================================================== *)

(* A bit writer for hand-made deflate streams. *)
type bw = { b : Buffer.t; mutable acc : int; mutable nb : int }

let bw () = { b = Buffer.create 64; acc = 0; nb = 0 }

(* [n] bits of [v], lowest first: header fields and extra bits *)
let bits w v n =
  w.acc <- w.acc lor (v lsl w.nb);
  w.nb <- w.nb + n;
  while w.nb >= 8 do
    Buffer.add_char w.b (Char.chr (w.acc land 255));
    w.acc <- w.acc lsr 8;
    w.nb <- w.nb - 8
  done

(* a Huffman code, highest bit first *)
let huff w code len = for i = len - 1 downto 0 do bits w ((code lsr i) land 1) 1 done

let bw_contents w =
  if w.nb > 0 then bits w 0 (8 - w.nb);
  Buffer.contents w.b

let le32 v = String.init 4 (fun i -> Char.chr ((v lsr (8 * i)) land 255))
let gz_header = "\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\xff"

(* Wrap deflate data as a gzip member that claims to hold [expect]. *)
let gz deflate expect =
  gz_header ^ deflate ^ le32 (Gzip.crc32 expect) ^ le32 (String.length expect)

(* the fixed code of block type 1 *)
let fixed_lit w s =
  if s < 144 then huff w (0x30 + s) 8
  else if s < 256 then huff w (0x190 + s - 144) 9
  else if s < 280 then huff w (s - 256) 7
  else huff w (0xC0 + s - 280) 8

let levels = [ 1; 2; 3; 4; 5; 6; 7; 8; 9 ]

let round_trip name s =
  List.iter
    (fun level ->
      check_f (Printf.sprintf "gzip round trip, %s, level %d" name level) (fun () ->
          Gzip.decompress (Gzip.compress ~level s) = Ok s))
    levels

let test_gzip () =
  check "crc32 empty" (Gzip.crc32 "" = 0);
  check "crc32 check value" (Gzip.crc32 "123456789" = 0xCBF43926);
  check "crc32 a" (Gzip.crc32 "a" = 0xE8B7BE43);
  check "crc32 long"
    (let s = random_bytes 100003 in
     (* bit by bit, as the definition has it *)
     let c = ref 0xFFFFFFFF in
     String.iter
       (fun ch ->
         c := !c lxor Char.code ch;
         for _ = 0 to 7 do
           c := if !c land 1 <> 0 then (!c lsr 1) lxor 0xEDB88320 else !c lsr 1
         done)
       s;
     Gzip.crc32 s = !c lxor 0xFFFFFFFF);
  let t20k = text 20000 in
  let runs =
    let b = Buffer.create 70000 in
    while Buffer.length b < 70000 do
      Buffer.add_string b (String.make (1 + rint 700) (Char.chr (rint 4)))
    done;
    Buffer.contents b
  in
  let period =
    (* repeats at distances up to and beyond the window *)
    let unit = random_bytes 32768 in
    unit ^ unit ^ String.sub unit 0 1000 ^ random_bytes 100 ^ unit
  in
  let inputs =
    [ ("empty", ""); ("one byte", "x"); ("two bytes", "xy"); ("text", t20k);
      ("random", random_bytes 10000); ("zeros", String.make 100000 '\000');
      ("runs", runs); ("period", period); ("abab", String.init 5000 (fun i -> "ab".[i land 1]));
      ("all bytes", String.init 512 (fun i -> Char.chr (i land 255))) ]
    @ List.concat_map
        (fun n ->
          [ (Printf.sprintf "random %d" n, random_bytes n);
            (Printf.sprintf "text %d" n, text n);
            (Printf.sprintf "zeros %d" n, String.make n 'z') ])
        [ 32767; 32768; 32769; 65534; 65535; 65536; 65537; 131072 ]
  in
  List.iter (fun (name, s) -> round_trip name s) inputs;
  let big = text (5 * 1024 * 1024) in
  round_trip "5 MiB text" big;
  (* a 258-byte match that ends exactly at the end, and other tails *)
  List.iter
    (fun n -> round_trip (Printf.sprintf "tail %d" n) (String.make n 'q' ^ "end" ^ String.make n 'q'))
    [ 1; 2; 3; 4; 257; 258; 259; 260 ];
  (* many small inputs of every length *)
  check_f "gzip round trip, all lengths 0..600" (fun () ->
      let ok = ref true in
      for n = 0 to 600 do
        let s = if n land 1 = 0 then text n else String.sub runs (rint 1000) n in
        let level = 1 + (n mod 9) in
        if Gzip.decompress (Gzip.compress ~level s) <> Ok s then ok := false
      done;
      !ok);
  (* header and determinism *)
  let z = Gzip.compress t20k in
  check "gzip header" (String.sub z 0 10 = gz_header);
  check "gzip deterministic"
    (List.for_all (fun level -> Gzip.compress ~level big = Gzip.compress ~level big) [ 1; 6 ]
     && Gzip.compress t20k = z);
  check "gzip default level is 6" (z = Gzip.compress ~level:6 t20k);
  check "gzip level is clamped"
    (Gzip.compress ~level:0 t20k = Gzip.compress ~level:1 t20k
     && Gzip.compress ~level:99 t20k = Gzip.compress ~level:9 t20k);
  check "gzip compresses text" (String.length z < String.length t20k / 2);
  check "gzip level 9 no larger than level 1"
    (String.length (Gzip.compress ~level:9 big) <= String.length (Gzip.compress ~level:1 big));
  check "gzip stores random data"
    (let r = random_bytes 200000 in
     String.length (Gzip.compress r) < 200000 + 100);
  (* our output through system gzip *)
  let n = ref 0 in
  let ours = ref [] in
  List.iter
    (fun (name, s) ->
      List.iter
        (fun level ->
          incr n;
          let f = Printf.sprintf "o%d.gz" !n in
          write (tmp // f) (Gzip.compress ~level s);
          ours := (f, name, level, s) :: !ours)
        levels)
    (("5 MiB text", big) :: inputs);
  ignore (sh "for f in o*.gz; do gzip -dc $f > $f.out || echo bad > $f.bad; done");
  List.iter
    (fun (f, name, level, s) ->
      check_f (Printf.sprintf "system gzip reads ours, %s, level %d" name level) (fun () ->
          (not (Sys.file_exists (tmp // (f ^ ".bad")))) && read (tmp // (f ^ ".out")) = s))
    !ours;
  (* system gzip output through ours *)
  let n = ref 0 in
  List.iter
    (fun (name, s) ->
      incr n;
      let f = Printf.sprintf "s%d" !n in
      write (tmp // f) s;
      List.iter
        (fun level ->
          if sh "gzip -%d -c %s > %s.%d.gz" level f f level then
            check_f (Printf.sprintf "ours reads system gzip -%d, %s" level name) (fun () ->
                Gzip.decompress (read (tmp // Printf.sprintf "%s.%d.gz" f level)) = Ok s)
          else check (Printf.sprintf "system gzip -%d runs, %s" level name) false)
        [ 1; 6; 9 ])
    (("5 MiB text", big) :: inputs);
  (* optional header fields *)
  let body = String.sub z 10 (String.length z - 10) in
  let hdr flags rest = "\x1f\x8b\x08" ^ String.make 1 (Char.chr flags) ^ "\x00\x00\x00\x00\x00\x03" ^ rest in
  let extra = "\x05\x00abcde" and name = "file.txt\000" and comment = "a comment\000" in
  let with_crc h = h ^ String.sub (le32 (Gzip.crc32 h)) 0 2 in
  check "gzip FEXTRA" (Gzip.decompress (hdr 4 extra ^ body) = Ok t20k);
  check "gzip FNAME" (Gzip.decompress (hdr 8 name ^ body) = Ok t20k);
  check "gzip FCOMMENT" (Gzip.decompress (hdr 16 comment ^ body) = Ok t20k);
  check "gzip FTEXT" (Gzip.decompress (hdr 1 "" ^ body) = Ok t20k);
  check "gzip FHCRC" (Gzip.decompress (with_crc (hdr 2 "") ^ body) = Ok t20k);
  check "gzip all header fields"
    (Gzip.decompress (with_crc (hdr 31 (extra ^ name ^ comment)) ^ body) = Ok t20k);
  check "gzip bad FHCRC" (is_error (Gzip.decompress (hdr 2 "" ^ "\x00\x00" ^ body)));
  check "gzip reserved flag" (is_error (Gzip.decompress (hdr 0x20 "" ^ body)));
  check "gzip FNAME without end" (is_error (Gzip.decompress (hdr 8 "abc")));
  check "gzip FEXTRA longer than input" (is_error (Gzip.decompress (hdr 4 "\xff\xff" ^ body)));
  check "gzip wrong magic" (is_error (Gzip.decompress ("\x1f\x8c" ^ String.sub z 2 (String.length z - 2))));
  check "gzip wrong method" (is_error (Gzip.decompress ("\x1f\x8b\x07" ^ String.sub z 3 (String.length z - 3))));
  check "gzip empty input" (is_error (Gzip.decompress ""));
  check "gzip trailing byte" (is_error (Gzip.decompress (z ^ "\000")));
  check "gzip two members" (is_error (Gzip.decompress (z ^ z)));
  check "gzip wrong ISIZE"
    (is_error (Gzip.decompress (String.sub z 0 (String.length z - 4) ^ le32 19999)));
  check "gzip wrong CRC"
    (is_error
       (Gzip.decompress
          (String.sub z 0 (String.length z - 8) ^ le32 12345 ^ le32 20000)));
  (* max_size *)
  check "gzip max_size exact" (Gzip.decompress ~max_size:20000 z = Ok t20k);
  check "gzip max_size too small" (is_error (Gzip.decompress ~max_size:19999 z));
  check "gzip max_size 0" (is_error (Gzip.decompress ~max_size:0 z));
  check "gzip max_size negative" (is_error (Gzip.decompress ~max_size:(-5) z));
  check "gzip empty member within max_size 0"
    (Gzip.decompress ~max_size:0 (Gzip.compress "") = Ok "");
  check "gzip max_size above 4 GiB" (Gzip.decompress ~max_size:(1 lsl 40) z = Ok t20k);
  (* corruption: an Error, or the right bytes when the damage does not matter *)
  let damaged name s =
    match guard name (fun () -> Gzip.decompress s) with
    | None -> ()
    | Some r ->
      if internal r then check (name ^ ": internal error") false
      else check name (match r with Error _ -> true | Ok d -> d = t20k)
  in
  let flip s i mask =
    let b = Bytes.of_string s in
    Bytes.set b i (Char.chr (Char.code s.[i] lxor mask));
    Bytes.to_string b
  in
  List.iter
    (fun (lname, zz) ->
      for i = 0 to min 299 (String.length zz - 1) do
        List.iter
          (fun mask -> damaged (Printf.sprintf "gzip %s flip byte %d mask %02x" lname i mask) (flip zz i mask))
          [ 0xFF; 0x01; 0x10; 0x80 ]
      done;
      for _ = 1 to 200 do
        let i = 300 + rint (String.length zz - 300) in
        damaged (Printf.sprintf "gzip %s flip byte %d" lname i) (flip zz i (1 lsl rint 8))
      done;
      let cut name n =
        match guard name (fun () -> Gzip.decompress (String.sub zz 0 n)) with
        | None -> ()
        | Some r -> check name (is_error r && not (internal r))
      in
      for n = 0 to 300 do cut (Printf.sprintf "gzip %s cut at %d" lname n) n done;
      for _ = 1 to 200 do
        let n = rint (String.length zz) in
        cut (Printf.sprintf "gzip %s cut at %d" lname n) n
      done)
    [ ("level 6", z); ("level 1", Gzip.compress ~level:1 t20k) ];
  (* hand-made streams *)
  let dec d expect = Gzip.decompress (gz d expect) in
  let w = bw () in
  bits w 1 1; bits w 3 2;
  check "inflate block type 3" (is_error (dec (bw_contents w) ""));
  (* stored *)
  check "inflate stored block" (dec "\x01\x03\x00\xfc\xffabc" "abc" = Ok "abc");
  check "inflate stored block, bad complement" (is_error (dec "\x01\x03\x00\xfc\xfeabc" "abc"));
  check "inflate stored block, cut" (is_error (dec "\x01\x03\x00\xfc\xffab" "abc"));
  check "inflate two stored blocks"
    (dec "\x00\x02\x00\xfd\xffab\x01\x01\x00\xfe\xffc" "abc" = Ok "abc");
  (* fixed: literal, match, end *)
  let fixed syms =
    let w = bw () in
    bits w 1 1; bits w 1 2;
    List.iter (fun f -> f w) syms;
    bw_contents w
  in
  let lit c w = fixed_lit w (Char.code c) in
  let eob w = fixed_lit w 256 in
  (* a match of length 3..10 (symbols 257..264 have no extra bits) at a
     distance 1..4 (distance codes 0..3 have none either) *)
  let mat len dist w = fixed_lit w (254 + len); huff w (dist - 1) 5 in
  check "inflate fixed block" (dec (fixed [ lit 'a'; lit 'b'; mat 4 2; eob ]) "ababab" = Ok "ababab");
  check "inflate overlapping match" (dec (fixed [ lit 'a'; mat 10 1; eob ]) (String.make 11 'a') = Ok (String.make 11 'a'));
  check "inflate distance before start" (is_error (dec (fixed [ lit 'a'; mat 3 2; eob ]) "aaaa"));
  check "inflate match with no output yet" (is_error (dec (fixed [ mat 3 1; eob ]) "aaa"));
  check "inflate distance code 30" (is_error (dec (fixed [ lit 'a'; (fun w -> fixed_lit w 257; huff w 30 5); eob ]) "aaaa"));
  check "inflate distance code 31" (is_error (dec (fixed [ lit 'a'; (fun w -> fixed_lit w 257; huff w 31 5); eob ]) "aaaa"));
  check "inflate length code 286" (is_error (dec (fixed [ lit 'a'; (fun w -> fixed_lit w 286; huff w 0 5); eob ]) "aaaa"));
  check "inflate length code 287" (is_error (dec (fixed [ lit 'a'; (fun w -> fixed_lit w 287; huff w 0 5); eob ]) "aaaa"));
  check "inflate no end of block" (is_error (dec (fixed [ lit 'a' ]) "a"));
  check "inflate length 258"
    (let w = bw () in
     bits w 1 1; bits w 1 2;
     fixed_lit w 0x41; fixed_lit w 285; huff w 0 5; fixed_lit w 256;
     dec (bw_contents w) (String.make 259 'A') = Ok (String.make 259 'A'));
  (* dynamic blocks: [cl] are the code length code lengths in the order they
     are sent, [body] writes the rest *)
  let dynamic ?(hlit = 257) ?(hdist = 1) cl body =
    let w = bw () in
    bits w 1 1; bits w 2 2;
    bits w (hlit - 257) 5; bits w (hdist - 1) 5; bits w (List.length cl - 4) 4;
    List.iter (fun l -> bits w l 3) cl;
    body w;
    bw_contents w
  in
  (* Code length code: symbols 18, 1 and 2 with lengths 1, 2, 2 (sent order
     is 16 17 18 0 8 7 9 6 10 5 11 4 12 3 13 2 14 1 15), so the codes are
     18 -> 0, 1 -> 10, 2 -> 11. *)
  let cl_ok = [ 0; 0; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 2; 0; 2 ] in
  let z18 w n = huff w 0 1; bits w (n - 11) 7 in
  let l1 w = huff w 2 2 and l2 w = huff w 3 2 in
  (* literal 'a' (97) and end of block (256) with one bit each; one
     distance code of one bit *)
  let good =
    dynamic cl_ok (fun w ->
        z18 w 97; l1 w; z18 w 138; z18 w 20; l1 w;  (* 97 zeros, 'a', 158 zeros, 256 *)
        l1 w;                                       (* the one distance code *)
        huff w 0 1; huff w 0 1; huff w 1 1)         (* a a end *)
  in
  check "inflate dynamic block, single distance code" (dec good "aa" = Ok "aa");
  write (tmp // "dyn.gz") (gz good "aa");
  check "system gzip agrees on the single distance code"
    (sh "gzip -dc dyn.gz > dyn.out" && read (tmp // "dyn.out") = "aa");
  let bad name d = check ("inflate " ^ name) (is_error (dec d "aa")) in
  bad "over-subscribed code length code" (dynamic [ 1; 1; 1; 1 ] (fun _ -> ()));
  bad "incomplete code length code" (dynamic [ 0; 0; 2; 0 ] (fun w -> bits w 0 30));
  bad "empty code length code" (dynamic [ 0; 0; 0; 0 ] (fun w -> bits w 0 30));
  bad "over-subscribed literal code"
    (dynamic cl_ok (fun w -> z18 w 97; l1 w; l1 w; l1 w; z18 w 138; z18 w 18; l1 w; l1 w; bits w 0 30));
  bad "incomplete literal code"
    (dynamic cl_ok (fun w -> z18 w 97; l2 w; z18 w 138; z18 w 20; l1 w; l1 w; bits w 0 30));
  bad "no end-of-block code"
    (dynamic cl_ok (fun w -> z18 w 97; l1 w; l1 w; z18 w 138; z18 w 19; l1 w; bits w 0 30));
  bad "over-subscribed distance code"
    (dynamic ~hdist:3 cl_ok (fun w -> z18 w 97; l1 w; z18 w 138; z18 w 20; l1 w; l1 w; l1 w; l1 w; bits w 0 30));
  bad "incomplete distance code"
    (dynamic ~hdist:3 cl_ok (fun w -> z18 w 97; l1 w; z18 w 138; z18 w 20; l1 w; l2 w; l2 w; l2 w; bits w 0 30));
  bad "too many code lengths"
    (dynamic cl_ok (fun w -> z18 w 138; z18 w 138; bits w 0 30));
  bad "repeat with nothing before it"
    (dynamic [ 1; 0; 1; 0 ] (fun w -> huff w 0 1; bits w 0 2; bits w 0 30));
  bad "too many literal codes" (dynamic ~hlit:287 cl_ok (fun w -> bits w 0 60));
  bad "too many distance codes" (dynamic ~hdist:31 cl_ok (fun w -> bits w 0 60));
  bad "distance used with no distance code"
    (* literal 'a', length 257 and end of block: lengths 2, 2, 1 *)
    (dynamic ~hlit:258 cl_ok (fun w ->
         z18 w 97; l2 w; z18 w 138; z18 w 20; l1 w; l2 w;
         z18 w 11 |> ignore;
         bits w 0 30));
  (* a gzip bomb: one literal zero, then 258-byte matches at distance 1
     until a little over 1 GiB *)
  let bomb =
    let w = bw () in
    bits w 1 1; bits w 1 2;
    fixed_lit w 0;
    (* length 258 is 11000101, distance 1 is 00000: 13 bits, sent reversed *)
    let pat = ref 0 in
    List.iteri (fun i b -> if b = '1' then pat := !pat lor (1 lsl i)) [ '1'; '1'; '0'; '0'; '0'; '1'; '0'; '1' ];
    for _ = 1 to 4161791 do bits w !pat 13 done;
    fixed_lit w 256;
    bw_contents w
  in
  let bomb_size = 1 + (258 * 4161791) in
  let quick name f =
    let heap0 = (Gc.quick_stat ()).Gc.top_heap_words in
    let t0 = Unix.gettimeofday () in
    match guard name f with
    | None -> ()
    | Some r ->
      let dt = Unix.gettimeofday () -. t0 in
      let grown = ((Gc.quick_stat ()).Gc.top_heap_words - heap0) * 8 in
      check (name ^ ": refused") (is_error r && not (internal r));
      check (Printf.sprintf "%s: quick (%.2f s)" name dt) (dt < 2.0);
      check (Printf.sprintf "%s: small (%d MiB)" name (grown lsr 20)) (grown < 64 lsl 20)
  in
  let member isize = gz_header ^ bomb ^ le32 0 ^ le32 isize in
  quick "gzip bomb, honest size" (fun () -> Gzip.decompress (member bomb_size));
  quick "gzip bomb, size field says 1000" (fun () -> Gzip.decompress (member 1000));
  quick "gzip bomb, size field says 0" (fun () -> Gzip.decompress (member 0));
  quick "gzip bomb, size field says 8 MiB" (fun () -> Gzip.decompress (member (8 lsl 20)));
  quick "gzip bomb, max_size 1 MiB" (fun () -> Gzip.decompress ~max_size:(1 lsl 20) (member (1 lsl 20)));
  (* the same stream cut to a size that is allowed does decode *)
  check_f "gzip many long matches decode" (fun () ->
      let w = bw () in
      bits w 1 1; bits w 1 2;
      fixed_lit w 0;
      for _ = 1 to 4000 do fixed_lit w 285; huff w 0 5 done;
      fixed_lit w 256;
      let want = String.make (1 + (258 * 4000)) '\000' in
      Gzip.decompress (gz (bw_contents w) want) = Ok want)

(* ======================================================================== *)
(* tar                                                                      *)
(* ======================================================================== *)

let e ?(exec = false) path data = { Tar.path; data; exec }

(* A header written by the test itself, to make archives [pack] would not. *)
let raw_header ?(typ = '0') ?(mode = "0000644\000") ?(prefix = "") ?(magic = "ustar\00000")
    ?(link = "") name size =
  let b = Bytes.make 512 '\000' in
  Bytes.blit_string name 0 b 0 (String.length name);
  Bytes.blit_string mode 0 b 100 (String.length mode);
  Bytes.blit_string "0000000\000" 0 b 108 8;
  Bytes.blit_string "0000000\000" 0 b 116 8;
  Bytes.blit_string (Printf.sprintf "%011o\000" size) 0 b 124 12;
  Bytes.blit_string "00000000000\000" 0 b 136 12;
  Bytes.blit_string "        " 0 b 148 8;
  Bytes.set b 156 typ;
  Bytes.blit_string link 0 b 157 (String.length link);
  Bytes.blit_string magic 0 b 257 (String.length magic);
  Bytes.blit_string prefix 0 b 345 (String.length prefix);
  let sum = ref 0 in
  Bytes.iter (fun c -> sum := !sum + Char.code c) b;
  Bytes.blit_string (Printf.sprintf "%06o\000 " !sum) 0 b 148 8;
  Bytes.to_string b

let padded data = data ^ String.make ((512 - (String.length data land 511)) land 511) '\000'
let file_entry ?typ ?mode ?prefix ?magic name data =
  raw_header ?typ ?mode ?prefix ?magic name (String.length data) ^ padded data
let end_marker = String.make 1024 '\000'

let unpack_err name s =
  match guard name (fun () -> Tar.unpack s) with
  | None -> ()
  | Some r -> check name (is_error r && not (internal r))

let test_tar () =
  let unsafe =
    [ "../x"; "/abs"; "a//b"; "a/./b"; "a\\b"; ""; "a/"; "a\000b"; "."; "..";
      "a/.."; "a/../b"; "./a"; "a:b"; "C:"; "a /b"; "a "; "a."; "a./b"; "a\nb";
      "a\x7fb"; "a\x1fb"; "/"; "//"; String.make 4097 'a'; "a/" ^ String.make 4095 'b' ]
  in
  let safe =
    [ "a"; "a/b"; ".hidden"; "a.b/c-d_e"; "a b/c d"; "..a"; "a..b"; "\xc3\xa9t\xc3\xa9";
      "a/b/c/d/e/f"; String.make 4096 'a'; "~"; "-rf"; "a*b?"; "\xff\xfe" ]
  in
  List.iter (fun p -> check (Printf.sprintf "safe_path refuses %S" p) (not (Tar.safe_path p))) unsafe;
  List.iter (fun p -> check (Printf.sprintf "safe_path accepts %S" (if String.length p > 40 then "(long)" else p)) (Tar.safe_path p)) safe;
  (* round trip *)
  let entries =
    [ e "b/two.bin" (random_bytes 513); e "a.txt" "hello\n"; e ~exec:true "run.sh" "#!/bin/sh\necho hi\n";
      e "empty" ""; e "b/one" (String.make 512 'x'); e "b/c/d/deep.txt" (text 5000);
      e "511" (String.make 511 'y'); e ".hidden" "h"; e "with space/and more" "s" ]
  in
  let sorted = List.sort (fun a b -> String.compare a.Tar.path b.Tar.path) entries in
  let ar = match Tar.pack entries with Ok a -> a | Error m -> check ("tar pack: " ^ m) false; "" in
  check "tar pack sorts and unpack returns the same" (Tar.unpack ar = Ok sorted);
  check "tar pack ignores input order" (Tar.pack (List.rev entries) = Ok ar && Tar.pack sorted = Ok ar);
  check "tar size is a multiple of 512" (String.length ar land 511 = 0);
  check "tar ends with exactly two zero blocks"
    (String.sub ar (String.length ar - 1024) 1024 = end_marker
     && ar.[String.length ar - 1025 - 511] <> '\000');
  check "tar is_canonical for ours" (Tar.is_canonical ar);
  check "tar empty archive" (Tar.pack [] = Ok end_marker && Tar.unpack end_marker = Ok [] && Tar.is_canonical end_marker);
  check "tar is_canonical: extra padding" (not (Tar.is_canonical (ar ^ String.make 512 '\000')));
  check "tar unpack accepts extra padding" (Tar.unpack (ar ^ String.make 9216 '\000') = Ok sorted);
  check "tar is_canonical: garbage" (not (Tar.is_canonical "garbage") && not (Tar.is_canonical ""));
  (* our archive through system tar *)
  write (tmp // "ours.tar") ar;
  check "system tar lists ours"
    (sh "tar -tf ours.tar > ours.list"
     && read (tmp // "ours.list") = String.concat "" (List.map (fun x -> x.Tar.path ^ "\n") sorted));
  if sh "mkdir ours.x && tar -xpf ours.tar -C ours.x" then
    List.iter
      (fun x ->
        check_f (Printf.sprintf "system tar extracts %S" x.Tar.path) (fun () ->
            let f = tmp // "ours.x" // x.Tar.path in
            read f = x.Tar.data && (Unix.stat f).Unix.st_perm = (if x.Tar.exec then 0o755 else 0o644)))
      sorted
  else check "system tar extracts ours" false;
  (* system tar archives through ours *)
  let tree_ok =
    sh "mkdir -p tree/sub/deep tree/emptydir && printf 'hello' > tree/a.txt && printf '#!/bin/sh\\n' > tree/run.sh && chmod 755 tree/run.sh && chmod 644 tree/a.txt && head -c 3000 /dev/urandom > tree/sub/b.bin && : > tree/sub/deep/c && chmod 644 tree/sub/b.bin tree/sub/deep/c"
  in
  check "test tree made" tree_ok;
  let want =
    [ e "a.txt" "hello"; e ~exec:true "run.sh" "#!/bin/sh\n";
      e "sub/b.bin" (try read (tmp // "tree/sub/b.bin") with _ -> ""); e "sub/deep/c" "" ]
  in
  List.iter
    (fun fmt ->
      let f = Printf.sprintf "sys-%s.tar" fmt in
      if sh "tar --format=%s -cf %s -C tree a.txt run.sh sub emptydir" fmt f then begin
        let s = read (tmp // f) in
        check_f (Printf.sprintf "ours reads system tar (%s) with directories" fmt) (fun () -> Tar.unpack s = Ok want);
        check_f (Printf.sprintf "is_canonical false for system tar (%s)" fmt) (fun () -> not (Tar.is_canonical s));
        (* re-packing what was read is canonical *)
        check_f (Printf.sprintf "repacked system tar (%s) is canonical" fmt) (fun () ->
            match Tar.pack want with Ok p -> Tar.is_canonical p && Tar.unpack p = Ok want | Error _ -> false)
      end else check (Printf.sprintf "system tar --format=%s runs" fmt) false)
    [ "ustar"; "gnu"; "v7"; "oldgnu" ];
  (* names that start with ./ are not safe paths *)
  if sh "tar --format=ustar -cf dot.tar -C tree ." then unpack_err "tar refuses ./ names" (read (tmp // "dot.tar"))
  else check "system tar runs" false;
  (* links, fifos and extension headers from system tar *)
  let refused name cmd file word =
    if sh "%s" cmd then begin
      match guard name (fun () -> Tar.unpack (read (tmp // file))) with
      | Some (Error m) -> check (Printf.sprintf "%s (%s)" name m) (contains m word && not (contains m "internal"))
      | Some (Ok _) -> check name false
      | None -> ()
    end else check (name ^ ": command failed") false
  in
  refused "tar refuses a symlink" "mkdir t2 && printf x > t2/a && ln -s a t2/link && tar --format=ustar -cf sym.tar -C t2 a link" "sym.tar" "link";
  refused "tar refuses a hard link" "mkdir t3 && printf x > t3/a && ln t3/a t3/hard && tar --format=ustar -cf hard.tar -C t3 a hard" "hard.tar" "hard";
  refused "tar refuses a fifo" "mkdir t4 && mkfifo t4/pipe && tar --format=ustar -cf fifo.tar -C t4 pipe" "fifo.tar" "pipe";
  let long = String.make 60 'd' ^ "/" ^ String.make 120 'f' in
  refused "tar refuses a pax header" (Printf.sprintf "mkdir -p t5/%s && printf x > t5/%s && tar --format=pax -cf pax.tar -C t5 %s" (String.make 60 'd') long (String.make 60 'd')) "pax.tar" "pax";
  refused "tar refuses a GNU long name" (Printf.sprintf "tar --format=gnu -cf gnul.tar -C t5 %s" (String.make 60 'd')) "gnul.tar" "GNU";
  refused "tar refuses a duplicate path" "printf x > dup && tar --format=ustar -cf dup.tar dup && tar -rf dup.tar dup" "dup.tar" "duplicate";
  (* unsafe and unacceptable entries, both directions *)
  List.iter
    (fun p ->
      check_f (Printf.sprintf "tar pack refuses %S" (if String.length p > 40 then "(long)" else p)) (fun () ->
          is_error (Tar.pack [ e "ok" "1"; e p "2" ])))
    unsafe;
  List.iter
    (fun p ->
      if String.length p <= 100 && not (String.contains p '\000') then
        unpack_err (Printf.sprintf "tar unpack refuses %S" p) (file_entry "ok" "1" ^ file_entry p "2" ^ end_marker))
    unsafe;
  unpack_err "tar unpack refuses an unsafe prefix" (file_entry ~prefix:".." "x" "1" ^ end_marker);
  unpack_err "tar unpack refuses an absolute prefix" (file_entry ~prefix:"/etc" "x" "1" ^ end_marker);
  unpack_err "tar unpack refuses an unsafe directory" (raw_header ~typ:'5' "../d/" 0 ^ end_marker);
  check "tar unpack skips a directory" (Tar.unpack (raw_header ~typ:'5' "d/" 0 ^ file_entry "d/f" "1" ^ end_marker) = Ok [ e "d/f" "1" ]);
  unpack_err "tar unpack refuses a directory with contents" (file_entry ~typ:'5' "d/" "data" ^ end_marker);
  check "tar unpack joins prefix and name" (Tar.unpack (file_entry ~prefix:"p/q" "x" "1" ^ end_marker) = Ok [ e "p/q/x" "1" ]);
  check "tar unpack ignores the prefix of a GNU header"
    (Tar.unpack (file_entry ~magic:"ustar  \000" ~prefix:"p" "x" "1" ^ end_marker) = Ok [ e "x" "1" ]);
  check "tar unpack reads the exec bit"
    (Tar.unpack (file_entry ~mode:"0000700\000" "x" "1" ^ file_entry ~mode:"0000666\000" "y" "2" ^ end_marker)
     = Ok [ e ~exec:true "x" "1"; e "y" "2" ]);
  List.iter
    (fun typ -> unpack_err (Printf.sprintf "tar unpack refuses type %C" typ) (file_entry ~typ "x" "" ^ end_marker))
    [ '1'; '2'; '3'; '4'; '6'; '7'; 'x'; 'g'; 'L'; 'K'; 'S'; 'Z'; ' ' ];
  check "tar pack refuses a duplicate" (is_error (Tar.pack [ e "a" "1"; e "b" "2"; e "a" "3" ]));
  unpack_err "tar unpack refuses a duplicate" (file_entry "a" "1" ^ file_entry "b" "2" ^ file_entry "a" "3" ^ end_marker);
  (* header damage *)
  let flip s i =
    let b = Bytes.of_string s in
    Bytes.set b i (Char.chr (Char.code s.[i] lxor 1));
    Bytes.to_string b
  in
  List.iter (fun i -> unpack_err (Printf.sprintf "tar bad checksum, byte %d" i) (flip ar i)) [ 0; 100; 124; 150; 156; 257; 345; 511 ];
  unpack_err "tar bad size digits" (let h = Bytes.of_string (file_entry "a" "1") in Bytes.set h 130 '9'; Bytes.to_string h ^ end_marker);
  (* truncation: every block boundary and random places *)
  check_f "tar truncated at every block boundary" (fun () ->
      let ok = ref true in
      for k = 0 to (String.length ar / 512) - 1 do
        let r = Tar.unpack (String.sub ar 0 (k * 512)) in
        if not (is_error r) || internal r then ok := false
      done;
      !ok);
  check_f "tar truncated at random offsets" (fun () ->
      let ok = ref true in
      for _ = 1 to 500 do
        let r = Tar.unpack (String.sub ar 0 (rint (String.length ar))) in
        if not (is_error r) || internal r then ok := false
      done;
      !ok);
  unpack_err "tar one zero block only" (file_entry "a" "1" ^ String.make 512 '\000');
  unpack_err "tar data after the end marker" (file_entry "a" "1" ^ end_marker ^ file_entry "b" "2");
  unpack_err "tar size beyond the archive" (raw_header "a" 100000 ^ end_marker);
  unpack_err "tar huge size" (raw_header "a" 0o77777777777 ^ end_marker);
  unpack_err "tar base-256 size beyond the archive"
    (let h = Bytes.of_string (raw_header "a" 0) in
     Bytes.blit_string "\x80\x00\x00\x00\x7f\xff\xff\xff\xff\xff\xff\xff" 0 h 124 12;
     Bytes.blit_string "        " 0 h 148 8;
     let sum = ref 0 in
     Bytes.iter (fun c -> sum := !sum + Char.code c) h;
     Bytes.blit_string (Printf.sprintf "%06o\000 " !sum) 0 h 148 8;
     Bytes.to_string h ^ end_marker);
  (* limits *)
  let three = file_entry "a" "12345" ^ file_entry "b" "123456" ^ file_entry "c" "" ^ end_marker in
  check "tar max_size exact" (Tar.unpack ~max_size:11 three = Ok [ e "a" "12345"; e "b" "123456"; e "c" "" ]);
  check "tar max_size exceeded" (is_error (Tar.unpack ~max_size:10 three));
  check "tar max_entries exact" (not (is_error (Tar.unpack ~max_entries:3 three)));
  check "tar max_entries exceeded" (is_error (Tar.unpack ~max_entries:2 three));
  check "tar max_entries counts directories" (is_error (Tar.unpack ~max_entries:1 (raw_header ~typ:'5' "d/" 0 ^ file_entry "d/f" "1" ^ end_marker)));
  (* long paths *)
  let p150 = String.make 49 'a' ^ "/" ^ String.make 100 'b' in
  let p250 = String.make 149 'a' ^ "/" ^ String.make 100 'b' in
  let p256 = String.make 155 'a' ^ "/" ^ String.make 100 'b' in
  let p100 = String.make 100 'c' in
  let p101 = "d/" ^ String.make 99 'e' in
  let deep = String.concat "/" (List.init 40 (fun i -> Printf.sprintf "dir%02d" i)) in
  let longs = [ p150; p250; p256; p100; p101; deep ] in
  check "long path lengths" (List.map String.length longs = [ 150; 250; 256; 100; 101; 239 ]);
  let lentries = List.mapi (fun i p -> e ~exec:(i land 1 = 0) p (Printf.sprintf "long %d" i)) longs in
  (match guard "tar pack long paths" (fun () -> Tar.pack lentries) with
   | Some (Ok lar) ->
     let lsorted = List.sort (fun a b -> String.compare a.Tar.path b.Tar.path) lentries in
     check "tar long paths round trip" (Tar.unpack lar = Ok lsorted && Tar.is_canonical lar);
     write (tmp // "long.tar") lar;
     check "system tar lists long paths"
       (sh "tar -tf long.tar > long.list"
        && read (tmp // "long.list") = String.concat "" (List.map (fun x -> x.Tar.path ^ "\n") lsorted));
     check_f "system tar extracts long paths" (fun () ->
         sh "mkdir long.x && tar -xpf long.tar -C long.x"
         && List.for_all (fun x -> read (tmp // "long.x" // x.Tar.path) = x.Tar.data) lsorted);
     (* and the same files packed by system tar, named one by one so that
        it writes no directory entries (it cannot store some of these) *)
     write (tmp // "long.names") (String.concat "" (List.map (fun x -> x.Tar.path ^ "\n") lsorted));
     check_f "ours reads system tar long paths" (fun () ->
         sh "tar --format=ustar -cf long-sys.tar -C long.x -T long.names"
         && Tar.unpack (read (tmp // "long-sys.tar")) = Ok lsorted)
   | Some (Error m) -> check ("tar pack long paths: " ^ m) false
   | None -> ());
  List.iter
    (fun (name, p) -> check_f ("tar pack refuses " ^ name) (fun () -> Tar.safe_path p && is_error (Tar.pack [ e p "x" ])))
    [ ("a 150-byte name with no slash", String.make 150 'a');
      ("a name part of 101 bytes", "d/" ^ String.make 101 'e');
      ("a prefix of 156 bytes", String.make 156 'a' ^ "/b");
      ("a path of 257 bytes", String.make 155 'a' ^ "/" ^ String.make 101 'b');
      ("a 4096-byte path", String.make 4096 'a') ]

(* ======================================================================== *)
(* random damage                                                            *)
(* ======================================================================== *)

let mutate s =
  let n = String.length s in
  if n = 0 then random_bytes (rint 40)
  else
    match rint 8 with
    | 0 | 1 | 2 ->
      (* flip a few bytes *)
      let b = Bytes.of_string s in
      for _ = 0 to rint 4 do
        let i = rint n in
        Bytes.set b i (Char.chr (Char.code (Bytes.get b i) lxor (1 lsl rint 8)))
      done;
      Bytes.to_string b
    | 3 ->
      let b = Bytes.of_string s in
      for _ = 0 to rint 3 do Bytes.set b (rint n) (Char.chr (rint 256)) done;
      Bytes.to_string b
    | 4 -> String.sub s 0 (rint n)
    | 5 ->
      (* drop a piece *)
      let i = rint n in
      let l = rint (min 600 (n - i) + 1) in
      String.sub s 0 i ^ String.sub s (i + l) (n - i - l)
    | 6 ->
      (* repeat a piece *)
      let i = rint n in
      let l = rint (min 600 (n - i) + 1) in
      String.sub s 0 (i + l) ^ String.sub s i (n - i)
    | _ ->
      (* insert noise *)
      let i = rint (n + 1) in
      String.sub s 0 i ^ random_bytes (1 + rint 8) ^ String.sub s i (n - i)

(* STNCODEC_FUZZ=n runs n times as many cases. *)
let fuzz_scale = try max 1 (int_of_string (Sys.getenv "STNCODEC_FUZZ")) with _ -> 1

let test_fuzz () =
  let t = text 3000 in
  let gz_seeds =
    [ Gzip.compress ~level:1 t; Gzip.compress ~level:6 t; Gzip.compress ~level:9 (text 300);
      Gzip.compress (random_bytes 700); Gzip.compress (String.make 5000 'a'); Gzip.compress "";
      Gzip.compress ~level:6 (String.init 2000 (fun i -> Char.chr (i * 7 land 255))) ]
    @ (if Sys.file_exists (tmp // "s4.6.gz") then [ read (tmp // "s4.6.gz") ] else [])
  in
  let tar_seeds =
    [ (match Tar.pack [ e "a" "1"; e ~exec:true "b/c" (text 700); e (String.make 120 'd' ^ "/x") "long" ] with
       | Ok a -> a
       | Error _ -> "");
      raw_header ~typ:'5' "d/" 0 ^ file_entry "d/f" "contents" ^ file_entry ~prefix:"p" "g" "" ^ end_marker ]
    @ List.filter_map (fun f -> if Sys.file_exists (tmp // f) then Some (read (tmp // f)) else None)
        [ "sys-ustar.tar"; "sys-gnu.tar"; "sym.tar" ]
  in
  let escaped = ref 0 and internal_errors = ref 0 and cases = ref 0 in
  let run f =
    incr cases;
    match f () with
    | r -> if internal r then incr internal_errors
    | exception _ -> incr escaped
  in
  let rounds seeds n f =
    List.iter
      (fun seed ->
        for _ = 1 to n do
          (* one, two or three rounds of damage *)
          let s = ref (mutate seed) in
          for _ = 1 to rint 3 do s := mutate !s done;
          f !s
        done)
      seeds
  in
  rounds gz_seeds (1800 * fuzz_scale) (fun s -> run (fun () -> Gzip.decompress ~max_size:(1 lsl 20) s |> Result.map ignore));
  rounds tar_seeds (2000 * fuzz_scale) (fun s ->
      run (fun () -> Tar.unpack s |> Result.map ignore);
      run (fun () -> Ok (ignore (Tar.is_canonical s))));
  (* pure noise, with and without a believable start *)
  for _ = 1 to 3000 * fuzz_scale do
    let s = random_bytes (rint 600) in
    run (fun () -> Gzip.decompress s |> Result.map ignore);
    run (fun () -> Gzip.decompress (gz_header ^ s) |> Result.map ignore);
    run (fun () -> Tar.unpack s |> Result.map ignore);
    run (fun () -> Tar.unpack (raw_header "a" (rint 2000) ^ s) |> Result.map ignore)
  done;
  check (Printf.sprintf "fuzz: at least 20000 cases (%d)" !cases) (!cases >= 20000);
  check (Printf.sprintf "fuzz: no exception escapes (%d did)" !escaped) (!escaped = 0);
  check (Printf.sprintf "fuzz: no internal error (%d)" !internal_errors) (!internal_errors = 0)

let () =
  let run name f =
    let t = Unix.gettimeofday () in
    (try f () with ex ->
       incr failed;
       Printf.printf "FAIL: %s tests stopped: %s\n%!" name (Printexc.to_string ex));
    Printf.printf "%-8s %.1f s\n%!" name (Unix.gettimeofday () -. t)
  in
  run "sha256" test_sha256;
  run "gzip" test_gzip;
  run "tar" test_tar;
  run "fuzz" test_fuzz;
  (* only ever the directory made above *)
  if Filename.basename tmp <> "" && String.length tmp > 10 then
    ignore (Sys.command (Printf.sprintf "rm -rf %s" (q tmp)));
  Printf.printf "%d passed, %d failed\n" !passed !failed;
  exit (if !failed > 0 then 1 else 0)
