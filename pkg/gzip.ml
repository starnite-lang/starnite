(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* gzip (RFC 1952) over DEFLATE (RFC 1951): CRC-32, a compressor with hash
   chains and dynamic Huffman blocks, and an inflater for untrusted input. *)

(* ---- CRC-32 ---- *)

(* Slicing by 8: table k holds the CRC of a byte followed by k zero bytes, so
   eight input bytes cost eight lookups and no dependent chain. *)
let crc_table =
  let t = Array.make (8 * 256) 0 in
  for i = 0 to 255 do
    let c = ref i in
    for _ = 0 to 7 do
      c := if !c land 1 <> 0 then 0xEDB88320 lxor (!c lsr 1) else !c lsr 1
    done;
    t.(i) <- !c
  done;
  for i = 0 to 255 do
    for k = 1 to 7 do
      let p = t.(((k - 1) * 256) + i) in
      t.((k * 256) + i) <- t.(p land 0xFF) lxor (p lsr 8)
    done
  done;
  t

(* The CRC of s.[off .. off+len-1], continuing from [crc].  The caller has
   checked the range; every table index is masked to 8 bits. *)
let crc32_sub crc (s : string) off len =
  let t = crc_table in
  let c = ref (crc lxor 0xFFFFFFFF) in
  let i = ref off in
  let stop = off + len in
  while !i + 8 <= stop do
    let lo = Int32.to_int (String.get_int32_le s !i) lxor !c in
    let hi = Int32.to_int (String.get_int32_le s (!i + 4)) in
    c :=
      Array.unsafe_get t (1792 + (lo land 255))
      lxor Array.unsafe_get t (1536 + ((lo lsr 8) land 255))
      lxor Array.unsafe_get t (1280 + ((lo lsr 16) land 255))
      lxor Array.unsafe_get t (1024 + ((lo lsr 24) land 255))
      lxor Array.unsafe_get t (768 + (hi land 255))
      lxor Array.unsafe_get t (512 + ((hi lsr 8) land 255))
      lxor Array.unsafe_get t (256 + ((hi lsr 16) land 255))
      lxor Array.unsafe_get t ((hi lsr 24) land 255);
    i := !i + 8
  done;
  while !i < stop do
    c :=
      Array.unsafe_get t ((!c lxor Char.code (String.unsafe_get s !i)) land 255)
      lxor (!c lsr 8);
    incr i
  done;
  !c lxor 0xFFFFFFFF

let crc32 s = crc32_sub 0 s 0 (String.length s)

(* ---- tables shared by both directions ---- *)

let len_base =
  [| 3; 4; 5; 6; 7; 8; 9; 10; 11; 13; 15; 17; 19; 23; 27; 31; 35; 43; 51; 59;
     67; 83; 99; 115; 131; 163; 195; 227; 258 |]

let len_extra =
  [| 0; 0; 0; 0; 0; 0; 0; 0; 1; 1; 1; 1; 2; 2; 2; 2; 3; 3; 3; 3; 4; 4; 4; 4;
     5; 5; 5; 5; 0 |]

let dist_base =
  [| 1; 2; 3; 4; 5; 7; 9; 13; 17; 25; 33; 49; 65; 97; 129; 193; 257; 385;
     513; 769; 1025; 1537; 2049; 3073; 4097; 6145; 8193; 12289; 16385;
     24577 |]

let dist_extra =
  [| 0; 0; 0; 0; 1; 1; 2; 2; 3; 3; 4; 4; 5; 5; 6; 6; 7; 7; 8; 8; 9; 9; 10;
     10; 11; 11; 12; 12; 13; 13 |]

(* The order in which a dynamic block sends the code length code. *)
let cl_order = [| 16; 17; 18; 0; 8; 7; 9; 6; 10; 5; 11; 4; 12; 3; 13; 2; 14; 1; 15 |]

let rev8 =
  Array.init 256 (fun i ->
      let r = ref 0 in
      for b = 0 to 7 do
        if i land (1 lsl b) <> 0 then r := !r lor (1 lsl (7 - b))
      done;
      !r)

(* The low [n] bits of [c] in the opposite order (n <= 16): Huffman codes
   are defined most significant bit first, the stream is read the other way. *)
let reverse c n = ((rev8.(c land 255) lsl 8) lor rev8.((c lsr 8) land 255)) lsr (16 - n)

(* ======================================================================== *)
(* Inflate                                                                  *)
(* ======================================================================== *)

exception Bad of string

(* A decoding table entry is an int:
     bits 0..3   the code length (bits to drop); in a link, the width of
                 the second-level index
     bits 4..5   0 literal (or a distance), 1 length, 2 end of block,
                 3 link to a second-level table, or invalid
     bits 6..9   number of extra bits
     bits 10..   the byte, the base length or distance, or where the
                 second-level table starts
   A table starts with 2^root entries indexed by the next root bits of the
   stream; codes longer than root go through a link.  The last slot of every
   table is an invalid entry that links to itself, and every unused slot
   links to it with width 0, so a bad code needs no test of its own on the
   fast path. *)

let lroot = 10
let droot = 9
let lsize = 1024 + 2048 + 1
let dsize = 512 + 1024 + 1
let csize = 128 + 1

(* What each symbol stands for, shifted into place; -1 for symbols that may
   have a code but must not be used. *)
let lit_payload =
  Array.init 288 (fun s ->
      if s < 256 then s lsl 10
      else if s = 256 then 0x20
      else if s < 286 then
        (len_base.(s - 257) lsl 10) lor (len_extra.(s - 257) lsl 6) lor 0x10
      else -1)

let dist_payload =
  Array.init 32 (fun s ->
      if s < 30 then (dist_base.(s) lsl 10) lor (dist_extra.(s) lsl 6) else -1)

let cl_payload = Array.init 19 (fun s -> s lsl 10)

type scratch = {
  count : int array;   (* codes of each length *)
  next : int array;    (* next code of each length *)
  codes : int array;   (* the reversed code of each long symbol *)
  submax : int array;  (* longest code under each root prefix *)
}

(* Build the table [t] for the code lengths lens.(off .. off+n-1).
   [single] allows the one incomplete code zlib also allows: a lone code of
   one bit.  Raises Bad for lengths that describe no prefix code. *)
let build_table sc t root payload lens off n single what =
  let sentinel = Array.length t - 1 in
  let invalid = 0x30 lor (sentinel lsl 10) in
  let rsize = 1 lsl root in
  let count = sc.count and next = sc.next in
  Array.fill count 0 16 0;
  for i = 0 to n - 1 do
    let l = lens.(off + i) in
    count.(l) <- count.(l) + 1
  done;
  count.(0) <- 0;
  Array.fill t 0 rsize invalid;
  t.(sentinel) <- invalid;
  let maxl = ref 0 in
  for l = 1 to 15 do
    if count.(l) > 0 then maxl := l
  done;
  let maxl = !maxl in
  (* No code at all is allowed: every lookup then hits an invalid entry. *)
  if maxl > 0 then begin
    let left = ref 1 in
    for l = 1 to 15 do
      left := (!left * 2) - count.(l);
      if !left < 0 then raise (Bad ("over-subscribed " ^ what ^ " code"))
    done;
    if !left > 0 && not (single && maxl = 1) then
      raise (Bad ("incomplete " ^ what ^ " code"));
    let code = ref 0 in
    for l = 1 to 15 do
      code := (!code + count.(l - 1)) lsl 1;
      next.(l) <- !code
    done;
    if maxl > root then Array.fill sc.submax 0 rsize 0;
    (* Short codes fill their slots now; long ones only record how deep the
       table under their prefix has to be. *)
    for s = 0 to n - 1 do
      let l = lens.(off + s) in
      if l > 0 then begin
        let c = next.(l) in
        next.(l) <- c + 1;
        let r = reverse c l in
        if l <= root then begin
          let p = payload.(s) in
          let e = if p < 0 then invalid else p lor l in
          let i = ref r in
          while !i < rsize do
            t.(!i) <- e;
            i := !i + (1 lsl l)
          done
        end else begin
          let p = r land (rsize - 1) in
          if sc.submax.(p) < l then sc.submax.(p) <- l;
          sc.codes.(s) <- r
        end
      end
    done;
    if maxl > root then begin
      let free = ref rsize in
      for s = 0 to n - 1 do
        let l = lens.(off + s) in
        if l > root then begin
          let r = sc.codes.(s) in
          let p = r land (rsize - 1) in
          let w = sc.submax.(p) - root in
          let link = t.(p) in
          let base =
            if link land 0x30 = 0x30 && link land 15 <> 0 then link lsr 10
            else begin
              (* A complete code cannot need more room than the table has;
                 this guards the arithmetic all the same. *)
              let b = !free in
              if b + (1 lsl w) > sentinel then
                raise (Bad ("unusable " ^ what ^ " code"));
              Array.fill t b (1 lsl w) invalid;
              free := b + (1 lsl w);
              t.(p) <- 0x30 lor w lor (b lsl 10);
              b
            end
          in
          let pl = payload.(s) in
          let e = if pl < 0 then invalid else pl lor l in
          let i = ref (r lsr root) in
          let step = 1 lsl (l - root) in
          while !i < 1 lsl w do
            t.(base + !i) <- e;
            i := !i + step
          done
        end
      done
    end
  end

let new_scratch () =
  { count = Array.make 16 0; next = Array.make 16 0; codes = Array.make 320 0;
    submax = Array.make 1024 0 }

(* The fixed code of block type 1, built once. *)
let fixed_tables =
  lazy
    (let sc = new_scratch () in
     let lens = Array.make 320 0 in
     for i = 0 to 287 do
       lens.(i) <- (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
     done;
     for i = 288 to 319 do lens.(i) <- 5 done;
     let lt = Array.make lsize 0 and dt = Array.make dsize 0 in
     build_table sc lt lroot lit_payload lens 0 288 false "literal/length";
     build_table sc dt droot dist_payload lens 288 32 false "distance";
     (lt, dt))

type inflater = {
  src : string;
  mutable pos : int;      (* next unread byte of src *)
  mutable hold : int;     (* bits read from src and not used yet, lowest first *)
  mutable bits : int;     (* how many bits of hold count *)
  mutable out : Bytes.t;
  mutable op : int;       (* bytes written to out *)
  target : int;           (* out may never hold more than this *)
  exact : bool;           (* target is the size the trailer records *)
  lt : int array;
  dt : int array;
  ct : int array;
  lens : int array;
  sc : scratch;
}

(* Bits above [bits] in [hold] are either zero or the true next bits of the
   stream (the fast path reads ahead), so reading a byte again is harmless. *)

let truncated () = raise (Bad "truncated deflate stream")

(* Make at least [n] (<= 16) bits available, or fail. *)
let need st n =
  while st.bits < n do
    if st.pos >= String.length st.src then truncated ();
    st.hold <- st.hold lor (Char.code (String.unsafe_get st.src st.pos) lsl st.bits);
    st.pos <- st.pos + 1;
    st.bits <- st.bits + 8
  done

let getbits st n =
  need st n;
  let v = st.hold land ((1 lsl n) - 1) in
  st.hold <- st.hold lsr n;
  st.bits <- st.bits - n;
  v

let too_big st =
  raise
    (Bad
       (if st.exact then "more data than the size recorded in the trailer"
        else "output is larger than max_size"))

let resize st ncap =
  let nb = Bytes.create ncap in
  Bytes.blit st.out 0 nb 0 st.op;
  st.out <- nb

(* Room for exactly [extra] more bytes of output, within the limit. *)
let reserve st extra =
  if extra > st.target - st.op then too_big st;
  let cap = Bytes.length st.out in
  if st.op + extra > cap then resize st (min st.target (max (st.op + extra) (2 * cap)))

(* The decoder ran out of room: give it a larger buffer, or fail when the
   buffer already is as large as the output may get. *)
let more_room st =
  let cap = Bytes.length st.out in
  if cap >= st.target then too_big st;
  resize st (min st.target (max (2 * cap) (cap + 4096)))

(* Decode symbols with the tables [lt] and [dt] until the block ends (true)
   or the output buffer is full (false; the caller grows it and calls
   again).  All state is passed in registers and written back on the way
   out. *)
let inflate_codes st lt dt =
  let src = st.src in
  let len = String.length src in
  let out = st.out in
  let cap = Bytes.length out in
  let save pos hold bits op =
    st.pos <- pos; st.hold <- hold; st.bits <- bits; st.op <- op
  in
  (* Refill.  With 8 bytes left, read them all at once and count only the
     whole bytes that fit under 63 bits: at least 56 bits are then valid,
     more than the 48 one length/distance pair can use. *)
  let rec loop pos hold bits op =
    if pos + 8 <= len then
      decode
        (pos + ((63 - bits) lsr 3))
        (hold lor (Int64.to_int (String.get_int64_le src pos) lsl bits))
        (bits lor 56) op
    else tail pos hold bits op
  and tail pos hold bits op =
    if bits <= 55 && pos < len then
      tail (pos + 1)
        (hold lor (Char.code (String.unsafe_get src pos) lsl bits))
        (bits + 8) op
    else decode pos hold bits op
  and decode pos hold bits op =
    let e = lt.(hold land 1023) in
    let e =
      if e land 0x30 = 0x30 then
        lt.((e lsr 10) + ((hold lsr 10) land ((1 lsl (e land 15)) - 1)))
      else e
    in
    let n = e land 15 in
    let ty = e land 0x30 in
    if ty = 0 then begin
      if n > bits then truncated ()
      else if op >= cap then begin
        save pos hold bits op;
        false
      end else begin
        Bytes.set out op (Char.unsafe_chr (e lsr 10));
        loop pos (hold lsr n) (bits - n) (op + 1)
      end
    end else if ty = 0x10 then begin
      let xb = (e lsr 6) land 15 in
      let length = (e lsr 10) + ((hold lsr n) land ((1 lsl xb) - 1)) in
      let hold' = hold lsr (n + xb) in
      let d = dt.(hold' land 511) in
      let d =
        if d land 0x30 = 0x30 then
          dt.((d lsr 10) + ((hold' lsr 9) land ((1 lsl (d land 15)) - 1)))
        else d
      in
      if d land 0x30 <> 0 then raise (Bad "invalid distance code");
      let dn = d land 15 in
      let dxb = (d lsr 6) land 15 in
      let dist = (d lsr 10) + ((hold' lsr dn) land ((1 lsl dxb) - 1)) in
      let bits' = bits - n - xb - dn - dxb in
      if bits' < 0 then truncated ()
      else if dist > op then raise (Bad "distance reaches before the start of the output")
      else if op + length > cap then begin
        save pos hold bits op;
        false
      end else begin
        let from = op - dist in
        if dist >= 8 && op + length + 8 <= cap then begin
          (* Eight bytes at a time.  A chunk may read what the chunk before
             wrote, never beyond it, and may write up to 7 bytes too many,
             which later output covers. *)
          if length <= 16 then begin
            Bytes.set_int64_ne out op (Bytes.get_int64_ne out from);
            if length > 8 then
              Bytes.set_int64_ne out (op + 8) (Bytes.get_int64_ne out (from + 8))
          end else if dist >= length then Bytes.blit out from out op length
          else begin
            let i = ref 0 in
            while !i < length do
              Bytes.set_int64_ne out (op + !i) (Bytes.get_int64_ne out (from + !i));
              i := !i + 8
            done
          end
        end else if dist = 1 then Bytes.fill out op length (Bytes.get out from)
        else if dist >= length then Bytes.blit out from out op length
        else
          for i = 0 to length - 1 do
            Bytes.set out (op + i) (Bytes.get out (from + i))
          done;
        loop pos (hold' lsr (dn + dxb)) bits' (op + length)
      end
    end else if ty = 0x20 then begin
      if n > bits then truncated ()
      else begin
        save pos (hold lsr n) (bits - n) op;
        true
      end
    end else raise (Bad "invalid literal/length code")
  in
  loop st.pos st.hold st.bits st.op

let rec run_codes st lt dt =
  if not (inflate_codes st lt dt) then begin
    more_room st;
    run_codes st lt dt
  end

let stored_block st =
  let src = st.src in
  let len = String.length src in
  (* Drop the rest of the current byte and hand back the whole bytes that
     were read ahead. *)
  st.pos <- st.pos - (st.bits lsr 3);
  st.hold <- 0;
  st.bits <- 0;
  if st.pos + 4 > len then truncated ();
  let l = String.get_uint16_le src st.pos in
  let nl = String.get_uint16_le src (st.pos + 2) in
  if l lxor nl <> 0xFFFF then raise (Bad "stored block length does not match its complement");
  st.pos <- st.pos + 4;
  if l > len - st.pos then truncated ();
  reserve st l;
  Bytes.blit_string src st.pos st.out st.op l;
  st.pos <- st.pos + l;
  st.op <- st.op + l

let dynamic_block st =
  need st 14;
  let hlit = getbits st 5 + 257 in
  let hdist = getbits st 5 + 1 in
  let hclen = getbits st 4 + 4 in
  if hlit > 286 || hdist > 30 then raise (Bad "too many length or distance symbols");
  let lens = st.lens in
  Array.fill lens 0 19 0;
  for i = 0 to hclen - 1 do
    lens.(cl_order.(i)) <- getbits st 3
  done;
  build_table st.sc st.ct 7 cl_payload lens 0 19 false "code length";
  let total = hlit + hdist in
  let i = ref 0 in
  while !i < total do
    (* Take what the input still has; a code needs at most 7 bits and its
       length is checked against what was really there. *)
    while st.bits < 7 && st.pos < String.length st.src do
      st.hold <- st.hold lor (Char.code (String.unsafe_get st.src st.pos) lsl st.bits);
      st.pos <- st.pos + 1;
      st.bits <- st.bits + 8
    done;
    let e = st.ct.(st.hold land 127) in
    if e land 0x30 <> 0 then raise (Bad "invalid code length code");
    let n = e land 15 in
    if n > st.bits then truncated ();
    st.hold <- st.hold lsr n;
    st.bits <- st.bits - n;
    let sym = e lsr 10 in
    if sym < 16 then begin
      lens.(!i) <- sym;
      incr i
    end else begin
      let prev, rep =
        if sym = 16 then begin
          if !i = 0 then raise (Bad "length repeat with no length before it");
          (lens.(!i - 1), 3 + getbits st 2)
        end else if sym = 17 then (0, 3 + getbits st 3)
        else (0, 11 + getbits st 7)
      in
      if !i + rep > total then raise (Bad "too many code lengths");
      Array.fill lens !i rep prev;
      i := !i + rep
    end
  done;
  if lens.(256) = 0 then raise (Bad "no end-of-block code");
  build_table st.sc st.lt lroot lit_payload lens 0 hlit true "literal/length";
  build_table st.sc st.dt droot dist_payload lens hlit hdist true "distance";
  run_codes st st.lt st.dt

let inflate_blocks st =
  let last = ref false in
  while not !last do
    need st 3;
    last := st.hold land 1 = 1;
    let ty = (st.hold lsr 1) land 3 in
    st.hold <- st.hold lsr 3;
    st.bits <- st.bits - 3;
    match ty with
    | 0 ->
      let drop = st.bits land 7 in
      st.hold <- st.hold lsr drop;
      st.bits <- st.bits - drop;
      stored_block st
    | 1 ->
      let lt, dt = Lazy.force fixed_tables in
      run_codes st lt dt
    | 2 -> dynamic_block st
    | _ -> raise (Bad "invalid block type")
  done

let u32_le s i =
  Char.code s.[i] lor (Char.code s.[i + 1] lsl 8) lor (Char.code s.[i + 2] lsl 16)
  lor (Char.code s.[i + 3] lsl 24)

(* Skip the gzip header; the result is where the deflate data starts. *)
let header s =
  let len = String.length s in
  if len < 18 then raise (Bad "too short to be a gzip member");
  if s.[0] <> '\x1f' || s.[1] <> '\x8b' then raise (Bad "not gzip data");
  if s.[2] <> '\x08' then raise (Bad "unknown compression method");
  let flg = Char.code s.[3] in
  if flg land 0xE0 <> 0 then raise (Bad "reserved header flags are set");
  let pos = ref 10 in
  let short () = raise (Bad "truncated gzip header") in
  if flg land 4 <> 0 then begin
    if !pos + 2 > len then short ();
    pos := !pos + 2 + String.get_uint16_le s !pos;
    if !pos > len then short ()
  end;
  (* The name and the comment each end at a zero byte. *)
  let skip_string () =
    match String.index_from_opt s !pos '\000' with
    | None -> short ()
    | Some z -> pos := z + 1
  in
  if flg land 8 <> 0 then skip_string ();
  if flg land 16 <> 0 then skip_string ();
  if flg land 2 <> 0 then begin
    if !pos + 2 > len then short ();
    if String.get_uint16_le s !pos <> crc32_sub 0 s 0 !pos land 0xFFFF then
      raise (Bad "header checksum mismatch");
    pos := !pos + 2
  end;
  if !pos > len - 8 then short ();
  !pos

let decompress_exn max_size s =
  let len = String.length s in
  let start = header s in
  (* Bytes after the member are an error, so its trailer is the last eight
     bytes of the input; the end of the deflate data is checked against
     that below. *)
  let crc = u32_le s (len - 8) and isize = u32_le s (len - 4) in
  let max_size = if max_size < 0 then 0 else max_size in
  (* The trailer records the size modulo 2^32.  Below that limit it is the
     exact size, which lets an oversized member be refused before any work
     and an honest one be decoded into a buffer that is never copied. *)
  let exact = max_size < 0x1_0000_0000 in
  if exact && isize > max_size then raise (Bad "output is larger than max_size");
  let target = if exact then isize else max_size in
  (* No deflate stream expands more than 1032 times (a match of 258 bytes
     costs at least two bits), so a larger recorded size is false.  Within
     that bound the buffer is made at its final size: a true stream could
     demand as much, and nothing is ever copied.  Without a known size it
     starts small and doubles. *)
  let reach = (1032 * (len - start)) + 258 in
  if exact && isize > reach then raise (Bad "recorded size is more than the data can hold");
  let first = if exact then isize else min target ((16 * len) + 64) in
  let st =
    { src = s; pos = start; hold = 0; bits = 0;
      out = Bytes.create first; op = 0;
      target; exact;
      lt = Array.make lsize 0; dt = Array.make dsize 0; ct = Array.make csize 0;
      lens = Array.make 320 0; sc = new_scratch () }
  in
  inflate_blocks st;
  let stop = st.pos - (st.bits lsr 3) in
  if stop > len - 8 then truncated ();
  if stop < len - 8 then raise (Bad "trailing bytes after the gzip member");
  if st.op land 0xFFFFFFFF <> isize then raise (Bad "size mismatch");
  let res =
    if st.op = Bytes.length st.out then Bytes.unsafe_to_string st.out
    else Bytes.sub_string st.out 0 st.op
  in
  if crc32 res <> crc then raise (Bad "CRC mismatch");
  res

let decompress ?(max_size = 256 * 1024 * 1024) s =
  match decompress_exn max_size s with
  | res -> Ok res
  | exception Bad msg -> Error ("gzip: " ^ msg)
  (* the output buffer, which max_size bounds, could not be had *)
  | exception Out_of_memory -> Error "gzip: out of memory"
  (* Every index above is checked or masked on purpose.  Should one have
     been missed, the array bounds check turns it into this, not a crash. *)
  | exception Invalid_argument msg -> Error ("gzip: internal error: " ^ msg)

(* ======================================================================== *)
(* Deflate                                                                  *)
(* ======================================================================== *)

(* length - 3 -> length code 0..28 *)
let len_code =
  let t = Bytes.make 256 '\000' in
  for c = 0 to 27 do
    for l = len_base.(c) to len_base.(c) + (1 lsl len_extra.(c)) - 1 do
      if l <= 258 then Bytes.set t (l - 3) (Char.chr c)
    done
  done;
  Bytes.set t 255 (Char.chr 28);
  Bytes.unsafe_to_string t

(* distance - 1 -> distance code, for distances up to 256 directly and
   beyond that by the distance divided by 128 (as zlib does) *)
let dist_code_tab =
  let t = Bytes.make 512 '\000' in
  for c = 0 to 29 do
    for d = dist_base.(c) to dist_base.(c) + (1 lsl dist_extra.(c)) - 1 do
      if d <= 256 then Bytes.set t (d - 1) (Char.chr c)
      else Bytes.set t (256 + ((d - 1) lsr 7)) (Char.chr c)
    done
  done;
  Bytes.unsafe_to_string t

let[@inline] dist_code d =
  if d <= 256 then Char.code (String.unsafe_get dist_code_tab (d - 1))
  else Char.code (String.unsafe_get dist_code_tab (256 + ((d - 1) lsr 7)))

let fixed_llen =
  Array.init 288 (fun i -> if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)

(* ---- output ---- *)

type writer = {
  mutable buf : Bytes.t;
  mutable wpos : int;
  mutable bb : int;     (* bits not yet written, lowest first *)
  mutable bc : int;     (* how many; below 32 between calls *)
  in_total : int;       (* input size, to guess the final output size *)
}

(* Room for [extra] more bytes.  When the buffer has to grow, its new size
   is guessed from the ratio so far, so that it rarely grows twice and is
   not much larger than what the stream ends up needing. *)
let wreserve w extra in_done =
  let need = w.wpos + extra + 16 in
  let cap = Bytes.length w.buf in
  if need > cap then begin
    let guess =
      if in_done > 0 then begin
        let left = w.in_total - in_done in
        int_of_float (float (w.wpos + extra) *. (1.0 +. (float left /. float in_done)))
        + (left / 16) + 64
      end else 0
    in
    let ncap = max need (max guess (cap + (cap / 4))) in
    let nb = Bytes.create ncap in
    Bytes.blit w.buf 0 nb 0 w.wpos;
    w.buf <- nb
  end

(* Append [n] bits (n <= 30).  The caller has reserved the room. *)
let[@inline] put w v n =
  w.bb <- w.bb lor (v lsl w.bc);
  w.bc <- w.bc + n;
  if w.bc >= 32 then begin
    Bytes.set_int32_le w.buf w.wpos (Int32.of_int w.bb);
    w.wpos <- w.wpos + 4;
    w.bb <- w.bb lsr 32;
    w.bc <- w.bc - 32
  end

(* Write out whole bytes and pad the last one with zero bits. *)
let align w =
  while w.bc > 0 do
    Bytes.set w.buf w.wpos (Char.unsafe_chr (w.bb land 255));
    w.wpos <- w.wpos + 1;
    w.bb <- w.bb lsr 8;
    w.bc <- (if w.bc > 8 then w.bc - 8 else 0)
  done

(* ---- Huffman code construction ---- *)

type huff = {
  key : int array;     (* frequency and symbol packed for sorting *)
  wt : int array;      (* weights of the tree nodes: leaves, then inner *)
  parent : int array;
  depth : int array;
  blc : int array;     (* how many codes of each length *)
}

let new_huff () =
  { key = Array.make 288 0; wt = Array.make 576 0; parent = Array.make 576 0;
    depth = Array.make 576 0; blc = Array.make 17 0 }

(* Code lengths, at most [maxbits], for the symbols 0..n-1 with the given
   frequencies; unused symbols get 0.  Ties are broken by symbol number, so
   the result depends on the frequencies alone. *)
let huff_lengths h (freq : int array) n maxbits (lens : int array) =
  let key = h.key in
  let m = ref 0 in
  for i = 0 to n - 1 do
    lens.(i) <- 0;
    if freq.(i) > 0 then begin
      key.(!m) <- (freq.(i) lsl 9) lor i;
      incr m
    end
  done;
  let m = !m in
  if m < 2 then begin
    (* Always send two codes of one bit, as zlib does: a code with fewer is
       legal for some decoders only. *)
    let s = if m = 1 then key.(0) land 511 else 0 in
    lens.(s) <- 1;
    lens.(if s = 0 then 1 else 0) <- 1
  end else begin
    (* Insertion sort for the short lists, the library sort otherwise. *)
    if m <= 24 then
      for i = 1 to m - 1 do
        let v = key.(i) in
        let j = ref (i - 1) in
        while !j >= 0 && key.(!j) > v do
          key.(!j + 1) <- key.(!j);
          decr j
        done;
        key.(!j + 1) <- v
      done
    else begin
      let a = Array.sub key 0 m in
      Array.sort (fun (x : int) y -> compare x y) a;
      Array.blit a 0 key 0 m
    end;
    (* Leaves are nodes 0..m-1 in rising weight; inner nodes follow in the
       order they are made, which is rising weight too, so the two lightest
       nodes are always at the front of one of the two queues. *)
    let wt = h.wt and parent = h.parent and depth = h.depth in
    for i = 0 to m - 1 do wt.(i) <- key.(i) lsr 9 done;
    let li = ref 0 and ii = ref m in
    for k = 0 to m - 2 do
      let node = m + k in
      let pick () =
        if !li < m && (!ii >= node || wt.(!li) <= wt.(!ii)) then begin
          let x = !li in incr li; x
        end else begin
          let x = !ii in incr ii; x
        end
      in
      let x = pick () in
      let y = pick () in
      wt.(node) <- wt.(x) + wt.(y);
      parent.(x) <- node;
      parent.(y) <- node
    done;
    let root = (2 * m) - 2 in
    depth.(root) <- 0;
    for i = root - 1 downto 0 do depth.(i) <- depth.(parent.(i)) + 1 done;
    let blc = h.blc in
    Array.fill blc 0 17 0;
    let over = ref false in
    for i = 0 to m - 1 do
      let d = depth.(i) in
      if d > maxbits then begin
        over := true;
        blc.(maxbits) <- blc.(maxbits) + 1
      end else blc.(d) <- blc.(d) + 1
    done;
    if !over then begin
      (* Too deep: the codes cut to maxbits claim more than the whole code
         space.  Give space back one unit at a time by lengthening the
         deepest code that still can be. *)
      let total = ref 0 in
      for l = 1 to maxbits do total := !total + (blc.(l) lsl (maxbits - l)) done;
      while !total > 1 lsl maxbits do
        blc.(maxbits) <- blc.(maxbits) - 1;
        let l = ref (maxbits - 1) in
        while blc.(!l) = 0 do decr l done;
        blc.(!l) <- blc.(!l) - 1;
        blc.(!l + 1) <- blc.(!l + 1) + 2;
        decr total
      done
    end;
    (* The rarest symbols get the longest codes. *)
    let idx = ref 0 in
    for l = maxbits downto 1 do
      for _ = 1 to blc.(l) do
        lens.(key.(!idx) land 511) <- l;
        incr idx
      done
    done
  end

(* Canonical codes for the lengths, already bit-reversed for output. *)
let huff_codes (lens : int array) n (codes : int array) =
  let count = Array.make 16 0 and next = Array.make 16 0 in
  for i = 0 to n - 1 do count.(lens.(i)) <- count.(lens.(i)) + 1 done;
  count.(0) <- 0;
  let code = ref 0 in
  for l = 1 to 15 do
    code := (!code + count.(l - 1)) lsl 1;
    next.(l) <- !code
  done;
  for i = 0 to n - 1 do
    let l = lens.(i) in
    if l > 0 then begin
      codes.(i) <- reverse next.(l) l;
      next.(l) <- next.(l) + 1
    end else codes.(i) <- 0
  done

(* ---- blocks ---- *)

let max_syms = 32768

type deflater = {
  w : writer;
  input : string;
  syms : int array;     (* a literal byte, or distance lsl 8 lor (length - 3) *)
  mutable nsyms : int;
  lfreq : int array;
  dfreq : int array;
  blfreq : int array;
  llen : int array;
  dlen : int array;
  bllen : int array;
  lcode : int array;
  dcode : int array;
  blcode : int array;
  cl : int array;       (* the code lengths as run-length symbols *)
  mutable ncl : int;
  huff : huff;
  mutable block_start : int;
}

(* Run-length encode lens.(0..n-1) into d.cl: a symbol in the low 5 bits,
   the value of its extra bits above. *)
let scan_lengths d (lens : int array) n =
  let push sym extra =
    d.cl.(d.ncl) <- sym lor (extra lsl 5);
    d.ncl <- d.ncl + 1;
    d.blfreq.(sym) <- d.blfreq.(sym) + 1
  in
  let i = ref 0 in
  while !i < n do
    let v = lens.(!i) in
    let j = ref (!i + 1) in
    while !j < n && lens.(!j) = v do incr j done;
    let run = ref (!j - !i) in
    if v = 0 then begin
      while !run >= 11 do
        let r = min !run 138 in
        push 18 (r - 11);
        run := !run - r
      done;
      if !run >= 3 then begin
        push 17 (!run - 3);
        run := 0
      end;
      while !run > 0 do push 0 0; decr run done
    end else begin
      push v 0;
      decr run;
      while !run >= 3 do
        let r = min !run 6 in
        push 16 (r - 3);
        run := !run - r
      done;
      while !run > 0 do push v 0; decr run done
    end;
    i := !j
  done

(* Write the symbols of the block with the given codes. *)
let write_symbols d (lcode : int array) (llen : int array) (dcode : int array) (dlen : int array) =
  let w = d.w in
  let syms = d.syms in
  for i = 0 to d.nsyms - 1 do
    let s = Array.unsafe_get syms i in
    if s < 256 then put w lcode.(s) llen.(s)
    else begin
      let l = s land 255 in
      let lc = Char.code (String.unsafe_get len_code l) in
      let dist = s lsr 8 in
      let dc = dist_code dist in
      let ls = 257 + lc in
      (* code and extra bits in one go: at most 15 + 5 and 15 + 13 bits *)
      let n = llen.(ls) in
      put w (lcode.(ls) lor ((l + 3 - len_base.(lc)) lsl n)) (n + len_extra.(lc));
      let n = dlen.(dc) in
      put w (dcode.(dc) lor ((dist - dist_base.(dc)) lsl n)) (n + dist_extra.(dc))
    end
  done;
  put w lcode.(256) llen.(256)

(* End the current block, which covers input bytes block_start .. upto-1, in
   whichever of the three forms is smallest. *)
let flush_block d upto last =
  let w = d.w in
  let raw = upto - d.block_start in
  d.lfreq.(256) <- 1;
  huff_lengths d.huff d.lfreq 286 15 d.llen;
  huff_lengths d.huff d.dfreq 30 15 d.dlen;
  let hlit = ref 286 in
  while !hlit > 257 && d.llen.(!hlit - 1) = 0 do decr hlit done;
  let hdist = ref 30 in
  while !hdist > 1 && d.dlen.(!hdist - 1) = 0 do decr hdist done;
  let hlit = !hlit and hdist = !hdist in
  Array.fill d.blfreq 0 19 0;
  d.ncl <- 0;
  (* One sequence for both codes, so a run may cross from one to the other. *)
  let all = Array.make (hlit + hdist) 0 in
  Array.blit d.llen 0 all 0 hlit;
  Array.blit d.dlen 0 all hlit hdist;
  scan_lengths d all (hlit + hdist);
  huff_lengths d.huff d.blfreq 19 7 d.bllen;
  let hclen = ref 19 in
  while !hclen > 4 && d.bllen.(cl_order.(!hclen - 1)) = 0 do decr hclen done;
  let hclen = !hclen in
  (* Sizes in bits, without the 3 header bits every form has. *)
  let dyn = ref (14 + (3 * hclen)) in
  for i = 0 to 18 do dyn := !dyn + (d.blfreq.(i) * d.bllen.(i)) done;
  dyn := !dyn + (2 * d.blfreq.(16)) + (3 * d.blfreq.(17)) + (7 * d.blfreq.(18));
  let fix = ref 0 in
  for i = 0 to 285 do
    let f = d.lfreq.(i) in
    if f > 0 then begin
      let x = if i > 256 then len_extra.(i - 257) else 0 in
      dyn := !dyn + (f * (d.llen.(i) + x));
      fix := !fix + (f * (fixed_llen.(i) + x))
    end
  done;
  for i = 0 to 29 do
    let f = d.dfreq.(i) in
    if f > 0 then begin
      dyn := !dyn + (f * (d.dlen.(i) + dist_extra.(i)));
      fix := !fix + (f * (5 + dist_extra.(i)))
    end
  done;
  (* Stored data goes in pieces of at most 65535 bytes, each with a 3-bit
     header, padding to a byte, and 4 length bytes. *)
  let pieces = if raw = 0 then 1 else (raw + 65534) / 65535 in
  let pad = (8 - ((w.bc + 3) land 7)) land 7 in
  let stored = pad + 32 + (8 * raw) + ((pieces - 1) * 40) in
  let dyn = !dyn and fix = !fix in
  let lastbit = if last then 1 else 0 in
  if stored <= dyn && stored <= fix then begin
    wreserve w (raw + (5 * pieces) + 8) upto;
    let off = ref d.block_start and left = ref raw in
    for p = 1 to pieces do
      let n = min !left 65535 in
      put w (if p = pieces then lastbit else 0) 3;
      align w;
      Bytes.set_uint16_le w.buf w.wpos n;
      Bytes.set_uint16_le w.buf (w.wpos + 2) (n lxor 0xFFFF);
      Bytes.blit_string d.input !off w.buf (w.wpos + 4) n;
      w.wpos <- w.wpos + 4 + n;
      off := !off + n;
      left := !left - n
    done
  end else if fix <= dyn then begin
    wreserve w ((fix + 3 + 7) / 8 + 8) upto;
    put w (lastbit lor 2) 3;
    let codes = d.lcode in
    huff_codes fixed_llen 288 codes;
    let fd = Array.make 30 5 in
    huff_codes fd 30 d.dcode;
    write_symbols d codes fixed_llen d.dcode fd
  end else begin
    wreserve w ((dyn + 3 + 7) / 8 + 8) upto;
    put w (lastbit lor 4) 3;
    put w (hlit - 257) 5;
    put w (hdist - 1) 5;
    put w (hclen - 4) 4;
    for i = 0 to hclen - 1 do put w d.bllen.(cl_order.(i)) 3 done;
    huff_codes d.bllen 19 d.blcode;
    for i = 0 to d.ncl - 1 do
      let c = d.cl.(i) in
      let sym = c land 31 in
      put w d.blcode.(sym) d.bllen.(sym);
      if sym = 16 then put w (c lsr 5) 2
      else if sym = 17 then put w (c lsr 5) 3
      else if sym = 18 then put w (c lsr 5) 7
    done;
    huff_codes d.llen 286 d.lcode;
    huff_codes d.dlen 30 d.dcode;
    write_symbols d d.lcode d.llen d.dcode d.dlen
  end;
  Array.fill d.lfreq 0 286 0;
  Array.fill d.dfreq 0 30 0;
  d.nsyms <- 0;
  d.block_start <- upto

(* ---- matching ---- *)

(* good: with a match this long already, search a quarter as deep.
   lazy_: do not look for a better match after one this long (levels 4-9);
          only the insides of matches up to this long enter the hash table
          (levels 1-3).
   nice: stop searching at a match this long.  chain: candidates to try.
   These are zlib's settings for the same levels. *)
let config level =
  match level with
  | 1 -> (4, 4, 8, 4)
  | 2 -> (4, 5, 16, 8)
  | 3 -> (4, 6, 32, 32)
  | 4 -> (4, 4, 16, 16)
  | 5 -> (8, 16, 32, 32)
  | 6 -> (8, 16, 128, 128)
  | 7 -> (8, 32, 128, 256)
  | 8 -> (32, 128, 258, 1024)
  | _ -> (32, 258, 258, 4096)

let max_dist = 32768

(* Stdlib.min is polymorphic and calls the generic comparison. *)
let[@inline] imin (a : int) b = if a < b then a else b

(* Unchecked reads of 2, 4 and 8 bytes: the compiler's own primitives
   behind String.get_uint16_le and friends, without the bounds check (the
   standard library exports only the checked ones).  They are used in the
   compressor alone, on positions it has derived itself; the inflater does
   not use them. *)
external get16u : string -> int -> int = "%caml_string_get16u"
external get32u : string -> int -> int32 = "%caml_string_get32u"
external get64u : string -> int -> int64 = "%caml_string_get64u"

(* The number of bytes, at most [maxl], that agree at positions a < b.
   b + maxl is within the string. *)
let match_len (s : string) a b maxl =
  let l = ref 0 in
  while !l + 8 <= maxl && get64u s (a + !l) = get64u s (b + !l) do
    l := !l + 8
  done;
  while !l < maxl && String.unsafe_get s (a + !l) == String.unsafe_get s (b + !l) do
    incr l
  done;
  !l

(* The hash chains.  For a position c that has been entered,
   prev.{c land wmask} holds how far back the position before it with the
   same hash lies, or 65535 (out of reach) when there is none.  Sixteen bits
   an entry keep the table small; walking it is what compression spends its
   time on. *)
type chains = (int, Bigarray.int16_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

let no_prev = 65535

(* The two bytes that end at offset [i], as one number. *)
let[@inline] pair (s : string) i = get16u s (i - 1)

(* Look at candidate [cur] for position [p], then at the ones behind it.  A
   longer match must agree on the two bytes that end at offset best ([se]),
   so that is tested first and nearly always settles it.  mn packs the
   longest possible match (lsl 9) and the length that is good enough.  The
   result is start lsl 9 lor length, or just [best] when nothing longer was
   found.

   Nothing is bounds-checked here: every candidate is below p, p + best is
   inside the string because best is below the longest possible match, and
   the table index is masked. *)
let rec search (s : string) (prev : chains) wmask p cur chain best se start mn =
  if pair s (cur + best) == se then measure s prev wmask p cur chain best se start mn
  else begin
    let next = cur - Bigarray.Array1.unsafe_get prev (cur land wmask) in
    if chain <= 1 || p - next > max_dist then
      (if start < 0 then best else (start lsl 9) lor best)
    else search s prev wmask p next (chain - 1) best se start mn
  end

(* The rare case, kept out of [search] so that the loop there makes no call
   and its ten values stay in registers. *)
and measure s prev wmask p cur chain best se start mn =
  let l = match_len s cur p (mn lsr 9) in
  let next = cur - Bigarray.Array1.unsafe_get prev (cur land wmask) in
  let stop = chain <= 1 || p - next > max_dist in
  if l > best then begin
    if stop || l >= mn land 511 then (cur lsl 9) lor l
    else search s prev wmask p next (chain - 1) l (pair s (p + l)) cur mn
  end
  else if stop then (if start < 0 then best else (start lsl 9) lor best)
  else search s prev wmask p next (chain - 1) best se start mn

(* Two hash tables are kept.
   head.(h) is the latest position whose next four bytes hash to h (or a
   position so far back that it never counts), and prev links the earlier
   ones.  Hashing four bytes keeps the chains short and to the point, which
   is both faster and, on text, tighter than chains of three-byte hashes.
   head3.{h} is the latest position whose next three bytes hash to h, with
   no chain: it finds the nearby three-byte matches that the chains can no
   longer see, which matter on binary data.  It holds the low 16 bits of the
   position only; a stale or aliased entry is at worst a candidate that does
   not match.  Levels 1 to 3 do not use it and give it a single slot. *)

let hash_mul = 0x9E3779B1

(* Enter the positions from [p] to [last] in the tables.  This is the loop
   that passes over the inside of a match; as a function of its own it
   keeps everything in registers. *)
let insert_range (s : string) (head : int array) (prev : chains) (head3 : chains)
    hshift h3shift p last =
  let hmask = Array.length head - 1 in
  let wmask = Bigarray.Array1.dim prev - 1 in
  let h3mask = Bigarray.Array1.dim head3 - 1 in
  for q = p to last do
    (* The sign extension of the 32-bit read does not reach the bits used. *)
    let v = Int32.to_int (get32u s q) in
    let h = ((v * hash_mul) lsr hshift) land hmask in
    let c = Array.unsafe_get head h in
    Array.unsafe_set head h q;
    Bigarray.Array1.unsafe_set prev (q land wmask) (if q - c > max_dist then no_prev else q - c);
    Bigarray.Array1.unsafe_set head3
      ((((v land 0xFFFFFF) * hash_mul) lsr h3shift) land h3mask)
      (q land 0xFFFF)
  done

let deflate w (s : string) level =
  let n = String.length s in
  let good, lazy_, nice, max_chain = config level in
  (* Small inputs get small tables, so that many small files do not each
     pay for clearing large ones. *)
  let hbits =
    let b = ref 8 in
    while !b < 15 && 1 lsl !b < n do incr b done;
    !b
  in
  let hshift = 32 - hbits in
  let hmask = (1 lsl hbits) - 1 in
  let wsize =
    let z = ref 256 in
    while !z < max_dist && !z < n do z := !z * 2 done;
    !z
  in
  let wmask = wsize - 1 in
  let head = Array.make (hmask + 1) (-4 * max_dist) in
  let prev : chains = Bigarray.Array1.create Bigarray.int16_unsigned Bigarray.c_layout wsize in
  Bigarray.Array1.fill prev no_prev;
  let use3 = level >= 4 in
  let h3bits = if use3 then hbits else 0 in
  let h3shift = 32 - h3bits in
  let h3mask = (1 lsl h3bits) - 1 in
  let head3 : chains =
    Bigarray.Array1.create Bigarray.int16_unsigned Bigarray.c_layout (h3mask + 1)
  in
  Bigarray.Array1.fill head3 0;
  let d =
    { w; input = s; syms = Array.make max_syms 0; nsyms = 0;
      lfreq = Array.make 288 0; dfreq = Array.make 30 0; blfreq = Array.make 19 0;
      llen = Array.make 288 0; dlen = Array.make 30 0; bllen = Array.make 19 0;
      lcode = Array.make 288 0; dcode = Array.make 30 0; blcode = Array.make 19 0;
      cl = Array.make 320 0; ncl = 0; huff = new_huff (); block_start = 0 }
  in
  let syms = d.syms and lfreq = d.lfreq and dfreq = d.dfreq in
  (* The hash reads four bytes, so positions up to n - 4 can be entered. *)
  let hash_limit = n - 4 in
  (* Enter position p (p <= hash_limit) in the tables.  The result is the
     position before it with the same four-byte hash; [near3] gets the one
     the three-byte table had. *)
  let near3 = ref 0 in
  let[@inline] insert p =
    let v = Int32.to_int (get32u s p) in
    let h = ((v * hash_mul) lsr hshift) land hmask in
    let c = Array.unsafe_get head h in
    Array.unsafe_set head h p;
    Bigarray.Array1.unsafe_set prev (p land wmask)
      (if p - c > max_dist then no_prev else p - c);
    let h3 = (((v land 0xFFFFFF) * hash_mul) lsr h3shift) land h3mask in
    near3 := p - ((p - Bigarray.Array1.unsafe_get head3 h3) land 0xFFFF);
    Bigarray.Array1.unsafe_set head3 h3 (p land 0xFFFF);
    c
  in
  let[@inline] emit_lit c upto =
    syms.(d.nsyms) <- c;
    d.nsyms <- d.nsyms + 1;
    lfreq.(c) <- lfreq.(c) + 1;
    if d.nsyms = max_syms then flush_block d upto false
  in
  let[@inline] emit_match dist len upto =
    syms.(d.nsyms) <- (dist lsl 8) lor (len - 3);
    d.nsyms <- d.nsyms + 1;
    let lc = 257 + Char.code (String.unsafe_get len_code (len - 3)) in
    lfreq.(lc) <- lfreq.(lc) + 1;
    let dc = dist_code dist in
    dfreq.(dc) <- dfreq.(dc) + 1;
    if d.nsyms = max_syms then flush_block d upto false
  in
  (* The longest match for position p among the chain that starts at [cand]
     (within reach of p), if longer than [prev_len]; see [search]. *)
  let[@inline] longest_match p cand prev_len =
    let maxl = if n - p < 258 then n - p else 258 in
    if prev_len >= maxl then prev_len
    else
      search s prev wmask p cand
        (if prev_len >= good then max_chain lsr 2 else max_chain)
        prev_len
        (pair s (p + prev_len))
        (-1)
        ((maxl lsl 9) lor (if nice > maxl then maxl else nice))
  in
  if level <= 3 then begin
    (* Greedy: take the first match found at each position. *)
    let p = ref 0 in
    while !p < n do
      let pp = !p in
      let m =
        if pp <= hash_limit then begin
          let cand = insert pp in
          if pp - cand <= max_dist then longest_match pp cand 2 else 2
        end else 2
      in
      let l = m land 511 in
      if l >= 3 then begin
        emit_match (pp - (m lsr 9)) l (pp + l);
        if l <= lazy_ then
          insert_range s head prev head3 hshift h3shift (pp + 1) (imin (pp + l - 1) hash_limit);
        p := pp + l
      end else begin
        emit_lit (Char.code (String.unsafe_get s pp)) (pp + 1);
        p := pp + 1
      end
    done
  end else begin
    (* Lazy: a match is only used if the next position has no longer one. *)
    let p = ref 0 in
    let pending = ref false in       (* byte p-1 is not emitted yet *)
    let prev_len = ref 2 and prev_start = ref 0 in
    while !p < n do
      let pp = !p in
      let pl = !prev_len in
      let m =
        if pp <= hash_limit then begin
          let cand = insert pp in
          let m =
            if pl < lazy_ && pp - cand <= max_dist then longest_match pp cand pl else pl
          in
          (* Nothing from the chains and no match waiting: try the nearest
             place with the same three bytes, if it is near enough to pay. *)
          if m = 2 && use3 then begin
            let c = !near3 in
            if c < pp && pp - c <= 4096
               && (Int32.to_int (get32u s c) lxor Int32.to_int (get32u s pp)) land 0xFFFFFF = 0
            then (c lsl 9) lor match_len s c pp (if n - pp < 258 then n - pp else 258)
            else m
          end else m
        end else pl
      in
      let cur_len = m land 511 in
      let cur_start = m lsr 9 in
      (* A match of three bytes far back costs more than three literals. *)
      let cur_len =
        if cur_len = 3 && cur_len > pl && pp - cur_start > 4096 then 2 else cur_len
      in
      if pl >= 3 && cur_len <= pl then begin
        (* The match found at p-1 stands. *)
        emit_match (pp - 1 - !prev_start) pl (pp - 1 + pl);
        insert_range s head prev head3 hshift h3shift (pp + 1) (imin (pp + pl - 2) hash_limit);
        p := pp - 1 + pl;
        pending := false;
        prev_len := 2
      end else begin
        if !pending then emit_lit (Char.code (String.unsafe_get s (pp - 1))) pp;
        pending := true;
        prev_len := (if cur_len > pl then cur_len else 2);
        prev_start := cur_start;
        p := pp + 1
      end
    done;
    if !pending then emit_lit (Char.code (String.unsafe_get s (n - 1))) n
  end;
  flush_block d n true

let compress ?(level = 6) s =
  let level = if level < 1 then 1 else if level > 9 then 9 else level in
  let n = String.length s in
  let w = { buf = Bytes.create (min ((n / 3) + 128) 65536); wpos = 0; bb = 0; bc = 0; in_total = n } in
  (* magic, deflate, no flags, no time, no extra flags, unknown system *)
  Bytes.blit_string "\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\xff" 0 w.buf 0 10;
  w.wpos <- 10;
  deflate w s level;
  wreserve w 16 n;
  align w;
  Bytes.set_int32_le w.buf w.wpos (Int32.of_int (crc32 s));
  Bytes.set_int32_le w.buf (w.wpos + 4) (Int32.of_int (n land 0xFFFFFFFF));
  Bytes.sub_string w.buf 0 (w.wpos + 8)
