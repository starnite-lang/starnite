(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* SHA-256 (FIPS 180-4). The blocks are compressed in C (sha256_stubs.c); what is here keeps the
   bytes that do not fill a block yet, and pads the end. *)

type ctx = {
  s : int array;        (* the state: eight 32-bit words *)
  buf : Bytes.t;        (* a block that is not full yet *)
  mutable fill : int;   (* bytes waiting in [buf] *)
  mutable total : int;  (* bytes fed so far *)
}

(* compress [count] blocks of 64 bytes, read from [off]; the caller has checked the range *)
external blocks : int array -> Bytes.t -> int -> int -> unit = "stn_sha256_blocks" [@@noalloc]

let init () =
  let s = Array.make 8 0 in
  s.(0) <- 0x6a09e667; s.(1) <- 0xbb67ae85; s.(2) <- 0x3c6ef372;
  s.(3) <- 0xa54ff53a; s.(4) <- 0x510e527f; s.(5) <- 0x9b05688c;
  s.(6) <- 0x1f83d9ab; s.(7) <- 0x5be0cd19;
  { s; buf = Bytes.create 64; fill = 0; total = 0 }

let feed_sub ctx b off len =
  if off < 0 || len < 0 || off > Bytes.length b - len then
    invalid_arg "Sha256.feed_sub";
  ctx.total <- ctx.total + len;
  let off = ref off and len = ref len in
  (* Top up a waiting block first. *)
  if ctx.fill > 0 then begin
    let n = min !len (64 - ctx.fill) in
    Bytes.blit b !off ctx.buf ctx.fill n;
    ctx.fill <- ctx.fill + n;
    off := !off + n;
    len := !len - n;
    if ctx.fill = 64 then begin
      blocks ctx.s ctx.buf 0 1;
      ctx.fill <- 0
    end
  end;
  (* Whole blocks are hashed where they lie, without a copy. *)
  if !len >= 64 then begin
    let n = !len / 64 in
    blocks ctx.s b !off n;
    off := !off + (n * 64);
    len := !len - (n * 64)
  end;
  if !len > 0 then begin
    Bytes.blit b !off ctx.buf ctx.fill !len;
    ctx.fill <- ctx.fill + !len
  end

(* The string is only read, so sharing it as bytes is safe. *)
let feed ctx str =
  feed_sub ctx (Bytes.unsafe_of_string str) 0 (String.length str)

(* The digest of everything fed so far.  The padding goes into a copy, so
   the context can be fed further or finished again. *)
let finish ctx =
  let c = { ctx with s = Array.copy ctx.s; buf = Bytes.copy ctx.buf } in
  (* 0x80, zeros up to 56 mod 64, then the bit count *)
  let plen = (if c.fill < 56 then 64 else 128) - c.fill in
  let tail = Bytes.make plen '\000' in
  Bytes.set tail 0 '\x80';
  Bytes.set_int64_be tail (plen - 8) (Int64.of_int (c.total * 8));
  feed_sub c tail 0 plen;
  let hex = "0123456789abcdef" in
  let out = Bytes.create 64 in
  for i = 0 to 7 do
    let w = c.s.(i) in
    for j = 0 to 7 do
      Bytes.set out ((i * 8) + j) hex.[(w lsr (28 - (4 * j))) land 15]
    done
  done;
  Bytes.unsafe_to_string out

let string str =
  let ctx = init () in
  feed ctx str;
  finish ctx

let file path =
  let ic = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () ->
      let ctx = init () in
      let buf = Bytes.create 65536 in
      let rec go () =
        let n = input ic buf 0 65536 in
        if n > 0 then begin
          feed_sub ctx buf 0 n;
          go ()
        end
      in
      go ();
      finish ctx)
