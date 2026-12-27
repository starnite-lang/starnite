(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* SHA-256 (FIPS 180-4).

   The arithmetic is done on unboxed Int64 values inside two long functions
   with no calls in them, so ocamlopt keeps every word in a register and
   nothing is allocated.  A 32-bit word x is carried "doubled", as
   x | x << 32: then a plain shift right by n has the rotation of x by n in
   its low 32 bits.  Bits above 31 of any other value are junk that only
   travels upwards in the sums, and each sum is cut back to 32 bits when it
   is doubled again.

   The 64 rounds are written out, as the compiler does not unroll loops and
   a loop would keep the eight words in memory. *)

let ( +: ) = Int64.add
let ( ^: ) = Int64.logxor
let ( &: ) = Int64.logand
let ( |: ) = Int64.logor
let ( >>: ) = Int64.shift_right_logical
let ( <<: ) = Int64.shift_left

let[@inline] dbl x = (x <<: 32) |: (x &: 0xFFFFFFFFL)

(* The array holds ints, so a doubled word loses its top bit there.  No shift
   used here reaches it. *)
let[@inline] w s i = Int64.of_int (Array.unsafe_get s i)

type ctx = {
  s : int array;        (* 0..7: the state; 8..71: the schedule, doubled *)
  buf : Bytes.t;        (* a block that is not full yet *)
  mutable fill : int;   (* bytes waiting in [buf] *)
  mutable total : int;  (* bytes fed so far *)
}

(* One schedule word.  [y] is the word two places back, doubled. *)
let[@inline] sch s i y =
  let x = w s (i - 15) in
  let v =
    dbl
      (w s (i - 16) +: w s (i - 7)
       +: ((x >>: 7) ^: (x >>: 18) ^: ((x &: 0xFFFFFFFFL) >>: 3))
       +: ((y >>: 17) ^: (y >>: 19) ^: ((y &: 0xFFFFFFFFL) >>: 10)))
  in
  Array.unsafe_set s i (Int64.to_int v);
  v

(* Fill s.(8..71) from the 64 bytes at [off].  The caller has checked the
   range; the array indices come from these loops alone. *)
let schedule s (src : Bytes.t) off =
  for i = 0 to 7 do
    let x = Bytes.get_int64_be src (off + (8 * i)) in
    Array.unsafe_set s ((2 * i) + 8) (Int64.to_int (dbl (x >>: 32)));
    Array.unsafe_set s ((2 * i) + 9) (Int64.to_int (dbl x))
  done;
  (* The two newest words stay in registers, so one word does not have to
     wait for the store of another. *)
  let p = ref (w s 22) and q = ref (w s 23) in
  let i = ref 24 in
  while !i < 72 do
    p := sch s (!i + 0) !p;
    q := sch s (!i + 1) !q;
    p := sch s (!i + 2) !p;
    q := sch s (!i + 3) !q;
    p := sch s (!i + 4) !p;
    q := sch s (!i + 5) !q;
    p := sch s (!i + 6) !p;
    q := sch s (!i + 7) !q;
    i := !i + 8
  done

(* The part of a round that depends on e: h + k + w + Sigma1 e + Ch e f g.
   [kw] is added to h first, as neither waits for the round before. *)
let[@inline] t1 e f g h kw =
  (h +: kw) +: (((e >>: 6) ^: (e >>: 11) ^: (e >>: 25)) +: (g ^: (e &: (f ^: g))))

(* Sigma0 a + Maj a b c *)
let[@inline] t2 a b c =
  ((a >>: 2) ^: (a >>: 13) ^: (a >>: 22)) +: ((a &: b) |: (c &: (a |: b)))

(* The 64 rounds over the schedule in s.(8..71).  The eight names keep their
   place and the roles move round them: each round makes a new e in the name
   that held d and a new a in the name that held h. *)
let rounds s =
  let a = dbl (w s 0) and b = dbl (w s 1) and c = dbl (w s 2)
  and d = dbl (w s 3) and e = dbl (w s 4) and f = dbl (w s 5)
  and g = dbl (w s 6) and h = dbl (w s 7) in
  let t = t1 e f g h (0x428a2f98L +: w s 8) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0x71374491L +: w s 9) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0xb5c0fbcfL +: w s 10) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0xe9b5dba5L +: w s 11) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x3956c25bL +: w s 12) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0x59f111f1L +: w s 13) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x923f82a4L +: w s 14) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0xab1c5ed5L +: w s 15) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0xd807aa98L +: w s 16) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0x12835b01L +: w s 17) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0x243185beL +: w s 18) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0x550c7dc3L +: w s 19) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x72be5d74L +: w s 20) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0x80deb1feL +: w s 21) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x9bdc06a7L +: w s 22) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0xc19bf174L +: w s 23) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0xe49b69c1L +: w s 24) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0xefbe4786L +: w s 25) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0x0fc19dc6L +: w s 26) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0x240ca1ccL +: w s 27) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x2de92c6fL +: w s 28) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0x4a7484aaL +: w s 29) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x5cb0a9dcL +: w s 30) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0x76f988daL +: w s 31) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0x983e5152L +: w s 32) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0xa831c66dL +: w s 33) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0xb00327c8L +: w s 34) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0xbf597fc7L +: w s 35) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0xc6e00bf3L +: w s 36) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0xd5a79147L +: w s 37) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x06ca6351L +: w s 38) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0x14292967L +: w s 39) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0x27b70a85L +: w s 40) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0x2e1b2138L +: w s 41) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0x4d2c6dfcL +: w s 42) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0x53380d13L +: w s 43) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x650a7354L +: w s 44) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0x766a0abbL +: w s 45) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x81c2c92eL +: w s 46) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0x92722c85L +: w s 47) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0xa2bfe8a1L +: w s 48) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0xa81a664bL +: w s 49) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0xc24b8b70L +: w s 50) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0xc76c51a3L +: w s 51) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0xd192e819L +: w s 52) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0xd6990624L +: w s 53) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0xf40e3585L +: w s 54) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0x106aa070L +: w s 55) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0x19a4c116L +: w s 56) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0x1e376c08L +: w s 57) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0x2748774cL +: w s 58) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0x34b0bcb5L +: w s 59) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x391c0cb3L +: w s 60) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0x4ed8aa4aL +: w s 61) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0x5b9cca4fL +: w s 62) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0x682e6ff3L +: w s 63) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let t = t1 e f g h (0x748f82eeL +: w s 64) in
  let d = dbl (d +: t) and h = dbl (t +: t2 a b c) in
  let t = t1 d e f g (0x78a5636fL +: w s 65) in
  let c = dbl (c +: t) and g = dbl (t +: t2 h a b) in
  let t = t1 c d e f (0x84c87814L +: w s 66) in
  let b = dbl (b +: t) and f = dbl (t +: t2 g h a) in
  let t = t1 b c d e (0x8cc70208L +: w s 67) in
  let a = dbl (a +: t) and e = dbl (t +: t2 f g h) in
  let t = t1 a b c d (0x90befffaL +: w s 68) in
  let h = dbl (h +: t) and d = dbl (t +: t2 e f g) in
  let t = t1 h a b c (0xa4506cebL +: w s 69) in
  let g = dbl (g +: t) and c = dbl (t +: t2 d e f) in
  let t = t1 g h a b (0xbef9a3f7L +: w s 70) in
  let f = dbl (f +: t) and b = dbl (t +: t2 c d e) in
  let t = t1 f g h a (0xc67178f2L +: w s 71) in
  let e = dbl (e +: t) and a = dbl (t +: t2 b c d) in
  let m = 0xFFFFFFFFL in
  s.(0) <- Int64.to_int ((w s 0 +: a) &: m);
  s.(1) <- Int64.to_int ((w s 1 +: b) &: m);
  s.(2) <- Int64.to_int ((w s 2 +: c) &: m);
  s.(3) <- Int64.to_int ((w s 3 +: d) &: m);
  s.(4) <- Int64.to_int ((w s 4 +: e) &: m);
  s.(5) <- Int64.to_int ((w s 5 +: f) &: m);
  s.(6) <- Int64.to_int ((w s 6 +: g) &: m);
  s.(7) <- Int64.to_int ((w s 7 +: h) &: m)

let block s src off =
  schedule s src off;
  rounds s

let init () =
  let s = Array.make 72 0 in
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
      block ctx.s ctx.buf 0;
      ctx.fill <- 0
    end
  end;
  (* Whole blocks are hashed where they lie, without a copy. *)
  while !len >= 64 do
    block ctx.s b !off;
    off := !off + 64;
    len := !len - 64
  done;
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
