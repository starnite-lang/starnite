// SPDX-License-Identifier: GPL-3.0-or-later
// The compression function of SHA-256 (FIPS 180-4), for pkg/sha256.ml. Hashing is what a fetch,
// a publish and a verify spend their time on, and this loop in C is more than twice as fast as
// the same loop in OCaml, whose 32-bit words have to be carried in 64-bit ones.
//
// The state is an OCaml array of eight integers, each a 32-bit word; the blocks are read from an
// OCaml byte string that the caller has checked the range of. Nothing is allocated and no OCaml
// code is called, so the function is declared [@@noalloc].
#include <stdint.h>
#include <caml/mlvalues.h>

static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

value stn_sha256_blocks(value state, value data, value voff, value vcount) {
    const unsigned char *p = (const unsigned char *)Bytes_val(data) + Long_val(voff);
    long count = Long_val(vcount);
    uint32_t h[8], w[64];
    for (int i = 0; i < 8; i++) h[i] = (uint32_t)Long_val(Field(state, i));
    while (count-- > 0) {
        // the words of a block are big-endian whatever the machine is
        for (int i = 0; i < 16; i++, p += 4)
            w[i] = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        // one round; the eight words change places in its arguments, not in memory
#define ROUND(a, b, c, d, e, f, g, h, i)                                                            \
    do {                                                                                            \
        uint32_t t1 = (h) + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((g) ^ ((e) & ((f) ^ (g)))) + K[i] + w[i]; \
        (d) += t1;                                                                                  \
        (h) = t1 + (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + (((a) & (b)) | ((c) & ((a) | (b))));     \
    } while (0)
        for (int i = 0; i < 64; i += 8) {
            ROUND(a, b, c, d, e, f, g, hh, i);
            ROUND(hh, a, b, c, d, e, f, g, i + 1);
            ROUND(g, hh, a, b, c, d, e, f, i + 2);
            ROUND(f, g, hh, a, b, c, d, e, i + 3);
            ROUND(e, f, g, hh, a, b, c, d, i + 4);
            ROUND(d, e, f, g, hh, a, b, c, i + 5);
            ROUND(c, d, e, f, g, hh, a, b, i + 6);
            ROUND(b, c, d, e, f, g, hh, a, i + 7);
        }
#undef ROUND
        h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    // integers, not pointers: stored without telling the collector
    for (int i = 0; i < 8; i++) Field(state, i) = Val_long((long)h[i]);
    return Val_unit;
}
