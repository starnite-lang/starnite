/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Division and remainder by constants, unsigned: the native backend against the C compiler. */
#include <stdint.h>
int printf(const char*, ...);
#define D(n, k) __attribute__((noinline)) uint64_t d##n(uint64_t x) { return x / (k); } __attribute__((noinline)) uint64_t r##n(uint64_t x) { return x % (k); } \
  __attribute__((noinline)) uint32_t e##n(uint32_t x) { return x / (uint32_t)(k); } __attribute__((noinline)) uint32_t s##n(uint32_t x) { return x % (uint32_t)(k); }
D(0, 2u) D(1, 3u) D(2, 4u) D(3, 5u) D(4, 7u) D(5, 10u) D(6, 1000u) D(7, 4294967295u) D(8, 4294967293u) D(9, 1024u) D(10, 1000000007u) D(11, 2147483648u) D(12, 2147483649u) D(13, 641u) D(14, 6u) D(15, 125u)
D(16, 0x40000000u) D(17, 2147483647u) D(18, 14u) D(19, 9u) D(20, 25u) D(21, 60u) D(22, 3600u) D(23, 200000u) D(24, 50021u) D(25, 11u) D(26, 13u) D(27, 100u) D(28, 19u)
#define B(n, k) __attribute__((noinline)) uint64_t bd##n(uint64_t x) { return x / (k); } __attribute__((noinline)) uint64_t br##n(uint64_t x) { return x % (k); }
B(0, 4294967296ULL) B(1, 1000000000000ULL) B(2, 9223372036854775807ULL) B(3, 9223372036854775808ULL) B(4, 9223372036854775809ULL) B(5, 18446744073709551615ULL) B(6, 18446744073709551557ULL) B(7, 5000000000ULL) B(8, 0x100000001ULL) B(9, 6148914691236517205ULL)
typedef uint64_t (*F)(uint64_t); typedef uint32_t (*G)(uint32_t);
int main(void) {
  F fs[] = { d0,r0,d1,r1,d2,r2,d3,r3,d4,r4,d5,r5,d6,r6,d7,r7,d8,r8,d9,r9,d10,r10,d11,r11,d12,r12,d13,r13,d14,r14,d15,r15,d16,r16,d17,r17,d18,r18,d19,r19,d20,r20,d21,r21,d22,r22,d23,r23,d24,r24,d25,r25,d26,r26,d27,r27,d28,r28,
             bd0,br0,bd1,br1,bd2,br2,bd3,br3,bd4,br4,bd5,br5,bd6,br6,bd7,br7,bd8,br8,bd9,br9 };
  G gs[] = { e0,s0,e1,s1,e2,s2,e3,s3,e4,s4,e5,s5,e6,s6,e7,s7,e8,s8,e9,s9,e10,s10,e11,s11,e12,s12,e13,s13,e14,s14,e15,s15,e16,s16,e17,s17,e18,s18,e19,s19,e20,s20,e21,s21,e22,s22,e23,s23,e24,s24,e25,s25,e26,s26,e27,s27,e28,s28 };
  uint64_t h = 1469598103934665603ULL; uint64_t seed = 88172645463325252ULL;
  uint64_t special[] = { 0, 1, 2, 3, 6, 7, 8, 13, 14, 999, 1000, 1001, 0xFFFFFFFFull, 0x100000000ull, 0xFFFFFFFEull, 0x7FFFFFFFull, 0x80000000ull, 0x80000001ull, ~0ull, ~0ull - 1, 1ull << 63, (1ull << 63) - 1, (1ull << 63) + 1, 18446744073709551557ULL, 18446744073709551556ULL };
  for (int it = 0; it < 300000; it++) {
    uint64_t x;
    if (it < 25) x = special[it]; else { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; x = seed; if (it % 3 == 0) x >>= (seed & 63); if (it % 7 == 0) x = ~x >> (seed & 7); }
    for (unsigned i = 0; i < sizeof fs / sizeof *fs; i++) h = (h ^ fs[i](x)) * 1099511628211ULL;
    for (unsigned i = 0; i < sizeof gs / sizeof *gs; i++) h = (h ^ (uint64_t)gs[i]((uint32_t)x)) * 1099511628211ULL;
  }
  printf("%llu\n", (unsigned long long)h);
  return 0;
}
