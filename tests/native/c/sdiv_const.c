/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Division and remainder by constants, signed, and rotations: the native backend against the C compiler. */
#include <stdint.h>
int printf(const char*, ...);
#define D(n, k) __attribute__((noinline)) int64_t d##n(int64_t x) { return x / (k); } __attribute__((noinline)) int64_t r##n(int64_t x) { return x % (k); } \
  __attribute__((noinline)) int32_t e##n(int32_t x) { return x / (int32_t)(k); } __attribute__((noinline)) int32_t s##n(int32_t x) { return x % (int32_t)(k); }
D(0, 2) D(1, 3) D(2, 4) D(3, 5) D(4, 7) D(5, 10) D(6, 1000) D(7, -3) D(8, -7) D(9, 1024) D(10, 1000000007) D(11, -2) D(12, -1024) D(13, 641) D(14, 6) D(15, 125)
D(16, 0x40000000) D(17, 2147483647) D(18, -2147483647) D(19, 9) D(20, 25) D(21, 60) D(22, 3600)
__attribute__((noinline)) int64_t b0(int64_t x) { return x / 4294967296LL; } __attribute__((noinline)) int64_t b1(int64_t x) { return x % 4294967296LL; }
__attribute__((noinline)) int64_t b2(int64_t x) { return x / 1000000000000LL; } __attribute__((noinline)) int64_t b3(int64_t x) { return x % 1000000000000LL; }
__attribute__((noinline)) int64_t b4(int64_t x) { return x / 9223372036854775807LL; } __attribute__((noinline)) int64_t b5(int64_t x) { return x % -5000000000LL; }
__attribute__((noinline)) uint64_t rot(uint64_t x) { return (x << 13) | (x >> 51); }
__attribute__((noinline)) uint32_t rot32(uint32_t x) { return (x << 7) | (x >> 25); }
__attribute__((noinline)) int odd(int64_t x) { return x % 2 == 0; }
typedef int64_t (*F)(int64_t); typedef int32_t (*G)(int32_t);
int main(void) {
  F fs[] = { d0,r0,d1,r1,d2,r2,d3,r3,d4,r4,d5,r5,d6,r6,d7,r7,d8,r8,d9,r9,d10,r10,d11,r11,d12,r12,d13,r13,d14,r14,d15,r15,d16,r16,d17,r17,d18,r18,d19,r19,d20,r20,d21,r21,d22,r22,b0,b1,b2,b3,b4,b5 };
  G gs[] = { e0,s0,e1,s1,e2,s2,e3,s3,e4,s4,e5,s5,e6,s6,e7,s7,e8,s8,e9,s9,e10,s10,e11,s11,e12,s12,e13,s13,e14,s14,e15,s15,e16,s16,e17,s17,e18,s18,e19,s19,e20,s20,e21,s21,e22,s22 };
  uint64_t h = 1469598103934665603ULL; uint64_t seed = 88172645463325252ULL;
  int64_t special[] = { 0, 1, -1, 2, -2, 3, -3, 7, -7, 1000, -1000, INT64_MAX, INT64_MIN, INT64_MAX - 1, INT64_MIN + 1, 2147483647, -2147483648LL, 4294967296LL, -4294967296LL, 1023, 1024, 1025, -1023, -1024, -1025 };
  for (int it = 0; it < 200000; it++) {
    int64_t x;
    if (it < 25) x = special[it]; else { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; x = (int64_t)seed; if (it % 3 == 0) x >>= (seed & 63); }
    for (unsigned i = 0; i < sizeof fs / sizeof *fs; i++) h = (h ^ (uint64_t)fs[i](x)) * 1099511628211ULL;
    for (unsigned i = 0; i < sizeof gs / sizeof *gs; i++) h = (h ^ (uint64_t)(uint32_t)gs[i]((int32_t)x)) * 1099511628211ULL;
    h = (h ^ rot((uint64_t)x)) * 1099511628211ULL; h = (h ^ rot32((uint32_t)x)) * 1099511628211ULL; h += odd(x);
  }
  printf("%llu\n", (unsigned long long)h);
  return 0;
}
