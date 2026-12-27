/* SPDX-License-Identifier: GPL-3.0-or-later */
/* The SSE2 the runtime uses for its tables and strings. */
#include <stdint.h>
int printf(const char*, ...);
#include <emmintrin.h>
__attribute__((noinline)) unsigned match(const uint8_t* g, unsigned c) {
  __m128i grp = _mm_loadu_si128((const __m128i_u*)g);
  unsigned hits = (unsigned)_mm_movemask_epi8(_mm_cmpeq_epi8(grp, _mm_set1_epi8((char)(c & 0x7F))));
  unsigned unused = (unsigned)_mm_movemask_epi8(_mm_cmpeq_epi8(grp, _mm_set1_epi8((char)0xFF)));
  return hits | (unused << 16);
}
__attribute__((noinline)) int eq32(const uint8_t* a, const uint8_t* b) {
  __m128i first = _mm_cmpeq_epi8(_mm_loadu_si128((const __m128i_u*)a), _mm_loadu_si128((const __m128i_u*)b));
  __m128i last = _mm_cmpeq_epi8(_mm_loadu_si128((const __m128i_u*)(a + 16)), _mm_loadu_si128((const __m128i_u*)(b + 16)));
  last = _mm_and_si128(last, first);
  return (unsigned)_mm_movemask_epi8(last) == 0xffffu;
}
int main(void) {
  uint8_t buf[64]; uint8_t buf2[64]; uint64_t h = 7, seed = 88172645463325252ULL;
  for (int it = 0; it < 100000; it++) {
    for (int i = 0; i < 64; i++) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; buf[i] = (seed & 3) == 0 ? 0xFF : (uint8_t)(seed >> 8) & 0x83; buf2[i] = buf[i]; }
    if (it & 1) buf2[(seed >> 20) & 31] ^= 1;
    h = h * 1099511628211ULL + match(buf + (it & 15), (unsigned)(seed >> 40));
    h = h * 1099511628211ULL + (unsigned)eq32(buf, buf2);
  }
  printf("%llu\n", (unsigned long long)h);
  return 0;
}
