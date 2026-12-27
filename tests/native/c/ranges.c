/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Overflow checks that ranges remove, and an addition folded into an address at the edge of what a displacement holds. */
#include <stdint.h>
int printf(const char*, ...);
void abort(void);
__attribute__((noinline)) int64_t f(int64_t n, int64_t* out) {
  int64_t x = 12345;
  for (int64_t i = 0; i < n; i++) {
    int64_t t; if (__builtin_mul_overflow(x, 1103515245L, &t)) abort();
    int64_t u; if (__builtin_add_overflow(t, 12345L, &u)) abort();
    x = u % 2147483648L;
    int64_t v; if (__builtin_sub_overflow(x, 1073741824L, &v)) abort();
    int64_t w; if (__builtin_mul_overflow(v, 256L, &w)) abort();
    out[i & 7] = w;
  }
  return x;
}
int main(void) { int64_t o[8]; int64_t x = f(20000, o); printf("%ld %ld %ld\n", x, o[0], o[7]); return 0; }
