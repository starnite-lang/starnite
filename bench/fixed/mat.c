// SPDX-License-Identifier: GPL-3.0-or-later
// The matrix products of mat.stn in C: a struct of a 4 by 4 array, passed and returned by value.
#include <stdint.h>
#include <stdio.h>
#include <time.h>

typedef struct { double m[4][4]; } mat;

__attribute__((noinline))
static mat mul(mat a, mat b) {
    mat c;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double s = 0.0;
            for (int k = 0; k < 4; k++) s += a.m[i][k] * b.m[k][j];
            c.m[i][j] = s;
        }
    return c;
}

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(void) {
    long long rounds;
    if (scanf("%lld", &rounds) != 1) return 1;
    mat a = { { { 0 } } }, r = { { { 0 } } };
    for (int i = 0; i < 4; i++) {
        r.m[i][i] = 1.0;
        a.m[i][i] = 0.9999;
        a.m[i][(i + 1) % 4] = 0.0001;
    }
    int64_t t0 = now_ns();
    for (long long n = 0; n < rounds; n++) r = mul(r, a);
    int64_t t1 = now_ns();
    double sum = 0.0;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) sum += r.m[i][j];
    printf("%lld %.17g\n", (long long)(t1 - t0), sum);
    return 0;
}
