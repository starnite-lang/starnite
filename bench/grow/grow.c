/* grow.stn in C: a buffer from malloc that doubles with realloc, freed after each number */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static int64_t path_score(int64_t start) {
    int64_t cap = 8, len = 0;
    int64_t* path = malloc(cap * sizeof *path);
    int64_t n = start;
    while (n != 1) {
        if (len == cap) { cap *= 2; path = realloc(path, cap * sizeof *path); }
        path[len++] = n;
        n = n % 2 == 0 ? n / 2 : 3 * n + 1;
    }
    int64_t top = 0;
    for (int64_t i = 0; i < len; i++) if (path[i] > top) top = path[i];
    free(path);
    return top % 1000 + len;
}

int main(void) {
    long count;
    if (scanf("%ld", &count) != 1) return 1;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    int64_t total = 0;
    for (int64_t i = 1; i <= count; i++) total += path_score(i);
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%lld %lld\n", (long long)((b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec)), (long long)total);
    return 0;
}
