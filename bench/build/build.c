/* The same as build.stn in C: each cell of the list is allocated with malloc and freed when the
   list is let go. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct step { int64_t n; struct step* rest; } step;

static int64_t path_score(int64_t start) {
    step* path = NULL;
    int64_t n = start;
    while (n != 1) {
        step* s = malloc(sizeof *s);
        if (!s) abort();
        s->n = n; s->rest = path; path = s;
        n = n % 2 == 0 ? n / 2 : 3 * n + 1;
    }
    int64_t top = 0, len = 0;
    for (step* p = path; p; p = p->rest) { if (p->n > top) top = p->n; len++; }
    while (path) { step* r = path->rest; free(path); path = r; }
    return top % 1000 + len;
}

int main(void) {
    long long count;
    if (scanf("%lld", &count) != 1) return 1;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    int64_t total = 0;
    for (int64_t i = 1; i <= count; i++) total += path_score(i);
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%lld %lld\n", (long long)((b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec)), (long long)total);
    return 0;
}
