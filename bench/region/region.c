/* The same as region.stn in C: the label is written into a buffer on the stack, the widths go in
   an array grown with realloc, the steps in a list of cells from malloc, and both are freed at the
   end of each number. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct step { int64_t n; struct step* rest; } step;

static int64_t path_score(int64_t start) {
    int64_t* widths = NULL; size_t len = 0, cap = 0;
    step* path = NULL;
    int64_t n = start;
    char label[64];
    while (n != 1) {
        int k = snprintf(label, sizeof label, "step %lld of %lld", (long long)n, (long long)start);
        if (len == cap) { cap = cap ? cap * 2 : 8; widths = realloc(widths, cap * sizeof *widths); if (!widths) abort(); }
        widths[len++] = k;
        step* s = malloc(sizeof *s);
        if (!s) abort();
        s->n = n; s->rest = path; path = s;
        n = n % 2 == 0 ? n / 2 : 3 * n + 1;
    }
    int64_t w = 0, top = 0;
    for (size_t i = 0; i < len; i++) w += widths[i];
    for (step* p = path; p; p = p->rest) if (p->n > top) top = p->n;
    free(widths);
    while (path) { step* r = path->rest; free(path); path = r; }
    return top % 1000 + w % 1000 + (int64_t)len;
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
