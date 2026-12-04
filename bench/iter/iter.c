// SPDX-License-Identifier: GPL-3.0-or-later
// The sums of iter.stn in C, two ways: as the loops they stand for (loop, loop3), and as
// iterators made of a struct with a pointer to its next function, one call through a pointer per
// value and stage, with the test and the product of iter3 behind pointers to functions too
// (iter-dyn, iter3-dyn), which is what an Iter[T] is. Every sum is checked, as Starnite's is.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void overflow(void) { fputs("overflow\n", stderr); exit(1); }
static int64_t add(int64_t a, int64_t b) { int64_t r; if (__builtin_add_overflow(a, b, &r)) overflow(); return r; }
static int64_t mul(int64_t a, int64_t b) { int64_t r; if (__builtin_mul_overflow(a, b, &r)) overflow(); return r; }

typedef struct Iter { int (*next)(struct Iter*, int64_t*); } Iter;
typedef struct { Iter it; int64_t i, to; } Count;
typedef struct { Iter it; Iter* in; int (*keep)(int64_t); } Filter;
typedef struct { Iter it; Iter* in; int64_t (*f)(int64_t); } Map;

static int count_next(Iter* it, int64_t* out) {
    Count* c = (Count*)it;
    if (c->i >= c->to) return 0;
    *out = c->i++;
    return 1;
}
static int filter_next(Iter* it, int64_t* out) {
    Filter* f = (Filter*)it;
    while (f->in->next(f->in, out)) if (f->keep(*out)) return 1;
    return 0;
}
static int map_next(Iter* it, int64_t* out) {
    Map* m = (Map*)it;
    int64_t x;
    if (!m->in->next(m->in, &x)) return 0;
    *out = m->f(x);
    return 1;
}
static Iter* count(int64_t from, int64_t to) {
    Count* c = malloc(sizeof *c); c->it.next = count_next; c->i = from; c->to = to; return &c->it;
}
static Iter* filter(Iter* in, int (*keep)(int64_t)) {
    Filter* f = malloc(sizeof *f); f->it.next = filter_next; f->in = in; f->keep = keep; return &f->it;
}
static Iter* map(Iter* in, int64_t (*fn)(int64_t)) {
    Map* m = malloc(sizeof *m); m->it.next = map_next; m->in = in; m->f = fn; return &m->it;
}
static int third(int64_t x) { return x % 3 == 0; }
static int64_t twice(int64_t x) { return mul(x, 2); }

int main(void) {
    char which[32] = { 0 };
    if (!fgets(which, sizeof which, stdin)) return 1;
    which[strcspn(which, "\r\n ")] = 0;
    int64_t sum = 0;
    for (int64_t r = 0; r < 20; r++) {
        if (!strcmp(which, "loop")) {
            for (int64_t i = 0; i < 10000000; i++) sum = add(sum, add(i, r));
        } else if (!strcmp(which, "loop3")) {
            for (int64_t i = 0; i < 10000000; i++) if (i % 3 == 0) sum = add(sum, add(mul(i, 2), r));
        } else if (!strcmp(which, "iter-dyn")) {
            Iter* it = count(0, 10000000);
            int64_t x;
            while (it->next(it, &x)) sum = add(sum, add(x, r));
            free(it);
        } else if (!strcmp(which, "iter3-dyn")) {
            Iter* c = count(0, 10000000);
            Iter* f = filter(c, third);
            Iter* it = map(f, twice);
            int64_t x;
            while (it->next(it, &x)) sum = add(sum, add(x, r));
            free(it); free(f); free(c);
        } else {
            fputs("unknown case\n", stderr);
            return 2;
        }
    }
    printf("%lld\n", (long long)sum);
    return 0;
}
