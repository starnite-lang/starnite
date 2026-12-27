/* SPDX-License-Identifier: GPL-3.0-or-later */
/* The counterparts in C of the cases of handlers.stn: a call through a function pointer with its
   context for an operation, setjmp and longjmp or a returned status for an arm that does not
   resume, a value made and released in a block for `with`, and the same call of lrand48. */
#define _DEFAULT_SOURCE
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NOINLINE __attribute__((noinline))

/* which function a pointer holds is settled when the program runs, as it is for a callback in a
   C program of any size: the compiler does not write the callee into the loop */
static int64_t other_total;
static void add_twice(void* ctx, int64_t x) { *(int64_t*)ctx += 2 * x; }
static int64_t get_other(void* ctx) { (void)ctx; return other_total; }
static void put_other(void* ctx, int64_t v) { (void)ctx; other_total = v; }
static int64_t give_double(void* ctx, int64_t x) { (void)ctx; return 2 * x; }

typedef void (*tick_fn)(void* ctx, int64_t x);
static NOINLINE void drive(int64_t n, tick_fn tick, void* ctx) { for (int64_t i = 0; i < n; i++) tick(ctx, i); }
static void add_to(void* ctx, int64_t x) { *(int64_t*)ctx += x; }

typedef struct { int64_t (*get)(void*); void (*put)(void*, int64_t); void* ctx; } counter;
static NOINLINE void count_up(int64_t n, const counter* c) { for (int64_t i = 0; i < n; i++) c->put(c->ctx, c->get(c->ctx) + i); }
static int64_t get_total(void* ctx) { return *(int64_t*)ctx; }
static void put_total(void* ctx, int64_t v) { *(int64_t*)ctx = v; }

typedef int64_t (*stop_fn)(void* ctx, int64_t x);
static NOINLINE int64_t deep3(int64_t x, stop_fn stop, void* ctx) { return stop(ctx, x) + 1; }
static NOINLINE int64_t deep2(int64_t x, stop_fn stop, void* ctx) { return deep3(x, stop, ctx) + 1; }
static NOINLINE int64_t deep1(int64_t x, stop_fn stop, void* ctx) { return deep2(x, stop, ctx) + 1; }
static int64_t give_back(void* ctx, int64_t x) { (void)ctx; return x; }
typedef struct { jmp_buf env; int64_t value; } escape;
static int64_t jump_out(void* ctx, int64_t x) { escape* e = (escape*)ctx; e->value = x; longjmp(e->env, 1); }

/* a failure as C usually has it: a status returned, the value through a pointer */
static NOINLINE int failing3(int64_t x, int64_t* out, int64_t* err) { if (x >= 0) { *err = x; return 1; } *out = x; return 0; }
static NOINLINE int failing2(int64_t x, int64_t* out, int64_t* err) { int64_t v; if (failing3(x, &v, err)) return 1; *out = v + 1; return 0; }
static NOINLINE int failing1(int64_t x, int64_t* out, int64_t* err) { int64_t v; if (failing2(x, &v, err)) return 1; *out = v + 1; return 0; }

typedef struct { int64_t id; } token;
static token make(int64_t id) { token t = { id }; return t; }
static int64_t peek(const token* t) { return t->id; }
static void done(token t) { (void)t; }

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    const char* which = argv[1];
    int64_t n = atoll(argv[2]), total = 0;
    int other = argc > 3;
    if (!strcmp(which, "op") || !strcmp(which, "closure")) drive(n, other ? add_twice : add_to, &total);
    else if (!strcmp(which, "state")) { counter c = { other ? get_other : get_total, other ? put_other : put_total, &total }; count_up(n, &c); }
    else if (!strcmp(which, "resume")) { stop_fn f = other ? give_double : give_back; for (int64_t i = 0; i < n; i++) total += deep1(i, f, 0); }
    else if (!strcmp(which, "abort")) {
        for (int64_t i = 0; i < n; i++) {
            escape e;
            if (setjmp(e.env) == 0) total += deep1(i, jump_out, &e); else total += e.value;
        }
    }
    else if (!strcmp(which, "fail")) {
        for (int64_t i = 0; i < n; i++) { int64_t v, err; if (failing1(i, &v, &err)) total += err; else total += v; }
    }
    else if (!strcmp(which, "with") || !strcmp(which, "manual")) {
        for (int64_t i = 0; i < n; i++) { token t = make(i); total += peek(&t); done(t); }
    }
    else if (!strcmp(which, "ffi")) { for (int64_t i = 0; i < n; i++) total += lrand48() % 128; }
    printf("%lld\n", (long long)total);
    return 0;
}
