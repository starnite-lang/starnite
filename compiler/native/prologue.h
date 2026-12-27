/* SPDX-License-Identifier: GPL-3.0-or-later */
/* What the native backend puts in place of the C library's headers: the few types, limits and
   functions that the runtime's header and generated code name. Read once, for <stdint.h>. */
#ifndef STN_NATIVE_PROLOGUE
#define STN_NATIVE_PROLOGUE
typedef signed char int8_t;
typedef short int16_t;
typedef int int32_t;
typedef long int64_t;
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;
typedef unsigned long size_t;
typedef long ptrdiff_t;
typedef unsigned long uintptr_t;
typedef long intptr_t;
#define NULL ((void*)0)
#define INT8_MIN (-128)
#define INT16_MIN (-32768)
#define INT32_MIN (-2147483647 - 1)
#define INT64_MIN (-9223372036854775807L - 1)
#define INT8_MAX 127
#define INT16_MAX 32767
#define INT32_MAX 2147483647
#define INT64_MAX 9223372036854775807L
#define UINT8_MAX 255
#define UINT16_MAX 65535
#define UINT32_MAX 4294967295U
#define UINT64_MAX 18446744073709551615UL
#define SIZE_MAX 18446744073709551615UL
#define INT64_C(x) x ## L
#define UINT64_C(x) x ## UL
#define INT32_C(x) x
#define UINT32_C(x) x ## U
#define offsetof(t, m) __builtin_offsetof(t, m)
#define __x86_64__ 1
#define __SSE2__ 1
typedef __stn_v128 __m128i;
typedef __stn_v128 __m128i_u;
#define __GNUC__ 13
#define __OPTIMIZE__ 1
#define __ORDER_LITTLE_ENDIAN__ 1234
#define __ORDER_BIG_ENDIAN__ 4321
#define __BYTE_ORDER__ 1234
#define memory_order_relaxed 0
#define memory_order_acq_rel 4
#define atomic_fetch_add_explicit(p, v, o) __builtin_atomic_fetch_add_u32((uint32_t*)(p), (v))
#define atomic_fetch_sub_explicit(p, v, o) __builtin_atomic_fetch_sub_u32((uint32_t*)(p), (v))
#define INFINITY __builtin_inf()
#define NAN __builtin_nan()
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define signbit(x) __builtin_signbit(x)
typedef struct _IO_FILE FILE;
extern FILE* stdout;
extern FILE* stderr;
int fprintf(FILE* f, const char* format, ...);
int fflush(FILE* f);
void* memcpy(void* dst, const void* src, size_t n);
void* memmove(void* dst, const void* src, size_t n);
void* memset(void* dst, int c, size_t n);
int memcmp(const void* a, const void* b, size_t n);
size_t strlen(const char* s);
double sqrt(double x);
double floor(double x);
double ceil(double x);
double trunc(double x);
double round(double x);
double fabs(double x);
double pow(double x, double y);
double fmod(double x, double y);
double exp(double x);
double log(double x);
double log2(double x);
double log10(double x);
double sin(double x);
double cos(double x);
double tan(double x);
double atan(double x);
double atan2(double y, double x);
float sqrtf(float x);
float floorf(float x);
float ceilf(float x);
float truncf(float x);
float roundf(float x);
float fabsf(float x);
float fmodf(float x, float y);
float powf(float x, float y);
#endif
