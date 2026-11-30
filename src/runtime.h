#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <errno.h>
#include <time.h>
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
// std::panic::catch_unwind: a stack of landing pads; a panic inside one unwinds (longjmp) to it
// heap memory for one value: malloc's 16-byte alignment, or aligned_alloc for over-aligned types (repr(align))
static inline void* fl_alloc(size_t size, size_t align) {
    if (size == 0) size = 1;
    if (align <= 16) return malloc(size);
    return aligned_alloc(align, (size + align - 1) / align * align);
}

// Rc / Arc boxes: a (mark, strong count, weak count) header before the value.
#define FL_RC_MARK 0x52635f666c696e74ULL
static inline void* fl_rc_alloc(size_t size, size_t align) {
    size_t h = align > 32 ? align : 32;
    char* b = (char*)fl_alloc(size + h, h) + h;
    ((uint64_t*)b)[-3] = FL_RC_MARK;
    ((int64_t*)b)[-2] = 1;
    ((int64_t*)b)[-1] = 0;
    return b;
}
// uncounted shared block with a zeroed header (channels), so reading the mark word is always in bounds
static inline void* fl_rc_uncounted_alloc(size_t size, size_t align) {
    size_t h = align > 32 ? align : 32;
    char* b = (char*)fl_alloc(size + h, h) + h;
    memset(b - h, 0, size + h);
    return b;
}
static inline void fl_rc_inc(const void* p) {
    if (p && ((const uint64_t*)p)[-3] == FL_RC_MARK) __atomic_add_fetch(&((int64_t*)p)[-2], 1, __ATOMIC_RELAXED);
}
// one strong owner less: true when it was the last (the contents are then dropped, once)
static inline int fl_rc_dec(const void* p) {
    return p && ((const uint64_t*)p)[-3] == FL_RC_MARK && __atomic_sub_fetch(&((int64_t*)p)[-2], 1, __ATOMIC_ACQ_REL) == 0;
}
static inline void fl_weak_inc(const void* p) {
    if (p && ((const uint64_t*)p)[-3] == FL_RC_MARK) __atomic_add_fetch(&((int64_t*)p)[-1], 1, __ATOMIC_RELAXED);
}
static inline void fl_weak_dec(const void* p) {
    if (p && ((const uint64_t*)p)[-3] == FL_RC_MARK) __atomic_sub_fetch(&((int64_t*)p)[-1], 1, __ATOMIC_ACQ_REL);
}
static inline int fl_weak_upgrade(const void* p) {
    if (!p || ((const uint64_t*)p)[-3] != FL_RC_MARK) return 0;
    int64_t* sp = &((int64_t*)p)[-2];
    int64_t cur = __atomic_load_n(sp, __ATOMIC_RELAXED);
    while (cur > 0) {
        if (__atomic_compare_exchange_n(sp, &cur, cur + 1, 1, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return 1;
    }
    return 0;
}
static inline uint64_t fl_rc_strong(const void* p) {
    return (p && ((const uint64_t*)p)[-3] == FL_RC_MARK) ? (uint64_t)__atomic_load_n(&((const int64_t*)p)[-2], __ATOMIC_RELAXED) : 0;
}
static inline uint64_t fl_rc_weak(const void* p) {
    return (p && ((const uint64_t*)p)[-3] == FL_RC_MARK) ? (uint64_t)__atomic_load_n(&((const int64_t*)p)[-1], __ATOMIC_RELAXED) : 0;
}
static inline uint64_t fl_weak_weak(const void* p) {
    if (!p || ((const uint64_t*)p)[-3] != FL_RC_MARK) return 0;
    if (__atomic_load_n(&((const int64_t*)p)[-2], __ATOMIC_RELAXED) == 0) return 0;
    return (uint64_t)__atomic_load_n(&((const int64_t*)p)[-1], __ATOMIC_RELAXED);
}
static inline int fl_rc_try_unwrap(const void* p) {
    if (!p || ((const uint64_t*)p)[-3] != FL_RC_MARK) return 0;
    int64_t cur = 1;
    return __atomic_compare_exchange_n(&((int64_t*)p)[-2], &cur, 0, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
}
static inline int fl_rc_is_unique(const void* p) {
    return p && ((const uint64_t*)p)[-3] == FL_RC_MARK
        && __atomic_load_n(&((const int64_t*)p)[-2], __ATOMIC_ACQUIRE) == 1
        && __atomic_load_n(&((const int64_t*)p)[-1], __ATOMIC_ACQUIRE) == 0;
}

static __thread jmp_buf fl_catch_bufs[32];
static __thread int fl_catch_depth;
__attribute__((noreturn, cold)) static void fl_panic(const char* m) { fflush(stdout); fprintf(stderr, "thread 'main' panicked:\n%s\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n", m); if (fl_catch_depth > 0) longjmp(fl_catch_bufs[--fl_catch_depth], 1); exit(101); }
static inline uint64_t fl_idx(uint64_t i, uint64_t n) { if (i >= n) { char b[112]; snprintf(b, sizeof b, "index out of bounds: the len is %llu but the index is %llu", (unsigned long long)n, (unsigned long long)i); fl_panic(b); } return i; }
static void fl_f64(char* b, size_t n, double v, int dbg) {
  if (isnan(v)) { snprintf(b, n, "NaN"); return; }
  if (isinf(v)) { snprintf(b, n, v < 0 ? "-inf" : "inf"); return; }
  if (v == floor(v) && fabs(v) < 1e17) { snprintf(b, n, dbg ? "%.0f.0" : "%.0f", v); if (v == 0 && signbit(v)) snprintf(b, n, dbg ? "-0.0" : "-0"); return; }
  for (int p = 1; p <= 17; p++) { snprintf(b, n, "%.*g", p, v); if (strtod(b, 0) == v) break; }
  if (strchr(b, 'e')) { snprintf(b, n, "%.20f", v); char* e = b + strlen(b) - 1; while (*e == '0') *e-- = 0; if (*e == '.') *e = 0; }
}
// f32 like Rust: the shortest digits that read back as the same f32, written out positionally
static void fl_f32(char* b, size_t n, float v, int dbg) {
  if (isnan(v)) { snprintf(b, n, "NaN"); return; }
  if (isinf(v)) { snprintf(b, n, v < 0 ? "-inf" : "inf"); return; }
  if (v == 0) { snprintf(b, n, signbit(v) ? (dbg ? "-0.0" : "-0") : (dbg ? "0.0" : "0")); return; }
  char e[64]; int p;
  for (p = 1; p <= 9; p++) { snprintf(e, sizeof e, "%.*e", p - 1, (double)v); if (strtof(e, 0) == v) break; }
  char dig[16]; int nd = 0, neg = 0; const char* q = e; if (*q == '-') { neg = 1; q++; }
  for (; *q && *q != 'e'; q++) if (*q >= '0' && *q <= '9') dig[nd++] = *q;
  while (nd > 1 && dig[nd - 1] == '0') nd--;
  int ex = atoi(q + 1); char* o = b; if (neg) *o++ = '-';
  if (dbg && (ex < -4 || ex >= 16)) { *o++ = dig[0]; if (nd > 1) { *o++ = '.'; for (int i = 1; i < nd; i++) *o++ = dig[i]; } sprintf(o, "e%d", ex); return; }
  if (ex >= 0) { for (int i = 0; i <= ex || i < nd; i++) { if (i == ex + 1) *o++ = '.'; *o++ = i < nd ? dig[i] : '0'; } if (nd <= ex + 1 && dbg) { *o++ = '.'; *o++ = '0'; } }
  else { *o++ = '0'; *o++ = '.'; for (int i = 0; i < -ex - 1; i++) *o++ = '0'; for (int i = 0; i < nd; i++) *o++ = dig[i]; }
  *o = 0; (void)n;
}
typedef __int128 fl_i128;
typedef unsigned __int128 fl_u128;
static void fl_fmt128(char* b, fl_u128 v, int sgn, int plus) {
  char t[48]; int n = 0, neg = sgn && (fl_i128)v < 0; if (neg) v = (fl_u128)(-(fl_i128)v);
  do { t[n++] = '0' + (int)(v % 10); v /= 10; } while (v);
  int k = 0; if (neg) b[k++] = '-'; else if (plus) b[k++] = '+';
  while (n) b[k++] = t[--n]; b[k] = 0;
}
static int fl_utf8(char* b, uint32_t c) {
  if (c < 0x80) { b[0] = c; b[1] = 0; return 1; }
  if (c < 0x800) { b[0] = 0xC0 | (c >> 6); b[1] = 0x80 | (c & 63); b[2] = 0; return 2; }
  if (c < 0x10000) { b[0] = 0xE0 | (c >> 12); b[1] = 0x80 | ((c >> 6) & 63); b[2] = 0x80 | (c & 63); b[3] = 0; return 3; }
  b[0] = 0xF0 | (c >> 18); b[1] = 0x80 | ((c >> 12) & 63); b[2] = 0x80 | ((c >> 6) & 63); b[3] = 0x80 | (c & 63); b[4] = 0; return 4;
}
static uint32_t fl_utf8_next(const char** p) {
  const unsigned char* s = (const unsigned char*)*p; uint32_t c = s[0]; int n = 1;
  if (c >= 0xF0) { c = ((c & 7) << 18) | ((s[1] & 63) << 12) | ((s[2] & 63) << 6) | (s[3] & 63); n = 4; }
  else if (c >= 0xE0) { c = ((c & 15) << 12) | ((s[1] & 63) << 6) | (s[2] & 63); n = 3; }
  else if (c >= 0xC0) { c = ((c & 31) << 6) | (s[1] & 63); n = 2; }
  *p += n; return c;
}
static size_t fl_chars(const char* s) { size_t n = 0; for (; *s; s++) if ((*s & 0xC0) != 0x80) n++; return n; }
static void fl_out(FILE* f, const char* s, int width, char align, char fill, int numeric) {
  int len = (int)fl_chars(s); int pad = width > len ? width - len : 0;
  if (fill == '0' && numeric) { if (*s == '-' || *s == '+') { fputc(*s, f); s++; } for (int i = 0; i < pad; i++) fputc('0', f); fputs(s, f); return; }
  int left = 0, right = 0;
  if (align == '<' || (align == 0 && !numeric)) right = pad; else if (align == '^') { left = pad / 2; right = pad - left; } else left = pad;
  for (int i = 0; i < left; i++) fputc(fill ? fill : ' ', f); fputs(s, f); for (int i = 0; i < right; i++) fputc(fill ? fill : ' ', f);
}
static void fl_dbg_str(FILE* f, const char* s) { fputc('"', f); for (; *s; s++) { if (*s == '"' || *s == '\\') { fputc('\\', f); fputc(*s, f); } else if (*s == '\n') fputs("\\n", f); else if (*s == '\t') fputs("\\t", f); else fputc(*s, f); } fputc('"', f); }
static void fl_dbg_char(FILE* f, uint32_t c) { char b[8]; fputc('\'', f); if (c == '\'') fputs("\\'", f); else if (c == '\n') fputs("\\n", f); else if (c == '\\') fputs("\\\\", f); else { fl_utf8(b, c); fputs(b, f); } fputc('\'', f); }
#define FL_SAT(T, LO, HI, v) ({ double __v = (v); __v != __v ? (T)0 : __v <= (double)(LO) ? (T)(LO) : __v >= (double)(HI) ? (T)(HI) : (T)__v; })
static char fl_unit;
#define FL_MAXU(a, b) ((a) > (b) ? (a) : (b))
#define FL_MINU(a, b) ((a) < (b) ? (a) : (b))
#define FL_UNITV(x) ((void)(x), (char)0)
static inline int fl_sgn(int x) { return (x > 0) - (x < 0); }
typedef struct fl_string { char* p; uint64_t len, cap; } fl_string;
static void fl_str_reserve(fl_string* s, uint64_t extra) {
  if (s->len + extra + 1 <= s->cap) return;
  uint64_t c = s->cap ? s->cap * 2 : 16; while (c < s->len + extra + 1) c *= 2;
  if (s->cap) { s->p = realloc(s->p, c); s->cap = c; return; } /* an owned buffer grows in place */
  char* n = malloc(c); if (s->len) memcpy(n, s->p, s->len); n[s->len] = 0; s->p = n; s->cap = c; /* cap 0: static or borrowed text */
}
static fl_string fl_str_from(const char* t, uint64_t n) { fl_string r; r.cap = n + 1; r.p = malloc(r.cap); memcpy(r.p, t, n); r.p[n] = 0; r.len = n; return r; }
static fl_string fl_str_new(void) { fl_string r = { (char*)"", 0, 0 }; return r; }
static void fl_str_push_str(fl_string* s, const char* t, uint64_t n) { fl_str_reserve(s, n); memcpy(s->p + s->len, t, n); s->len += n; s->p[s->len] = 0; }
static void fl_str_push(fl_string* s, uint32_t c) { char b[8]; int n = fl_utf8(b, c); fl_str_push_str(s, b, n); }
static const char* fl_substr(const char* s, uint64_t a, uint64_t b) {
  uint64_t n = strlen(s); if (a > b || b > n) { char m[128]; snprintf(m, sizeof m, "byte index %llu is out of bounds of string of length %llu", (unsigned long long)(b > n ? b : a), (unsigned long long)n); fl_panic(m); }
  char* r = malloc(b - a + 1); memcpy(r, s + a, b - a); r[b - a] = 0; return r;
}
static const char* fl_trim(const char* s, int left, int right) {
  const char* a = s; if (left) while (*a == ' ' || (*a >= 9 && *a <= 13)) a++;
  const char* e = a + strlen(a); if (right) while (e > a && (e[-1] == ' ' || (e[-1] >= 9 && e[-1] <= 13))) e--;
  char* r = malloc(e - a + 1); memcpy(r, a, e - a); r[e - a] = 0; return r;
}
static uint32_t fl_case(uint32_t c, int upper) {
  if (upper) {
    if (c >= 'a' && c <= 'z') return c - 32;
    if ((c >= 0xE0 && c <= 0xFE && c != 0xF7)) return c - 32;
    if (c == 0xFF) return 0x178;
    if (c >= 0x100 && c <= 0x17F && c != 0x130 && c != 0x131 && c != 0x138 && c != 0x149 && c != 0x17F) { if ((c >= 0x139 && c <= 0x148) || (c >= 0x179 && c <= 0x17E)) return (c & 1) ? c : c - 1; return (c & 1) ? c - 1 : c; }
    if (c >= 0x3B1 && c <= 0x3C9 && c != 0x3C2) return c - 32;
    if (c >= 0x430 && c <= 0x44F) return c - 32;
    if (c >= 0x450 && c <= 0x45F) return c - 80;
  } else {
    if (c >= 'A' && c <= 'Z') return c + 32;
    if ((c >= 0xC0 && c <= 0xDE && c != 0xD7)) return c + 32;
    if (c == 0x178) return 0xFF;
    if (c >= 0x100 && c <= 0x17F && c != 0x130 && c != 0x131 && c != 0x138 && c != 0x149 && c != 0x17F) { if ((c >= 0x139 && c <= 0x148) || (c >= 0x179 && c <= 0x17E)) return (c & 1) ? c + 1 : c; return (c & 1) ? c : c + 1; }
    if (c >= 0x391 && c <= 0x3A9 && c != 0x3A2) return c + 32;
    if (c >= 0x410 && c <= 0x42F) return c + 32;
    if (c >= 0x400 && c <= 0x40F) return c + 80;
  }
  return c;
}
static fl_string fl_str_map(const char* s, int upper) { fl_string r = fl_str_from("", 0); for (const char* q = s; *q; ) fl_str_push(&r, fl_case(fl_utf8_next(&q), upper)); return r; }
static fl_string fl_str_map_ascii(const char* s, int upper) { fl_string r = fl_str_from(s, strlen(s)); for (char* p = r.p; *p; p++) { if (upper && *p >= 'a' && *p <= 'z') *p -= 32; if (!upper && *p >= 'A' && *p <= 'Z') *p += 32; } return r; }
static fl_string fl_str_replace(const char* s, const char* a, const char* b) {
  fl_string r = fl_str_new(); size_t na = strlen(a), nb = strlen(b);
  if (!na) { fl_str_push_str(&r, s, strlen(s)); return r; }
  for (const char* p = s; *p; ) { if (strncmp(p, a, na) == 0) { fl_str_push_str(&r, b, nb); p += na; } else { fl_str_push_str(&r, p, 1); p++; } }
  if (!r.cap) r = fl_str_from("", 0); return r;
}
static fl_string fl_str_repeat(const char* s, uint64_t n) { fl_string r = fl_str_from("", 0); size_t k = strlen(s); for (uint64_t i = 0; i < n; i++) fl_str_push_str(&r, s, k); return r; }
typedef struct fl_parsed { uint8_t ok; long long i; unsigned long long u; double f; } fl_parsed;
static fl_parsed fl_parse_int(const char* s, long long lo, long long hi) {
  fl_parsed r = {0}; const char* p = s; if (*p == '+' || *p == '-') p++; if (!*p) return r;
  for (const char* q = p; *q; q++) if (*q < '0' || *q > '9') return r;
  errno = 0; char* e; long long v = strtoll(s, &e, 10); if (errno || *e || v < lo || v > hi) return r; r.ok = 1; r.i = v; return r;
}
static fl_parsed fl_parse_uint(const char* s, unsigned long long hi) {
  fl_parsed r = {0}; const char* p = s; if (*p == '+') p++; if (!*p) return r;
  for (const char* q = p; *q; q++) if (*q < '0' || *q > '9') return r;
  errno = 0; char* e; unsigned long long v = strtoull(p, &e, 10); if (errno || *e || v > hi) return r; r.ok = 1; r.u = v; return r;
}
static fl_parsed fl_parse_float32(const char* s) { fl_parsed r = {0}; if (!*s || *s == ' ') return r; char* e; float v = strtof(s, &e); if (*e) return r; r.ok = 1; r.f = v; return r; }
static fl_parsed fl_parse_float(const char* s) { fl_parsed r = {0}; if (!*s || *s == ' ') return r; char* e; double v = strtod(s, &e); if (*e) return r; r.ok = 1; r.f = v; return r; }
static void* fl_grow(void* p, uint64_t* cap, uint64_t need, size_t el) {
  if (need <= *cap) return p; uint64_t c = *cap ? *cap * 2 : 4; while (c < need) c *= 2; void* n = realloc(p, c * el); *cap = c; return n;
}
typedef struct fl_strs { const char** p; uint64_t len, cap; } fl_strs;
static void fl_strs_push(fl_strs* v, const char* s, uint64_t n) { v->p = fl_grow(v->p, &v->cap, v->len + 1, sizeof *v->p); char* c = malloc(n + 1); memcpy(c, s, n); c[n] = 0; v->p[v->len++] = c; }
static fl_strs fl_split(const char* s, const char* pat) {
  fl_strs v = {0}; size_t k = strlen(pat);
  if (!k) { fl_strs_push(&v, "", 0); for (const char* p = s; *p; ) { const char* q = p; fl_utf8_next(&q); fl_strs_push(&v, p, q - p); p = q; } fl_strs_push(&v, "", 0); return v; }
  const char* p = s; const char* f;
  while ((f = strstr(p, pat))) { fl_strs_push(&v, p, f - p); p = f + k; }
  fl_strs_push(&v, p, strlen(p)); return v;
}
static fl_strs fl_split_char(const char* s, uint32_t c) { char b[8]; fl_utf8(b, c); return fl_split(s, b); }
static fl_strs fl_split_ws(const char* s) {
  fl_strs v = {0}; const char* p = s;
  for (;;) { while (*p == ' ' || (*p >= 9 && *p <= 13)) p++; if (!*p) break; const char* q = p; while (*q && !(*q == ' ' || (*q >= 9 && *q <= 13))) q++; fl_strs_push(&v, p, q - p); p = q; }
  return v;
}
static fl_string fl_char_escape(uint32_t c, int kind) {
  char b[32];
  if (kind > 0 && (c == '\t' || c == '\r' || c == '\n' || c == '\\' || (c == '\'' && kind != 3) || c == '"')) { b[0] = '\\'; b[1] = c == '\t' ? 't' : c == '\r' ? 'r' : c == '\n' ? 'n' : (char)c; b[2] = 0; }
  else if (kind > 0 && c >= 0x20 && c < 0x7f) { b[0] = (char)c; b[1] = 0; }
  else if (kind >= 2 && c >= 0xa0) { int n = fl_utf8(b, c); b[n] = 0; }
  else snprintf(b, sizeof b, "\\u{%x}", c);
  return fl_str_from(b, strlen(b));
}
static fl_string fl_str_escape(const char* s, int kind) {
  fl_string r = fl_str_new();
  const char* p = s;
  while (*p) {
    uint32_t c = fl_utf8_next(&p);
    fl_string e = fl_char_escape(c, kind);
    fl_str_push_str(&r, e.p, e.len);
  }
  return r;
}
static fl_strs fl_split_ascii_ws(const char* s) {
  fl_strs v = {0}; const char* p = s;
  #define FL_AWS(c) ((c) == ' ' || (c) == '\t' || (c) == '\n' || (c) == '\f' || (c) == '\r')
  for (;;) { while (FL_AWS(*p)) p++; if (!*p) break; const char* q = p; while (*q && !FL_AWS(*q)) q++; fl_strs_push(&v, p, q - p); p = q; }
  #undef FL_AWS
  return v;
}
static fl_strs fl_lines(const char* s) {
  fl_strs v = {0}; const char* p = s;
  while (*p) { const char* q = strchr(p, '\n'); size_t n = q ? (size_t)(q - p) : strlen(p); size_t m = n; if (m && p[m - 1] == '\r') m--; fl_strs_push(&v, p, m); if (!q) break; p = q + 1; }
  return v;
}
typedef struct fl_cps { uint32_t* p; uint64_t* off; uint64_t len; } fl_cps;
static fl_cps fl_codepoints(const char* s) {
  size_t n = strlen(s); fl_cps r; r.p = malloc((n + 1) * sizeof *r.p); r.off = malloc((n + 1) * sizeof *r.off); r.len = 0;
  for (const char* q = s; *q; ) { r.off[r.len] = q - s; r.p[r.len++] = fl_utf8_next(&q); }
  return r;
}
static void fl_range_check(uint64_t a, uint64_t b, uint64_t n) {
  char m[128];
  if (a > b) { snprintf(m, sizeof m, "slice index starts at %llu but ends at %llu", (unsigned long long)a, (unsigned long long)b); fl_panic(m); }
  if (b > n) { snprintf(m, sizeof m, "range end index %llu out of range for slice of length %llu", (unsigned long long)b, (unsigned long long)n); fl_panic(m); }
}
#define FL_PARSE_int8_t(s) fl_parse_int(s, -128, 127)
#define FL_PARSE_int16_t(s) fl_parse_int(s, -32768, 32767)
#define FL_PARSE_int32_t(s) fl_parse_int(s, -2147483648LL, 2147483647LL)
#define FL_PARSE_int64_t(s) fl_parse_int(s, (-9223372036854775807LL - 1), 9223372036854775807LL)
#define FL_PARSE_uint8_t(s) fl_parse_uint(s, 255)
#define FL_PARSE_uint16_t(s) fl_parse_uint(s, 65535)
#define FL_PARSE_uint32_t(s) fl_parse_uint(s, 4294967295ULL)
#define FL_PARSE_uint64_t(s) fl_parse_uint(s, ~0ULL)
#define FL_PARSE_f64(s) fl_parse_float(s)
#define FL_PARSE_f32(s) fl_parse_float32(s)
#define FL_PVAL_int8_t(p) (p).i
#define FL_PVAL_int16_t(p) (p).i
#define FL_PVAL_int32_t(p) (p).i
#define FL_PVAL_int64_t(p) (p).i
#define FL_PVAL_uint8_t(p) (p).u
#define FL_PVAL_uint16_t(p) (p).u
#define FL_PVAL_uint32_t(p) (p).u
#define FL_PVAL_uint64_t(p) (p).u
#define FL_PVAL_f64(p) (p).f
#define FL_PVAL_f32(p) (p).f
typedef struct fl_dyn { void* d; const void** vt; } fl_dyn;
static inline uint64_t fl_mix(uint64_t h) { h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ULL; h ^= h >> 33; return h; }
static inline uint64_t fl_hash_bytes(const void* p, uint64_t n) { const unsigned char* s = p; uint64_t h = 1469598103934665603ULL; for (uint64_t i = 0; i < n; i++) { h ^= s[i]; h *= 1099511628211ULL; } return fl_mix(h); }
extern int fl_argc; extern char** fl_argv; extern __thread void* fl_caller_loc;
static fl_string fl_read_all(FILE* f) { fl_string r = fl_str_from("", 0); char b[65536]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) fl_str_push_str(&r, b, n); return r; }
static int64_t fl_read_line(fl_string* s) { int64_t n = 0; int c; while ((c = fgetc(stdin)) != EOF) { char ch = (char)c; fl_str_push_str(s, &ch, 1); n++; if (c == '\n') break; } return n; }
static int fl_read_file(const char* path, fl_string* out) { FILE* f = fopen(path, "rb"); if (!f) return errno ? errno : 2; *out = fl_read_all(f); fclose(f); return 0; }
static int fl_write_file(const char* path, const char* data, size_t n) { FILE* f = fopen(path, "wb"); if (!f) return errno ? errno : 2; fwrite(data, 1, n, f); fclose(f); return 0; }
extern int fl_chan_lk; extern int fl_threads_running;
static inline void fl_chan_acquire(void) { while (__atomic_exchange_n(&fl_chan_lk, 1, __ATOMIC_ACQUIRE)) sched_yield(); }
static inline void fl_chan_release(void) { __atomic_store_n(&fl_chan_lk, 0, __ATOMIC_RELEASE); }
static int fl_pretty, fl_ind;
static void fl_nl(FILE* f) { fputc('\n', f); for (int i = 0; i < fl_ind; i++) fputs("    ", f); }
static void fl_open(FILE* f, const char* norm, const char* pretty, int nonempty) { if (fl_pretty && nonempty) { fputs(pretty, f); fl_ind++; fl_nl(f); } else fputs(norm, f); }
static void fl_sep(FILE* f) { if (fl_pretty) { fputc(',', f); fl_nl(f); } else fputs(", ", f); }
static void fl_close(FILE* f, const char* norm, const char* pretty, int nonempty) { if (fl_pretty && nonempty) { fputc(',', f); fl_ind--; fl_nl(f); fputs(pretty, f); } else fputs(norm, f); }
static void fl_radix(char* b, uint64_t v, char kind) {
  if (kind == 'b') { char t[72]; int n = 0; do { t[n++] = '0' + (v & 1); v >>= 1; } while (v); for (int i = 0; i < n; i++) b[i] = t[n - 1 - i]; b[n] = 0; return; }
  snprintf(b, 72, kind == 'x' ? "%llx" : kind == 'X' ? "%llX" : "%llo", (unsigned long long)v);
}
static void fl_out_prefixed(FILE* f, const char* prefix, const char* digits, int width, char align, char fill, int zero) {
  char b[160];
  if (zero) { int pl = (int)strlen(prefix), dl = (int)strlen(digits), pad = width - pl - dl; if (pad < 0) pad = 0; snprintf(b, sizeof b, "%s%.*s%s", prefix, pad, "0000000000000000000000000000000000000000000000000000000000000000", digits); fl_out(f, b, 0, 0, ' ', 1); return; }
  snprintf(b, sizeof b, "%s%s", prefix, digits); fl_out(f, b, width, align, fill, 1);
}
static void fl_exp(char* b, double v, int prec, int upper) {
  char t[64];
  if (prec >= 0) snprintf(t, sizeof t, "%.*e", prec, v);
  else for (int p = 0; p <= 17; p++) { snprintf(t, sizeof t, "%.*e", p, v); if (strtod(t, 0) == v) break; }
  char* e = strchr(t, 'e'); int ex = atoi(e + 1); *e = 0;
  snprintf(b, 64, "%s%c%d", t, upper ? 'E' : 'e', ex);
}
