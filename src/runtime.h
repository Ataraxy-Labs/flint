#include <stdint.h>
#include <stddef.h>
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
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#include <fcntl.h>
#include <poll.h>
#include <spawn.h>
#include <sys/wait.h>
#include <limits.h>
#include <dirent.h>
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
typedef struct fl_str { const char* p; uint64_t len; } fl_str;
static inline fl_str fl_str_cstr(const char* s) { fl_str r = { s ? s : "", s ? strlen(s) : 0 }; return r; }
static inline char* fl_str_nul(fl_str s) { char* r = malloc(s.len + 1); if (s.len) memcpy(r, s.p, s.len); r[s.len] = 0; return r; }
static inline int fl_str_eq(fl_str a, fl_str b) { return a.len == b.len && (a.len == 0 || memcmp(a.p, b.p, a.len) == 0); }
static inline int fl_sgn(int x) { return (x > 0) - (x < 0); }
static inline int fl_str_cmp(fl_str a, fl_str b) {
  uint64_t n = a.len < b.len ? a.len : b.len;
  int c = n ? memcmp(a.p, b.p, n) : 0;
  return c ? fl_sgn(c) : (a.len > b.len) - (a.len < b.len);
}
static inline const char* fl_memmem(const char* h, size_t hn, const char* n, size_t nn) {
  if (nn == 0) return h;
  if (nn > hn) return 0;
  for (size_t i = 0; i <= hn - nn; i++) if (h[i] == n[0] && memcmp(h + i, n, nn) == 0) return h + i;
  return 0;
}
static inline int64_t fl_str_find(fl_str s, fl_str pat) {
  const char* f = fl_memmem(s.p, s.len, pat.p, pat.len);
  return f ? (int64_t)(f - s.p) : -1;
}
static inline int64_t fl_str_rfind(fl_str s, fl_str pat) {
  if (pat.len == 0) return (int64_t)s.len;
  if (pat.len > s.len) return -1;
  for (uint64_t i = s.len - pat.len + 1; i-- > 0; ) if (memcmp(s.p + i, pat.p, pat.len) == 0) return (int64_t)i;
  return -1;
}
static inline int fl_str_starts_with(fl_str s, fl_str p) { return s.len >= p.len && (p.len == 0 || memcmp(s.p, p.p, p.len) == 0); }
static inline int fl_str_ends_with(fl_str s, fl_str p) { return s.len >= p.len && (p.len == 0 || memcmp(s.p + s.len - p.len, p.p, p.len) == 0); }
static inline int fl_str_eq_ascii_ci(fl_str a, fl_str b) {
  if (a.len != b.len) return 0;
  for (uint64_t i = 0; i < a.len; i++) {
    unsigned char x = (unsigned char)a.p[i], y = (unsigned char)b.p[i];
    if (x >= 'A' && x <= 'Z') x += 32;
    if (y >= 'A' && y <= 'Z') y += 32;
    if (x != y) return 0;
  }
  return 1;
}
static size_t fl_chars_n(const char* s, uint64_t n) { size_t c = 0; for (uint64_t i = 0; i < n; i++) if ((s[i] & 0xC0) != 0x80) c++; return c; }
static void fl_out_n(FILE* f, const char* s, uint64_t n, int width, char align, char fill, int numeric) {
  int len = (int)fl_chars_n(s, n); int pad = width > len ? width - len : 0;
  if (fill == '0' && numeric) { if (n && (*s == '-' || *s == '+')) { fputc(*s, f); s++; n--; } for (int i = 0; i < pad; i++) fputc('0', f); if (n) fwrite(s, 1, n, f); return; }
  int left = 0, right = 0;
  if (align == '<' || (align == 0 && !numeric)) right = pad; else if (align == '^') { left = pad / 2; right = pad - left; } else left = pad;
  for (int i = 0; i < left; i++) fputc(fill ? fill : ' ', f); if (n) fwrite(s, 1, n, f); for (int i = 0; i < right; i++) fputc(fill ? fill : ' ', f);
}
static void fl_out(FILE* f, const char* s, int width, char align, char fill, int numeric) { fl_out_n(f, s, strlen(s), width, align, fill, numeric); }
static void fl_out_str(FILE* f, fl_str s, int width, char align, char fill, int prec) {
  uint64_t n = s.len;
  if (prec >= 0) {
    const char* p = s.p; const char* end = s.p + s.len; int k = 0;
    while (p < end && k < prec) { fl_utf8_next(&p); k++; }
    n = (uint64_t)(p - s.p);
  }
  fl_out_n(f, s.p, n, width, align, fill, 0);
}
static void fl_dbg_str(FILE* f, fl_str s) {
  fputc('"', f);
  for (uint64_t i = 0; i < s.len; i++) {
    unsigned char ch = (unsigned char)s.p[i];
    if (ch == '"' || ch == '\\') { fputc('\\', f); fputc(ch, f); }
    else if (ch == '\n') fputs("\\n", f);
    else if (ch == '\t') fputs("\\t", f);
    else if (ch == '\r') fputs("\\r", f);
    else if (ch == '\0') fputs("\\0", f);
    else fputc(ch, f);
  }
  fputc('"', f);
}
static void fl_dbg_char(FILE* f, uint32_t c) { char b[8]; fputc('\'', f); if (c == '\'') fputs("\\'", f); else if (c == '\n') fputs("\\n", f); else if (c == '\t') fputs("\\t", f); else if (c == '\r') fputs("\\r", f); else if (c == '\0') fputs("\\0", f); else if (c == '\\') fputs("\\\\", f); else { fl_utf8(b, c); fputs(b, f); } fputc('\'', f); }
#define FL_SAT(T, LO, HI, v) ({ double __v = (v); __v != __v ? (T)0 : __v <= (double)(LO) ? (T)(LO) : __v >= (double)(HI) ? (T)(HI) : (T)__v; })
static char fl_unit;
#define FL_MAXU(a, b) ((a) > (b) ? (a) : (b))
#define FL_MINU(a, b) ((a) < (b) ? (a) : (b))
#define FL_UNITV(x) ((void)(x), (char)0)
typedef struct fl_string { char* p; uint64_t len, cap; } fl_string;
static void fl_str_reserve(fl_string* s, uint64_t extra) {
  if (s->len + extra + 1 <= s->cap) return;
  uint64_t c = s->cap ? s->cap * 2 : 16; while (c < s->len + extra + 1) c *= 2;
  if (s->cap) { s->p = realloc(s->p, c); s->cap = c; return; } /* an owned buffer grows in place */
  char* n = malloc(c); if (s->len) memcpy(n, s->p, s->len); n[s->len] = 0; s->p = n; s->cap = c; /* cap 0: static or borrowed text */
}
static fl_string fl_str_from(const char* t, uint64_t n) { fl_string r; r.cap = n + 1; r.p = malloc(r.cap); if (n) memcpy(r.p, t, n); r.p[n] = 0; r.len = n; return r; }
static fl_string fl_str_new(void) { fl_string r = { (char*)"", 0, 0 }; return r; }
static void fl_str_push_str(fl_string* s, const char* t, uint64_t n) { fl_str_reserve(s, n); if (n) memcpy(s->p + s->len, t, n); s->len += n; s->p[s->len] = 0; }
static void fl_str_push(fl_string* s, uint32_t c) { char b[8]; int n = fl_utf8(b, c); fl_str_push_str(s, b, n); }
static fl_str fl_substr(fl_str s, uint64_t a, uint64_t b) {
  if (a > b || b > s.len) { char m[128]; snprintf(m, sizeof m, "byte index %llu is out of bounds of string of length %llu", (unsigned long long)(b > s.len ? b : a), (unsigned long long)s.len); fl_panic(m); }
  fl_str r = { s.p + a, b - a }; return r;
}
static fl_str fl_trim(fl_str s, int left, int right) {
  const char* a = s.p; const char* e = s.p + s.len;
  if (left) while (a < e && (*a == ' ' || (*a >= 9 && *a <= 13))) a++;
  if (right) while (e > a && (e[-1] == ' ' || (e[-1] >= 9 && e[-1] <= 13))) e--;
  fl_str r = { a, (uint64_t)(e - a) }; return r;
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
static fl_string fl_str_map(fl_str s, int upper) { fl_string r = fl_str_from("", 0); const char* q = s.p; const char* end = s.p + s.len; while (q < end) fl_str_push(&r, fl_case(fl_utf8_next(&q), upper)); return r; }
static fl_string fl_str_map_ascii(fl_str s, int upper) { fl_string r = fl_str_from(s.p, s.len); for (uint64_t i = 0; i < r.len; i++) { char* p = r.p + i; if (upper && *p >= 'a' && *p <= 'z') *p -= 32; if (!upper && *p >= 'A' && *p <= 'Z') *p += 32; } return r; }
static fl_string fl_str_replace(fl_str s, fl_str a, fl_str b) {
  fl_string r = fl_str_new();
  if (!a.len) { fl_str_push_str(&r, s.p, s.len); return r; }
  const char* p = s.p; const char* end = s.p + s.len;
  while (p < end) {
    if ((size_t)(end - p) >= a.len && memcmp(p, a.p, a.len) == 0) { fl_str_push_str(&r, b.p, b.len); p += a.len; }
    else { fl_str_push_str(&r, p, 1); p++; }
  }
  if (!r.cap) r = fl_str_from("", 0);
  return r;
}
static fl_string fl_str_replacen(fl_str s, fl_str a, fl_str b, uint64_t n) {
  fl_string r = fl_str_from("", 0); const char* p = s.p; const char* end = s.p + s.len; const char* f;
  while (n && (f = fl_memmem(p, (size_t)(end - p), a.p, a.len)) && (a.len || f < end)) { fl_str_push_str(&r, p, (uint64_t)(f - p)); fl_str_push_str(&r, b.p, b.len); if (!a.len) { fl_str_push_str(&r, f, 1); p = f + 1; } else p = f + a.len; n--; }
  fl_str_push_str(&r, p, (uint64_t)(end - p)); return r;
}
static fl_string fl_str_repeat(fl_str s, uint64_t n) { fl_string r = fl_str_from("", 0); for (uint64_t i = 0; i < n; i++) fl_str_push_str(&r, s.p, s.len); return r; }
typedef struct fl_parsed { uint8_t ok; long long i; unsigned long long u; double f; __int128 x; } fl_parsed;
static fl_parsed fl_parse_int(fl_str s, long long lo, long long hi) {
  fl_parsed r = {0};
  if (s.len == 0 || s.len >= 64) return r;
  char buf[64]; memcpy(buf, s.p, s.len); buf[s.len] = 0;
  const char* p = buf; if (*p == '+' || *p == '-') p++; if (p == buf + s.len) return r;
  for (const char* q = p; q < buf + s.len; q++) if (*q < '0' || *q > '9') return r;
  errno = 0; char* e; long long v = strtoll(buf, &e, 10); if (errno || e != buf + s.len || v < lo || v > hi) return r; r.ok = 1; r.i = v; return r;
}
static fl_parsed fl_parse_uint(fl_str s, unsigned long long hi) {
  fl_parsed r = {0};
  if (s.len == 0 || s.len >= 64) return r;
  char buf[64]; memcpy(buf, s.p, s.len); buf[s.len] = 0;
  const char* p = buf; if (*p == '+') p++; if (p == buf + s.len) return r;
  for (const char* q = p; q < buf + s.len; q++) if (*q < '0' || *q > '9') return r;
  errno = 0; char* e; unsigned long long v = strtoull(p, &e, 10); if (errno || e != buf + s.len || v > hi) return r; r.ok = 1; r.u = v; return r;
}
// <int>::from_str_radix: an optional sign, then digits of the radix; magnitude limits for + and -
typedef struct fl_parsed_r { uint8_t ok; uint8_t neg; unsigned __int128 v; } fl_parsed_r;
static fl_parsed_r fl_parse_radix(fl_str s, uint32_t radix, unsigned __int128 maxpos, unsigned __int128 maxneg) {
  fl_parsed_r r = {0}; uint64_t i = 0;
  if (s.len && (s.p[0] == '+' || (s.p[0] == '-' && maxneg))) { r.neg = s.p[0] == '-'; i = 1; }
  if (i >= s.len) return r;
  unsigned __int128 lim = r.neg ? maxneg : maxpos, v = 0;
  for (; i < s.len; i++) {
    uint32_t c = (unsigned char)s.p[i], d = c >= '0' && c <= '9' ? c - '0' : (c | 32) >= 'a' && (c | 32) <= 'z' ? (c | 32) - 'a' + 10 : 99;
    if (d >= radix) return r;
    if (v > (lim - d) / radix) return r;
    v = v * radix + d;
  }
  r.ok = 1; r.v = v; return r;
}
static fl_parsed fl_parse_float32(fl_str s) {
  fl_parsed r = {0};
  if (!s.len || s.p[0] == ' ' || memchr(s.p, 0, s.len)) return r;
  char* b = fl_str_nul(s); char* e; float v = strtof(b, &e); int ok = (e == b + s.len); free(b);
  if (!ok) return r; r.ok = 1; r.f = v; return r;
}
static fl_parsed fl_parse_float(fl_str s) {
  fl_parsed r = {0};
  if (!s.len || s.p[0] == ' ' || memchr(s.p, 0, s.len)) return r;
  char* b = fl_str_nul(s); char* e; double v = strtod(b, &e); int ok = (e == b + s.len); free(b);
  if (!ok) return r; r.ok = 1; r.f = v; return r;
}
static void* fl_grow(void* p, uint64_t* cap, uint64_t need, size_t el) {
  if (need <= *cap) return p; uint64_t c = *cap ? *cap * 2 : 4; while (c < need) c *= 2; void* n = realloc(p, c * el); *cap = c; return n;
}
typedef struct fl_strs { fl_str* p; uint64_t len, cap; } fl_strs;
static void fl_strs_push(fl_strs* v, const char* s, uint64_t n) { v->p = fl_grow(v->p, &v->cap, v->len + 1, sizeof *v->p); v->p[v->len++] = (fl_str){ s, n }; }
static fl_strs fl_split(fl_str s, fl_str pat) {
  fl_strs v = {0}; const char* end = s.p + s.len;
  if (!pat.len) { fl_strs_push(&v, "", 0); for (const char* p = s.p; p < end; ) { const char* q = p; fl_utf8_next(&q); fl_strs_push(&v, p, (uint64_t)(q - p)); p = q; } fl_strs_push(&v, "", 0); return v; }
  const char* p = s.p; const char* f;
  while ((f = fl_memmem(p, (size_t)(end - p), pat.p, pat.len))) { fl_strs_push(&v, p, (uint64_t)(f - p)); p = f + pat.len; }
  fl_strs_push(&v, p, (uint64_t)(end - p)); return v;
}
// at most n pieces; from the right (rsplitn) the pieces come last-first
static fl_strs fl_splitn(fl_str s, fl_str pat, uint64_t n, int right) {
  fl_strs v = {0}; if (!n) return v;
  if (!right) {
    const char* p = s.p; const char* end = s.p + s.len; const char* f;
    while (v.len + 1 < n && (f = fl_memmem(p, (size_t)(end - p), pat.p, pat.len)) && (pat.len || f < end)) { if (!pat.len) { const char* q = f; fl_utf8_next(&q); fl_strs_push(&v, p, (uint64_t)(q - p)); p = q; continue; } fl_strs_push(&v, p, (uint64_t)(f - p)); p = f + pat.len; }
    fl_strs_push(&v, p, (uint64_t)(end - p)); return v;
  }
  fl_str rest = s;
  while (v.len + 1 < n) { int64_t i = fl_str_rfind(rest, pat); if (i < 0 || !pat.len) break; fl_strs_push(&v, rest.p + i + pat.len, rest.len - (uint64_t)i - pat.len); rest.len = (uint64_t)i; }
  fl_strs_push(&v, rest.p, rest.len); return v;
}
// the non-overlapping occurrences of pat, left to right
static fl_strs fl_str_matches(fl_str s, fl_str pat) {
  fl_strs v = {0}; const char* p = s.p; const char* end = s.p + s.len; const char* f;
  if (!pat.len) { for (uint64_t i = 0; i <= s.len; i++) if (i == s.len || (s.p[i] & 0xC0) != 0x80) fl_strs_push(&v, s.p + i, 0); return v; }
  while ((f = fl_memmem(p, (size_t)(end - p), pat.p, pat.len))) { fl_strs_push(&v, f, pat.len); p = f + pat.len; }
  return v;
}
// std::path on '/'-separated strings (Path is str, PathBuf is String)
static fl_str fl_path_trim(fl_str p) { while (p.len > 1 && p.p[p.len - 1] == '/') p.len--; return p; }
static int fl_path_parent(fl_str p, fl_str* out) {
  p = fl_path_trim(p); if (!p.len || (p.len == 1 && p.p[0] == '/')) return 0;
  int64_t i = (int64_t)p.len - 1; while (i >= 0 && p.p[i] != '/') i--;
  if (i < 0) { *out = (fl_str){ p.p, 0 }; return 1; }
  uint64_t e = (uint64_t)i; while (e > 0 && p.p[e - 1] == '/') e--;
  *out = (fl_str){ p.p, e ? e : 1 }; if (!e && p.p[0] != '/') out->len = 0; return 1;
}
static int fl_path_file_name(fl_str p, fl_str* out) {
  p = fl_path_trim(p); if (!p.len || (p.len == 1 && p.p[0] == '/')) return 0;
  int64_t i = (int64_t)p.len - 1; while (i >= 0 && p.p[i] != '/') i--;
  fl_str n = { p.p + i + 1, p.len - (uint64_t)(i + 1) };
  if ((n.len == 2 && n.p[0] == '.' && n.p[1] == '.') || (n.len == 1 && n.p[0] == '.')) return 0;
  *out = n; return 1;
}
// file stem (which = 0) or extension (which = 1)
static int fl_path_stem_ext(fl_str p, fl_str* out, int which) {
  fl_str n; if (!fl_path_file_name(p, &n)) return 0;
  int64_t d = (int64_t)n.len - 1; while (d > 0 && n.p[d] != '.') d--;
  if (d <= 0) { if (which) return 0; *out = n; return 1; }
  *out = which ? (fl_str){ n.p + d + 1, n.len - (uint64_t)d - 1 } : (fl_str){ n.p, (uint64_t)d }; return 1;
}
static fl_string fl_path_join(fl_str a, fl_str b) {
  if (b.len && b.p[0] == '/') return fl_str_from(b.p, b.len);
  fl_string r = fl_str_from(a.p, a.len);
  if (a.len && a.p[a.len - 1] != '/') fl_str_push_str(&r, "/", 1);
  fl_str_push_str(&r, b.p, b.len); return r;
}
static fl_string fl_path_with_ext(fl_str p, fl_str e) {
  fl_str n; fl_str base = p;
  if (fl_path_file_name(p, &n)) { fl_str st; fl_path_stem_ext(p, &st, 0); base = (fl_str){ p.p, (uint64_t)(st.p - p.p) + st.len }; }
  fl_string r = fl_str_from(base.p, base.len);
  if (e.len) { fl_str_push_str(&r, ".", 1); fl_str_push_str(&r, e.p, e.len); }
  return r;
}
static int fl_path_stat(fl_str p, int what) {
  char* c = fl_str_nul(p); struct stat sb; int ok = stat(c, &sb) == 0; free(c);
  if (!ok) return 0; if (what == 1) return S_ISDIR(sb.st_mode); if (what == 2) return S_ISREG(sb.st_mode); return 1;
}
static fl_strs fl_path_components(fl_str p) {
  fl_strs v = {0}; uint64_t i = 0;
  if (p.len && p.p[0] == '/') { fl_strs_push(&v, "/", 1); i = 1; }
  while (i < p.len) { uint64_t j = i; while (j < p.len && p.p[j] != '/') j++; if (j > i && !(j - i == 1 && p.p[i] == '.' && v.len)) fl_strs_push(&v, p.p + i, j - i); i = j + 1; }
  return v;
}
static fl_strs fl_split_char(fl_str s, uint32_t c) { char b[8]; int n = fl_utf8(b, c); return fl_split(s, (fl_str){ b, (uint64_t)n }); }
static fl_strs fl_split_ws(fl_str s) {
  fl_strs v = {0}; const char* p = s.p; const char* end = s.p + s.len;
  for (;;) { while (p < end && (*p == ' ' || (*p >= 9 && *p <= 13))) p++; if (p >= end) break; const char* q = p; while (q < end && !(*q == ' ' || (*q >= 9 && *q <= 13))) q++; fl_strs_push(&v, p, (uint64_t)(q - p)); p = q; }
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
static fl_string fl_str_escape(fl_str s, int kind) {
  fl_string r = fl_str_new();
  const char* p = s.p; const char* end = s.p + s.len;
  while (p < end) {
    uint32_t c = fl_utf8_next(&p);
    fl_string e = fl_char_escape(c, kind);
    fl_str_push_str(&r, e.p, e.len);
  }
  return r;
}
static fl_strs fl_split_ascii_ws(fl_str s) {
  fl_strs v = {0}; const char* p = s.p; const char* end = s.p + s.len;
  #define FL_AWS(c) ((c) == ' ' || (c) == '\t' || (c) == '\n' || (c) == '\f' || (c) == '\r')
  for (;;) { while (p < end && FL_AWS(*p)) p++; if (p >= end) break; const char* q = p; while (q < end && !FL_AWS(*q)) q++; fl_strs_push(&v, p, (uint64_t)(q - p)); p = q; }
  #undef FL_AWS
  return v;
}
static fl_strs fl_lines(fl_str s) {
  fl_strs v = {0}; const char* p = s.p; const char* end = s.p + s.len;
  while (p < end) { const char* q = memchr(p, '\n', (size_t)(end - p)); size_t n = q ? (size_t)(q - p) : (size_t)(end - p); size_t m = n; if (m && p[m - 1] == '\r') m--; fl_strs_push(&v, p, (uint64_t)m); if (!q) break; p = q + 1; }
  return v;
}
typedef struct fl_cps { uint32_t* p; uint64_t* off; uint64_t len; } fl_cps;
static fl_cps fl_codepoints(fl_str s) {
  fl_cps r; r.p = malloc((s.len + 1) * sizeof *r.p); r.off = malloc((s.len + 1) * sizeof *r.off); r.len = 0;
  const char* q = s.p; const char* end = s.p + s.len;
  while (q < end) { r.off[r.len] = (uint64_t)(q - s.p); r.p[r.len++] = fl_utf8_next(&q); }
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
// 128-bit integers parse through the radix parser (decimal, optional sign for i128)
static fl_parsed fl_parse_128(fl_str s, int sgn) {
  fl_parsed r = {0};
  if (s.len && s.p[0] == '+' && s.len > 1 && (s.p[1] == '-' || s.p[1] == '+')) return r;
  fl_parsed_r q = fl_parse_radix(s, 10, sgn ? (((unsigned __int128)1 << 127) - 1) : ~(unsigned __int128)0, sgn ? ((unsigned __int128)1 << 127) : 0);
  r.ok = q.ok; r.x = q.neg ? (__int128)(0 - q.v) : (__int128)q.v; return r;
}
#define FL_PARSE_fl_i128(s) fl_parse_128(s, 1)
#define FL_PARSE_fl_u128(s) fl_parse_128(s, 0)
#define FL_PVAL_fl_i128(p) (p).x
#define FL_PVAL_fl_u128(p) ((unsigned __int128)(p).x)
typedef struct fl_dyn { void* d; const void** vt; } fl_dyn;
static inline uint64_t fl_mix(uint64_t h) { h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ULL; h ^= h >> 33; return h; }
static inline uint64_t fl_hash_bytes(const void* p, uint64_t n) { const unsigned char* s = p; uint64_t h = 1469598103934665603ULL; for (uint64_t i = 0; i < n; i++) { h ^= s[i]; h *= 1099511628211ULL; } return fl_mix(h); }
extern int fl_argc; extern char** fl_argv; extern __thread void* fl_caller_loc;
static fl_string fl_read_all(FILE* f) { fl_string r = fl_str_from("", 0); char b[65536]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) fl_str_push_str(&r, b, n); return r; }
static int64_t fl_read_line(fl_string* s) { int64_t n = 0; int c; while ((c = fgetc(stdin)) != EOF) { char ch = (char)c; fl_str_push_str(s, &ch, 1); n++; if (c == '\n') break; } return n; }
static int fl_read_file(const char* path, fl_string* out) { FILE* f = fopen(path, "rb"); if (!f) return errno ? errno : 2; *out = fl_read_all(f); fclose(f); return 0; }
static int fl_write_file(const char* path, const char* data, size_t n) { FILE* f = fopen(path, "wb"); if (!f) return errno ? errno : 2; fwrite(data, 1, n, f); fclose(f); return 0; }
static int fl_utf8_valid(const char* p, uint64_t n) {
  for (uint64_t i = 0; i < n; ) {
    unsigned char c = (unsigned char)p[i]; int k = c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 0;
    if (!k || i + k > n) return 0;
    for (int j = 1; j < k; j++) if (((unsigned char)p[i + j] & 0xC0) != 0x80) return 0;
    i += (uint64_t)k;
  }
  return 1;
}
typedef struct fl_scope { pthread_t* th; uint64_t len, cap; } fl_scope;
// std::fs / std::env / std::time / std::process helpers (errors are errno values)
static uint64_t fl_now_us(int mono) { struct timespec ts; clock_gettime(mono ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts); return (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)ts.tv_nsec / 1000ULL; }
static int fl_mkdir_p(const char* path) {
  char* b = strdup(path); size_t n = strlen(b); int e = 0;
  for (size_t i = 1; i <= n && !e; i++) if (i == n || b[i] == '/') { char c = b[i]; b[i] = 0; if (mkdir(b, 0777) && errno != EEXIST) e = errno; b[i] = c; }
  if (!e) { struct stat sb; if (stat(path, &sb) || !S_ISDIR(sb.st_mode)) e = errno ? errno : ENOTDIR; }
  free(b); return e;
}
static int fl_realpath(const char* path, fl_string* out) { char* r = realpath(path, 0); if (!r) return errno; *out = fl_str_from(r, strlen(r)); free(r); return 0; }
static int fl_rename(const char* a, const char* b) { return rename(a, b) ? errno : 0; }
static int fl_remove_file(const char* a) { return unlink(a) ? errno : 0; }
// kind: 1 directory, 2 regular file, 3 symbolic link (only when not following links), 0 anything else; the
// device, inode and mode of the last stat (copied into the Metadata right after)
static __thread uint64_t fl_last_dev, fl_last_ino; static __thread uint32_t fl_last_mode;
static int fl_metadata2(const char* path, int follow, uint64_t* len, uint64_t* mtime_us, uint32_t* kind) {
  struct stat sb; if (follow ? stat(path, &sb) : lstat(path, &sb)) return errno; *len = (uint64_t)sb.st_size;
#ifdef __APPLE__
  *mtime_us = (uint64_t)sb.st_mtimespec.tv_sec * 1000000ULL + (uint64_t)sb.st_mtimespec.tv_nsec / 1000ULL;
#else
  *mtime_us = (uint64_t)sb.st_mtim.tv_sec * 1000000ULL + (uint64_t)sb.st_mtim.tv_nsec / 1000ULL;
#endif
  *kind = S_ISDIR(sb.st_mode) ? 1 : S_ISREG(sb.st_mode) ? 2 : S_ISLNK(sb.st_mode) ? 3 : 0; fl_last_dev = (uint64_t)sb.st_dev; fl_last_ino = (uint64_t)sb.st_ino; fl_last_mode = (uint32_t)sb.st_mode; return 0;
}
// a directory's entries one at a time: the name and, when the file system says, the kind (0 = ask lstat)
static uint64_t fl_dir_open(fl_str p) { char* c = fl_str_nul(p); DIR* d = opendir(c); free(c); return (uint64_t)(uintptr_t)d; }
static bool fl_dir_next(uint64_t h, fl_string* name, uint32_t* kind) {
  struct dirent* e = readdir((DIR*)(uintptr_t)h); if (!e) return 0;
  name->len = 0; fl_str_push_str(name, e->d_name, strlen(e->d_name));
#ifdef DT_DIR
  *kind = e->d_type == DT_DIR ? 1 : e->d_type == DT_REG ? 2 : e->d_type == DT_LNK ? 3 : 0;
#else
  *kind = 0;
#endif
  return 1;
}
static void fl_dir_close(uint64_t h) { if (h) closedir((DIR*)(uintptr_t)h); }
static int fl_metadata(const char* path, uint64_t* len, uint64_t* mtime_us, uint32_t* kind) {
  struct stat sb; if (stat(path, &sb)) return errno; *len = (uint64_t)sb.st_size;
#ifdef __APPLE__
  *mtime_us = (uint64_t)sb.st_mtimespec.tv_sec * 1000000ULL + (uint64_t)sb.st_mtimespec.tv_nsec / 1000ULL;
#else
  *mtime_us = (uint64_t)sb.st_mtim.tv_sec * 1000000ULL + (uint64_t)sb.st_mtim.tv_nsec / 1000ULL;
#endif
  *kind = S_ISDIR(sb.st_mode) ? 1 : S_ISREG(sb.st_mode) ? 2 : 0; fl_last_dev = (uint64_t)sb.st_dev; fl_last_ino = (uint64_t)sb.st_ino; fl_last_mode = (uint32_t)sb.st_mode; return 0;
}
#ifdef __APPLE__
extern int _NSGetExecutablePath(char* buf, uint32_t* size);
#endif
static int fl_current_exe(fl_string* out) {
  char b[4096];
#ifdef __APPLE__
  uint32_t n = sizeof b; if (_NSGetExecutablePath(b, &n)) return ENAMETOOLONG;
  char* r = realpath(b, 0); if (!r) return errno; *out = fl_str_from(r, strlen(r)); free(r); return 0;
#else
  ssize_t n = readlink("/proc/self/exe", b, sizeof b - 1); if (n < 0) return errno; *out = fl_str_from(b, (uint64_t)n); return 0;
#endif
}
#if defined(__aarch64__) || defined(__arm64__)
#define FL_ARCH "aarch64"
#elif defined(__x86_64__)
#define FL_ARCH "x86_64"
#else
#define FL_ARCH "unknown"
#endif
#ifdef __APPLE__
#define FL_OS "macos"
#else
#define FL_OS "linux"
#endif
extern char** environ;
// run argv[0] with argv: capture != 0 collects stdout and stderr; the exit status goes to *code (-1 - signal when killed)
static int fl_run(char** argv, int capture, fl_string* out, fl_string* err, int32_t* code) {
  int po[2] = { -1, -1 }, pe[2] = { -1, -1 };
  posix_spawn_file_actions_t fa; posix_spawn_file_actions_init(&fa);
  if (capture) {
    if (pipe(po) || pipe(pe)) return errno;
    posix_spawn_file_actions_adddup2(&fa, po[1], 1); posix_spawn_file_actions_adddup2(&fa, pe[1], 2);
    posix_spawn_file_actions_addclose(&fa, po[0]); posix_spawn_file_actions_addclose(&fa, pe[0]);
    posix_spawn_file_actions_addclose(&fa, po[1]); posix_spawn_file_actions_addclose(&fa, pe[1]);
  }
  pid_t pid; int e = posix_spawnp(&pid, argv[0], &fa, 0, argv, environ);
  posix_spawn_file_actions_destroy(&fa);
  if (capture) { close(po[1]); close(pe[1]); }
  if (e) { if (capture) { close(po[0]); close(pe[0]); } return e; }
  *out = fl_str_from("", 0); *err = fl_str_from("", 0);
  if (capture) {
    struct pollfd fds[2] = { { po[0], POLLIN, 0 }, { pe[0], POLLIN, 0 } }; int open_n = 2; char buf[65536];
    while (open_n) {
      if (poll(fds, 2, -1) < 0) { if (errno == EINTR) continue; break; }
      for (int k = 0; k < 2; k++) if (fds[k].fd >= 0 && (fds[k].revents & (POLLIN | POLLHUP | POLLERR))) {
        ssize_t n = read(fds[k].fd, buf, sizeof buf);
        if (n > 0) fl_str_push_str(k ? err : out, buf, (uint64_t)n); else { close(fds[k].fd); fds[k].fd = -1; open_n--; }
      }
    }
  }
  int st; while (waitpid(pid, &st, 0) < 0) if (errno != EINTR) return errno;
  *code = WIFEXITED(st) ? WEXITSTATUS(st) : -1 - (WIFSIGNALED(st) ? WTERMSIG(st) : 0);
  return 0;
}
// spawn argv[0] with each of stdin/stdout/stderr inherited (0), piped (1) or /dev/null (2); the parent's ends of
// the pipes go to fds[0..3] (-1 where not piped), the child's pid to *pid. 0 or the errno.
static int fl_spawn(char** argv, int mi, int mo, int me, int* fds, int32_t* pid_out) {
  int p[3][2] = { { -1, -1 }, { -1, -1 }, { -1, -1 } }; int modes[3] = { mi, mo, me };
  posix_spawn_file_actions_t fa; posix_spawn_file_actions_init(&fa);
  for (int k = 0; k < 3; k++) {
    fds[k] = -1;
    if (modes[k] == 1) {
      if (pipe(p[k])) { int e = errno; posix_spawn_file_actions_destroy(&fa); return e; }
      int ce = k == 0 ? p[k][0] : p[k][1];
      posix_spawn_file_actions_adddup2(&fa, ce, k); posix_spawn_file_actions_addclose(&fa, p[k][0]); posix_spawn_file_actions_addclose(&fa, p[k][1]);
    } else if (modes[k] == 2) posix_spawn_file_actions_addopen(&fa, k, "/dev/null", k == 0 ? O_RDONLY : O_WRONLY, 0);
  }
  pid_t pid; int e = posix_spawnp(&pid, argv[0], &fa, 0, argv, environ);
  posix_spawn_file_actions_destroy(&fa);
  for (int k = 0; k < 3; k++) if (modes[k] == 1) {
    int ce = k == 0 ? p[k][0] : p[k][1], pe = k == 0 ? p[k][1] : p[k][0];
    close(ce);
    if (e) close(pe); else { fds[k] = pe; fcntl(pe, F_SETFD, FD_CLOEXEC); }
  }
  if (e) return e;
  *pid_out = pid;
  return 0;
}
// io::Sink writes go nowhere
static FILE* fl_devnull(void) { static FILE* f; if (!f) f = fopen("/dev/null", "w"); return f; }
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
