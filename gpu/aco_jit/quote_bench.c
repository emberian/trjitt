/* Benchmark and check of libtrjitt_gpu_quote through its public header only.

     h  device limits, call-depth and callx order, and the touched-only reset under random stores
     t  SPL Token TransferChecked, f  Token-2022 TransferChecked with a transfer fee: amount sweeps,
        checked against the transfer law on every receipt
     d  every CPI-free dammHkt7jm call captured in mainnet slot 482,653,434, against the captured status, units
        and r0;  D  the same calls, every writable byte
     p, P  the same for raydium_cpmm calls with PDA derivation
     w  Whirlpool swaps through CPIs into SPL Token and Token-2022, x  the same with a transfer fee:
        amount sweeps against per-amount reference results
     a  a captured PumpSwap swap with its seven CPIs, against the capture
     c  cpi_router: two CPIs per call, checked against the transfer law

   Interpreter and compiled runs are both timed and both checked. Any mismatch is a non-zero exit. */
#define _GNU_SOURCE
#include "trjitt_gpu_quote.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "platform.h"

#define DIE(...) do { fprintf(stderr, __VA_ARGS__); fprintf(stderr, "\n"); exit(2); } while (0)
#define CK(x)    do { if (!(x)) DIE("check failed at line %d: %s", __LINE__, #x); } while (0)
#define Q(call)  do { int _r = (call); if (_r) DIE("line %d: %s = %d: %s", __LINE__, #call, _r, trjitt_gpu_quote_error(g_q)); } while (0)

static trjitt_gpu_quote_t *g_q;
static const char *g_inc = ".", *g_corpus = "../../corpus/mainnet", *g_records, *g_fixtures, *g_router, *g_cache;
static uint32_t g_reps = 9, g_max = 16384, g_stage_insns;

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e3 + (double)t.tv_nsec * 1e-6;
}
static int by_value(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static uint64_t r64(const void *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static uint32_t r32(const void *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static void w64(void *p, uint64_t v) { memcpy(p, &v, 8); }
static void w16(void *p, uint16_t v) { memcpy(p, &v, 2); }

static uint8_t *slurp(const char *path, size_t *n) {
  FILE *f = fopen(path, "rb");
  if (!f) DIE("cannot open %s", path);
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  rewind(f);
  uint8_t *b = malloc((size_t)sz + 1u);
  CK(b && fread(b, 1, (size_t)sz, f) == (size_t)sz);
  fclose(f);
  *n = (size_t)sz;
  return b;
}
static uint8_t *slurpf(size_t *n, const char *dir, const char *rel) {
  char p[1200];
  snprintf(p, sizeof(p), "%s/%s", dir, rel);
  return slurp(p, n);
}

static void b58(const uint8_t key[32], char out[48]) {
  static const char al[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  uint8_t dig[48] = {0};
  int n = 0, z = 0;
  while (z < 32 && !key[z]) z++;
  for (int i = z; i < 32; i++) {
    uint32_t c = key[i];
    for (int j = 0; j < n; j++) { c += (uint32_t)dig[j] << 8; dig[j] = (uint8_t)(c % 58u); c /= 58u; }
    while (c) { dig[n++] = (uint8_t)(c % 58u); c /= 58u; }
  }
  int k = 0;
  for (int i = 0; i < z; i++) out[k++] = '1';
  while (n) out[k++] = al[dig[--n]];
  out[k] = 0;
}
static void unb58(const char *s, uint8_t out[32]) {
  static const char al[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  memset(out, 0, 32);
  for (; *s; s++) {
    uint32_t c = (uint32_t)(strchr(al, *s) - al);
    for (int i = 31; i >= 0; i--) { c += (uint32_t)out[i] * 58u; out[i] = (uint8_t)c; c >>= 8; }
  }
}

static const char *TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", *T22 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";

static void open_q(uint32_t levels, uint32_t stack, uint32_t heap, uint32_t cow, uint32_t lanes) {
  trjitt_gpu_quote_options_t o = {.shader_dir = g_inc, .pipeline_cache = g_cache, .max_lanes = lanes, .call_levels = levels,
                                  .stack_bytes = stack, .heap_bytes = heap, .cow_lines = cow, .stage_insns = g_stage_insns,
                                  .template_bytes = 1ull << 30};
  uint64_t clock[5] = {0x1cc4b4faULL, 0x6b23a1d3ULL, 0x045dULL, 0x045eULL, 0x6b23fd86ULL};
  uint64_t rent[3] = {3480ULL, 0x4000000000000000ULL, 50ULL};
  memcpy(o.clock, clock, 40);
  memcpy(o.rent, rent, 24);
  double t = now_ms();
  int rc = trjitt_gpu_quote_open(&o, &g_q);
  if (rc) DIE("open: %d: %s", rc, trjitt_gpu_quote_error(NULL));
  printf("[OPEN] %s | %.1f ms\n", trjitt_gpu_quote_device(g_q), now_ms() - t);
}

typedef int (*check_fn)(uint32_t lane, const trjitt_gpu_receipt_t *r, void *ctx);

/* Submit `n` quotes g_reps + 1 times; every receipt of every batch goes through `check`. */
static double bench(const char *name, const char *tier, const trjitt_gpu_quote_req_t *rq, uint32_t n, check_fn check, void *ctx) {
  trjitt_gpu_receipt_t *rc = calloc(n, sizeof(*rc));
  double host[64], dev[64], reset[64];
  trjitt_gpu_stats_t st;
  uint64_t cu = 0;
  CK(rc && g_reps < 64);
  for (uint32_t r = 0; r <= g_reps; r++) {
    memset(rc, 0xee, n * sizeof(*rc));
    Q(trjitt_gpu_quote_submit(g_q, rq, n, rc, &st));
    cu = 0;
    uint32_t bad = 0;
    for (uint32_t i = 0; i < n; i++) {
      if (!check(i, &rc[i], ctx) && bad++ < 5) {
        fprintf(stderr, "MISMATCH %s lane %u: status=%u r0=%" PRIu64 " left=%" PRId64 " probes=%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n",
                name, i, rc[i].status, rc[i].r0, rc[i].units_left, rc[i].probe[0], rc[i].probe[1], rc[i].probe[2], rc[i].probe[3]);
      }
      cu += (uint64_t)rc[i].units_left;
    }
    if (bad) DIE("%s: %u of %u receipts wrong in batch %u", name, bad, n, r);
    if (r) { host[r - 1] = st.host_ms; dev[r - 1] = st.device_ms; reset[r - 1] = st.reset_ms; }
  }
  (void)cu;
  qsort(host, g_reps, 8, by_value); qsort(dev, g_reps, 8, by_value); qsort(reset, g_reps, 8, by_value);
  double h = host[g_reps / 2];
  printf("[QUOTE] %-20s %-9s n=%6u | host %8.3f ms (best %8.3f) | device %8.3f ms (reset+build %6.3f) | %10.1f k/s host-to-host, %10.1f k/s device | "
         "rounds=%u submits=%u dispatches=%u lane=%u B x%u | mismatches=0\n",
         name, tier, n, h, host[0], dev[g_reps / 2], reset[g_reps / 2], n / h, n / dev[g_reps / 2], st.rounds, st.submits, st.dispatches,
         st.lane_state_bytes, st.lanes_per_dispatch);
  printf("        groups per stage:");
  for (uint32_t s = 0; s < st.n_stages; s++) printf(" %s%" PRIu64, s == 0 ? "interp=" : s == st.n_stages - 2 ? "crypto=" : s == st.n_stages - 1 ? "cpi=" : "", st.stage_groups[s]);
  printf("\n");
  free(rc);
  return dev[g_reps / 2];
}

static void compile(const char *name, const trjitt_gpu_quote_req_t *rq, uint32_t n) {
  trjitt_gpu_compile_info_t ci;
  double t = now_ms();
  Q(trjitt_gpu_quote_compile(g_q, rq, n, &ci));
  printf("[COMPILE] %-18s | %u stages, %u hot insns (%u with repeats) from %" PRIu64 " traced, %.1f predicted stage changes per quote | "
         "profile %.1f ms, build %.1f ms (slowest stage %.1f ms), total %.1f ms\n",
         name, ci.stages, ci.hot_insns, ci.compiled_insns, ci.traced_insns, (double)ci.set_switches / n, ci.profile_ms, ci.build_ms,
         ci.slowest_stage_ms, now_ms() - t);
}

/* One more batch, for the reset check that follows to clear */
static void submit_some(const trjitt_gpu_quote_req_t *rq, uint32_t n) {
  trjitt_gpu_receipt_t *rc = calloc(n, sizeof(*rc));
  CK(rc);
  Q(trjitt_gpu_quote_submit(g_q, rq, n, rc, NULL));
  free(rc);
}

static void check_reset(const char *name) {
  uint32_t dirty = 0, bytes = 0;
  Q(trjitt_gpu_quote_check_reset(g_q, &dirty, &bytes));
  printf("[RESET] %-20s %u B of stack and heap cleared per lane; lanes with a non-zero word left: %u\n", name, bytes, dirty);
  if (dirty) exit(2);
}

/* ------------------------------------------------------------------ t */

typedef struct { int fee; uint64_t amt[4096]; uint32_t mask; int64_t left[2]; /* units left: fee below, and above, the maximum */ } token_ctx;

static uint64_t fee_of(uint64_t a) { uint64_t f = (a * 100u + 9999u) / 10000u; return f < 5000u ? f : 5000u; }

static int check_token(uint32_t i, const trjitt_gpu_receipt_t *r, void *vp) {
  token_ctx *c = vp;
  uint64_t a = c->amt[i & c->mask], fee = c->fee ? fee_of(a) : 0u;
  /* The capped branch of the fee costs its own number of units. The interpreter's first batch sets
     both; every later receipt, compiled ones included, has to repeat them. */
  int64_t *left = &c->left[c->fee && a > 500000u];
  if (!*left) *left = r->units_left;
  return r->status == 0 && r->r0 == 0 && r->probe[0] == 10000000u - a && r->probe[1] == 2000000u + a - fee &&
         (!c->fee || r->probe[2] == fee) && r->units_left == *left;
}

static void fill_mint(uint8_t *m, int fee) {
  m[0] = 1; memset(m + 4, 7, 32); w64(m + 36, 1000000000000ull); m[44] = 6; m[45] = 1;
  if (!fee) return;
  m[165] = 1; w16(m + 166, 1); w16(m + 168, 108); memset(m + 170, 7, 64);
  w64(m + 250, 5000); w16(m + 258, 100); w64(m + 268, 5000); w16(m + 276, 100);
}
static void fill_token(uint8_t *d, const uint8_t *mint, const uint8_t *owner, uint64_t amt, int fee) {
  memcpy(d, mint, 32); memcpy(d + 32, owner, 32); w64(d + 64, amt); d[108] = 1;
  if (fee) { d[165] = 2; w16(d + 166, 7); w16(d + 170, 2); w16(d + 172, 8); }
}

static void suite_token(int fee) {
  const char *name = fee ? "spl_token_2022(fee)" : "spl_token";
  open_q(1, fee ? 32768 : 12288, 32768, 1, g_max);
  uint8_t pid[32];
  unb58(fee ? T22 : TOKEN, pid);
  size_t en;
  uint8_t *elf = slurpf(&en, g_corpus, fee ? "spl_token_2022.so" : "spl_token.so");
  uint32_t prog, tm[16];
  Q(trjitt_gpu_quote_add_program(g_q, elf, en, pid, &prog));
  free(elf);
  for (uint32_t t = 0; t < 16; t++) {
    uint8_t src[182] = {0}, dst[182] = {0}, mint[278] = {0}, ix[10] = {12};
    trjitt_gpu_account_t a[4];
    memset(a, 0, sizeof(a));
    for (int k = 0; k < 4; k++) { memset(a[k].key, 0x40 + k, 32); a[k].key[31] = (uint8_t)t; memcpy(a[k].owner, pid, 32); a[k].lamports = 2039280; }
    memset(a[3].owner, 0, 32);
    fill_mint(mint, fee);
    fill_token(src, a[1].key, a[3].key, 10000000u, fee);
    fill_token(dst, a[1].key, a[3].key, 2000000u, fee);
    a[0].data = src; a[2].data = dst; a[1].data = mint;
    a[0].data_len = a[2].data_len = fee ? 182 : 165;
    a[1].data_len = fee ? 278 : 82;
    a[0].is_writable = a[2].is_writable = 1; a[3].is_signer = 1;
    w64(ix + 1, 1000); ix[9] = 6;
    trjitt_gpu_template_t tt = {.program = prog, .compute_units = 200000, .accounts = a, .n_accounts = 4, .data = ix, .data_len = 10};
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &tm[t]));
    uint32_t so = trjitt_gpu_quote_account_offset(g_q, tm[t], 0), d_o = trjitt_gpu_quote_account_offset(g_q, tm[t], 2);
    uint32_t pr[4] = {so + 64, d_o + 64, fee ? d_o + 174 : TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE};
    Q(trjitt_gpu_quote_set_probes(g_q, tm[t], pr));
  }
  static token_ctx cx;
  cx.fee = fee; cx.mask = 4095; cx.left[0] = cx.left[1] = 0;
  uint32_t big = 65536;
  trjitt_gpu_quote_req_t *rq = calloc(big, sizeof(*rq));
  CK(rq);
  for (uint32_t i = 0; i < big; i++) {
    if (i < 4096) cx.amt[i] = 1000u + 137u * (uint64_t)i;
    rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm[i & 15u], .patch_len = 8, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm[i & 15u]) + 1u};
    w64(rq[i].patch, cx.amt[i & 4095u]);
  }
  const uint32_t sizes[] = {4096, 16384, 65536};
  bench(name, "interp", rq, g_max < 16384 ? g_max : 16384, check_token, &cx);
  compile(name, rq, 32);
  for (int k = 0; k < 3; k++) bench(name, "compiled", rq, sizes[k], check_token, &cx);
  printf("        units per call: %" PRId64 " / %" PRId64 " (fee at its maximum)\n", 200000 - cx.left[0], cx.left[1] ? 200000 - cx.left[1] : 0);
  submit_some(rq, 2048);
  check_reset(name);
  free(rq);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ d, p: captured calls */

typedef struct {
  uint32_t status, tmpl, n;
  uint64_t r0;
  int64_t  left;
  trjitt_gpu_region_t *reg;
  uint8_t **post;  /* per region, NULL when the call may not write it */
} cap_t;

typedef struct { const uint8_t *p; size_t n; } rd_t;
static const uint8_t *take(rd_t *r, size_t n) { CK(n <= r->n); const uint8_t *p = r->p; r->p += n; r->n -= n; return p; }
static uint64_t u64(rd_t *r) { return r64(take(r, 8)); }
static const uint8_t *blob(rd_t *r, size_t *n) { *n = (size_t)u64(r); return take(r, *n); }

static uint32_t sys_hash(const char *s) { /* murmur3-32, as in the ELF imports */
  uint32_t h = 0;
  size_t n = strlen(s);
  for (size_t i = 0; i < n; i += 4) {
    uint32_t k = 0;
    size_t m = n - i < 4 ? n - i : 4;
    memcpy(&k, s + i, m);
    k *= 0xcc9e2d51u; k = ((k << 15) | (k >> 17)) * 0x1b873593u; h ^= k;
    if (m == 4) h = ((h << 13) | (h >> 19)) * 5u + 0xe6546b64u;
  }
  h ^= (uint32_t)n; h = (h ^ (h >> 16)) * 0x85ebca6bu; h = (h ^ (h >> 13)) * 0xc2b2ae35u;
  return h ^ (h >> 16);
}

/* A captured run without CPIs as a template; 0 when it has one */
static int load_capture(const char *rel, uint32_t prog, cap_t *c) {
  size_t sz, en;
  uint8_t *raw = slurpf(&sz, g_records, rel);
  rd_t r = {raw, sz};
  CK(memcmp(take(&r, 8), "SVMRUN04", 8) == 0);
  take(&r, 88);
  blob(&r, &en);
  CK(u64(&r) == 16);
  const uint8_t *regs = take(&r, 128);
  uint64_t cu = u64(&r), heap = u64(&r);
  u64(&r);
  c->n = (uint32_t)u64(&r);
  c->reg = calloc(c->n, sizeof(*c->reg));
  c->post = calloc(c->n, sizeof(*c->post));
  CK(c->reg && c->post);
  uint32_t m = 0, *map = calloc(c->n, 4), *at = calloc(c->n, 4);
  CK(map && at);
  /* Adjacent ranges with the same permission become one */
  for (uint32_t i = 0; i < c->n; i++) {
    uint64_t off = u64(&r); u64(&r);
    uint64_t wr = u64(&r); u64(&r);
    size_t len;
    const uint8_t *b = blob(&r, &len);
    if (m && c->reg[m - 1].offset + c->reg[m - 1].len == off && c->reg[m - 1].writable == (wr == 1) && c->reg[m - 1].len + len <= 16384) {
      map[i] = m - 1; at[i] = c->reg[m - 1].len;
      uint8_t *nd = realloc((void *)(uintptr_t)c->reg[m - 1].data, c->reg[m - 1].len + len + 1);
      CK(nd);
      memcpy(nd + c->reg[m - 1].len, b, len);
      c->reg[m - 1].data = nd; c->reg[m - 1].len += (uint32_t)len;
      continue;
    }
    uint8_t *d = malloc(len + 1);
    CK(d);
    memcpy(d, b, len);
    c->reg[m] = (trjitt_gpu_region_t){.offset = (uint32_t)off, .len = (uint32_t)len, .data = d, .writable = wr == 1};
    map[i] = m++; at[i] = 0;
  }
  uint32_t raw_n = c->n;
  c->n = m;
  uint32_t hc = sys_hash("sol_invoke_signed_c"), hr = sys_hash("sol_invoke_signed_rust");
  int cpi = 0;
  for (uint64_t e = u64(&r); e; e--) {
    uint32_t k = (uint32_t)u64(&r);
    cpi |= k == hc || k == hr;
    take(&r, 88);
    for (uint64_t j = u64(&r); j; j--) { size_t l; u64(&r); blob(&r, &l); }
    take(&r, (size_t)u64(&r) * 8);
  }
  if (!cpi) {
    c->status = (uint32_t)u64(&r); u64(&r); c->r0 = u64(&r); c->left = (int64_t)u64(&r);
    for (uint64_t j = u64(&r); j; j--) {
      uint64_t i = u64(&r);
      size_t l;
      const uint8_t *b = blob(&r, &l);
      CK(i < raw_n);
      uint32_t t = map[i];
      if (!c->post[t]) { c->post[t] = malloc(c->reg[t].len + 1u); CK(c->post[t]); memcpy(c->post[t], c->reg[t].data, c->reg[t].len); }
      CK(at[i] + l <= c->reg[t].len);
      memcpy(c->post[t] + at[i], b, l);
    }
    trjitt_gpu_template_t t = {.program = prog, .compute_units = cu, .heap_bytes = (uint32_t)heap, .regions = c->reg, .n_regions = c->n,
                               .data_offset = (uint32_t)(r64(regs + 16) - 0x400000000ull)};
    Q(trjitt_gpu_quote_prepare_template(g_q, &t, &c->tmpl));
  }
  free(map); free(at); free(raw);
  return !cpi;
}

typedef struct { const cap_t *c; uint32_t n; } cap_ctx;
static int check_cap(uint32_t i, const trjitt_gpu_receipt_t *r, void *vp) {
  const cap_t *c = &((cap_ctx *)vp)->c[i % ((cap_ctx *)vp)->n];
  return r->status == c->status && r->units_left == c->left && (c->status || r->r0 == c->r0);
}

/* Every byte the captured calls could write, on every lane of one batch */
static void check_bytes(const char *name, const cap_t *c, uint32_t n) {
  trjitt_gpu_quote_req_t *rq = calloc(n, sizeof(*rq));
  trjitt_gpu_receipt_t *rc = calloc(n, sizeof(*rc));
  uint8_t *b = malloc(16u << 20);
  CK(rq && rc && b);
  uint64_t bytes = 0;
  for (uint32_t i = 0; i < n; i++) rq[i].tmpl = c[i].tmpl;
  trjitt_gpu_stats_t st;
  uint32_t step = 0;
  for (uint32_t lo = 0; lo < n; lo += step) {
    step = n - lo < 1024u ? n - lo : 1024u;
    Q(trjitt_gpu_quote_submit(g_q, rq + lo, step, rc, &st));
    CK(st.dispatches == 1);
    for (uint32_t i = 0; i < step; i++) {
      const cap_t *k = &c[lo + i];
      for (uint32_t t = 0; t < k->n; t++) {
        if (!k->post[t]) continue;
        CK(k->reg[t].len <= (16u << 20));
        Q(trjitt_gpu_quote_read_input(g_q, i, k->reg[t].offset, k->reg[t].len, b));
        if (memcmp(b, k->post[t], k->reg[t].len)) DIE("%s: call %u writes other bytes than the capture in range %u", name, lo + i, t);
        bytes += k->reg[t].len;
      }
    }
  }
  printf("[BYTES] %-20s %u calls: %" PRIu64 " writable input bytes equal to the capture\n", name, n, bytes);
  free(rq); free(rc); free(b);
}

static void suite_capture(const char *name, const char *id58, uint32_t want, uint32_t cow, uint32_t stack, int bytes) {
  open_q(1, stack, 32768, cow, g_max);
  uint8_t pid[32];
  unb58(id58, pid);
  char rel[128];
  snprintf(rel, sizeof(rel), "elf/%s.so", id58);
  size_t en;
  uint8_t *elf = slurpf(&en, g_records, rel);
  uint32_t prog, n = 0;
  Q(trjitt_gpu_quote_add_program(g_q, elf, en, pid, &prog));
  free(elf);
  cap_t *c = calloc(want, sizeof(*c));
  CK(c);
  char path[1200], a[128], b[128];
  snprintf(path, sizeof(path), "%s/order.txt", g_records);
  FILE *f = fopen(path, "r");
  CK(f);
  while (n < want && fscanf(f, "%127s %127s", a, b) == 2) if (!strcmp(a, id58)) n += (uint32_t)load_capture(b, prog, &c[n]);
  fclose(f);
  printf("[LOAD] %s: %u captured calls\n", name, n);
  CK(n);
  trjitt_gpu_quote_req_t *rq = calloc(g_max, sizeof(*rq));
  CK(rq);
  cap_ctx all = {c, n}, few = {c, n < 64 ? n : 64};
  trjitt_gpu_quote_req_t pr[32] = {{0}}; /* what to profile: a spread of distinct calls */
  uint32_t np = n < 32 ? n : 32;
  for (uint32_t i = 0; i < np; i++) pr[i].tmpl = c[(uint64_t)i * n / np].tmpl;
  if (bytes) {
    check_bytes(name, c, n);
    compile(name, pr, np);
    check_bytes(name, c, n);
    free(rq);
    trjitt_gpu_quote_close(g_q);
    return;
  }
  for (uint32_t i = 0; i < g_max; i++) rq[i].tmpl = c[i % few.n].tmpl;
  double t0 = bench(name, "interp", rq, g_max, check_cap, &few);
  compile(name, pr, np);
  double t1 = bench(name, "compiled", rq, g_max, check_cap, &few);
  for (uint32_t i = 0; i < n && i < g_max; i++) rq[i].tmpl = c[i].tmpl;
  bench(name, "slot-exact", rq, n < g_max ? n : g_max, check_cap, &all);
  printf("[SPEEDUP] %s: interpreter %.3f ms -> compiled %.3f ms = %.2fx\n", name, t0, t1, t0 / t1);
  submit_some(rq, g_max < 256 ? g_max : 256);
  check_reset(name);
  free(rq);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ w: fixtures with CPIs */

typedef struct { const uint8_t *key, *owner, *data; uint64_t lamports; uint32_t len, exec; } fx_acct;
typedef struct {
  const uint8_t *ref;       /* per-quote references: (units, rows), or NULL */
  const uint8_t *post;      /* one row block for every quote */
  uint64_t units, budget;
  size_t   row_bytes, at[4];
  uint32_t n_probes;
} fx_ctx;

static const uint8_t *fx_row(const fx_ctx *c, uint32_t i, uint64_t *units) {
  if (!c->ref) { *units = c->units; return c->post; }
  const uint8_t *p = c->ref + (size_t)i * (8u + c->row_bytes);
  *units = r64(p);
  return p + 8;
}
static int check_fx(uint32_t i, const trjitt_gpu_receipt_t *r, void *vp) {
  const fx_ctx *c = vp;
  uint64_t units;
  const uint8_t *row = fx_row(c, i, &units);
  int ok = r->status == 0 && r->r0 == 0 && (uint64_t)r->units_left == c->budget - units;
  for (uint32_t k = 0; k < c->n_probes; k++) ok &= r->probe[k] == r64(row + c->at[k]);
  return ok;
}

static void suite_fixture(const char *name, const char *file, const char *ref) {
  size_t n, pn = 0;
  uint8_t *in = slurpf(&n, g_fixtures, file);
  const uint8_t *h = in, *sys = in + 20, *pk = sys + 144;
  uint32_t np = r32(h), na = r32(h + 4), state = r32(h + 8), budget = r32(h + 12);
  const uint8_t *st = pk + 32u * np, *tx = st + state;
  CK(n == (size_t)(tx - in) + 288u && na <= 40);

  trjitt_gpu_quote_options_t o = {.shader_dir = g_inc, .pipeline_cache = g_cache, .max_lanes = g_max, .call_levels = 2,
                                  .stack_bytes = 65536, .heap_bytes = 32768, .cow_lines = 1, .stage_insns = g_stage_insns, .max_stages = 48};
  memcpy(o.clock, sys, 40);
  memcpy(o.rent, sys + 48, 17);
  if (trjitt_gpu_quote_open(&o, &g_q)) DIE("open: %s", trjitt_gpu_quote_error(NULL));
  uint32_t top = 0;
  for (uint32_t i = 0; i < np; i++) {
    char id[48], rel[80];
    uint32_t p;
    size_t en;
    b58(pk + 32u * i, id);
    snprintf(rel, sizeof(rel), "elf/%s.so", id);
    uint8_t *elf = slurpf(&en, g_records, rel);
    Q(trjitt_gpu_quote_add_program(g_q, elf, en, pk + 32u * i, &p));
    if (i == r32(tx)) top = p;
    free(elf);
  }
  fx_acct a[40];
  fx_ctx c = {.budget = budget, .units = r32(h + 16)};
  size_t row_at[40];
  for (uint32_t i = 0; i < na; i++) {
    const uint8_t *m = st + 96u * i;
    a[i] = (fx_acct){m, m + 32, st + 4u * (size_t)r32(m + 80), r64(m + 64), r32(m + 72), r32(m + 76)};
    row_at[i] = c.row_bytes;
    c.row_bytes += 48u + a[i].len;
  }
  uint32_t nm = r32(tx + 4), len = r32(tx + 12);
  CK(nm <= 40 && len <= 88);
  trjitt_gpu_account_t ga[40];
  uint32_t which[40];
  for (uint32_t i = 0; i < nm; i++) {
    uint32_t m = r32(tx + 32 + 4u * i), k = which[i] = m & 0xffffffu;
    ga[i] = (trjitt_gpu_account_t){.lamports = a[k].lamports, .data = a[k].data, .data_len = a[k].len,
                                   .is_signer = (m >> 25) & 1u, .is_writable = (m >> 24) & 1u, .executable = a[k].exec != 0};
    memcpy(ga[i].key, a[k].key, 32);
    memcpy(ga[i].owner, a[k].owner, 32);
  }
  trjitt_gpu_template_t t = {.program = top, .compute_units = budget, .heap_bytes = r32(tx + 284), .accounts = ga, .n_accounts = nm,
                             .data = tx + 192, .data_len = len};
  uint32_t tm;
  Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm));

  size_t ref_len = 0;
  if (ref) {
    /* gigabytes of reference rows: mapped, so only what a check reads is loaded */
    char p[1200];
    snprintf(p, sizeof(p), "%s/%s", g_fixtures, ref);
    c.ref = plat_map_file(p, &ref_len);
    if (!c.ref) DIE("cannot open %s", p);
    CK(ref_len >= (size_t)g_max * (8u + c.row_bytes));
  } else {
    char p[256];
    snprintf(p, sizeof(p), "%s", file);
    strcpy(strrchr(p, '.'), ".post");
    c.post = slurpf(&pn, g_fixtures, p);
    CK(pn == c.row_bytes);
  }
  /* Probe the balances of the writable token accounts */
  uint32_t pr[4] = {TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE};
  uint8_t tok[32], t22[32];
  unb58(TOKEN, tok); unb58(T22, t22);
  for (uint32_t i = 0; i < nm && c.n_probes < 4; i++) {
    uint32_t k = which[i], seen = 0;
    for (uint32_t j = 0; j < i; j++) seen |= which[j] == k;
    if (seen || !ga[i].is_writable || a[k].len < 165 || (memcmp(a[k].owner, tok, 32) && memcmp(a[k].owner, t22, 32))) continue;
    c.at[c.n_probes] = row_at[k] + 48u + 64u;
    pr[c.n_probes++] = trjitt_gpu_quote_account_offset(g_q, tm, i) + 64u;
  }
  Q(trjitt_gpu_quote_set_probes(g_q, tm, pr));

  trjitt_gpu_quote_req_t *rq = calloc(g_max, sizeof(*rq));
  CK(rq);
  for (uint32_t i = 0; i < g_max; i++) {
    rq[i].tmpl = tm;
    if (!ref) continue;
    rq[i].patch_offset = trjitt_gpu_quote_data_offset(g_q, tm) + 8u;
    rq[i].patch_len = 8;
    w64(rq[i].patch, r64(tx + 192 + 8) + i);
  }
  double t0 = bench(name, "interp", rq, g_max, check_fx, &c);
  compile(name, rq, 32);
  double t1 = bench(name, "compiled", rq, g_max, check_fx, &c);

  /* Owner, balance, length and data of every account, on the first lanes */
  uint32_t deep = g_max < 128 ? g_max : 128;
  trjitt_gpu_receipt_t *rc = calloc(deep, sizeof(*rc));
  uint8_t *b = malloc(11u << 20);
  CK(rc && b);
  Q(trjitt_gpu_quote_submit(g_q, rq, deep, rc, NULL));
  uint64_t bytes = 0;
  for (uint32_t i = 0; i < deep; i++) {
    uint64_t units;
    const uint8_t *row = fx_row(&c, i, &units);
    CK(check_fx(i, &rc[i], &c));
    for (uint32_t j = 0; j < nm; j++) {
      uint32_t k = which[j], at = trjitt_gpu_quote_account_offset(g_q, tm, j);
      const uint8_t *e = row + row_at[k];
      CK(r64(e + 40) == a[k].len);
      Q(trjitt_gpu_quote_read_input(g_q, i, at - 48u, 48u, b)); /* owner, lamports, length */
      if (memcmp(b, e, 48)) DIE("%s: quote %u account %u: owner, balance or length differs", name, i, j);
      if (a[k].len) Q(trjitt_gpu_quote_read_input(g_q, i, at, a[k].len, b));
      if (a[k].len && memcmp(b, e + 48, a[k].len)) DIE("%s: quote %u account %u: data differs", name, i, j);
      bytes += 48u + a[k].len;
    }
  }
  printf("[BYTES] %-20s %u quotes: owner, balance, length and data of all %u accounts equal to the reference (%" PRIu64 " bytes)\n",
         name, deep, nm, bytes);
  printf("[SPEEDUP] %s: interpreter %.3f ms -> compiled %.3f ms = %.2fx\n", name, t0, t1, t0 / t1);
  check_reset(name);
  if (c.ref) plat_unmap(c.ref, ref_len);
  free(rq); free(rc); free(b); free(in);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ c */

typedef struct { uint64_t a[4096], b[4096]; int64_t left[2]; } router_ctx;
static int check_router(uint32_t i, const trjitt_gpu_receipt_t *r, void *vp) {
  router_ctx *c = vp;
  uint64_t a = c->a[i & 4095u], b = c->b[i & 4095u], fee = fee_of(b);
  int64_t *left = &c->left[b > 500000u];
  if (!*left) *left = r->units_left;
  return r->status == 0 && r->r0 == 0 && r->probe[0] == 10000000u - a && r->probe[1] == 2000000u + a &&
         r->probe[2] == 10000000u - b && r->probe[3] == 2000000u + b - fee && r->units_left == *left;
}

/* Opens a context with the router and its two callees and prepares its template */
static uint32_t router_setup(uint32_t levels, uint32_t lanes, int with_t22) {
  open_q(levels, 32768, 32768, 1, lanes);
  uint8_t id[3][32];
  unb58(TOKEN, id[0]); unb58(T22, id[1]); memset(id[2], 0x52, 32);
  uint32_t p[3];
  size_t en;
  uint8_t *elf = slurpf(&en, g_corpus, "spl_token.so");
  Q(trjitt_gpu_quote_add_program(g_q, elf, en, id[0], &p[0])); free(elf);
  elf = slurpf(&en, g_corpus, "spl_token_2022.so");
  if (with_t22) Q(trjitt_gpu_quote_add_program(g_q, elf, en, id[1], &p[1]));
  free(elf);
  elf = slurp(g_router, &en);
  Q(trjitt_gpu_quote_add_program(g_q, elf, en, id[2], &p[2])); free(elf);
  uint8_t d[6][278] = {{0}}, ix[18] = {0};
  trjitt_gpu_account_t a[9];
  memset(a, 0, sizeof(a));
  for (int k = 0; k < 9; k++) { memset(a[k].key, 0x60 + k, 32); a[k].lamports = 3000000; }
  memcpy(a[7].key, id[0], 32); memcpy(a[8].key, id[1], 32);
  a[7].executable = a[8].executable = 1; a[6].is_signer = 1;
  for (int f = 0; f < 2; f++) {
    fill_mint(d[3 * f + 1], f);
    fill_token(d[3 * f], a[3 * f + 1].key, a[6].key, 10000000u, f);
    fill_token(d[3 * f + 2], a[3 * f + 1].key, a[6].key, 2000000u, f);
    for (int k = 0; k < 3; k++) {
      trjitt_gpu_account_t *x = &a[3 * f + k];
      memcpy(x->owner, id[f], 32);
      x->data = d[3 * f + k];
      x->data_len = k == 1 ? (f ? 278 : 82) : (f ? 182 : 165);
      x->is_writable = k != 1;
    }
  }
  w64(ix, 1000); w64(ix + 8, 2500); ix[16] = ix[17] = 6;
  trjitt_gpu_template_t t = {.program = p[2], .compute_units = 200000, .accounts = a, .n_accounts = 9, .data = ix, .data_len = 18};
  uint32_t tm, pr[4];
  Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm));
  const uint32_t at[4] = {0, 2, 3, 5};
  for (int k = 0; k < 4; k++) pr[k] = trjitt_gpu_quote_account_offset(g_q, tm, at[k]) + 64u;
  Q(trjitt_gpu_quote_set_probes(g_q, tm, pr));
  return tm;
}

/* Calls the service must not complete: the second CPI of each case cannot succeed */
static void router_refusals(void) {
  static const struct { const char *name; uint32_t levels; int t22; uint64_t a, b; uint32_t status; } k[] = {
      {"both transfers fit", 2, 1, 1000, 2500, 0},
      {"second callee fails: balance too small", 2, 1, 1000, 20000000, 10},
      {"first callee fails: balance too small", 2, 1, 20000000, 2500, 10},
      {"no call level left for a callee", 1, 1, 1000, 2500, TRJITT_GPU_NEEDS_CPU},
      {"second callee's program not added", 2, 0, 1000, 2500, TRJITT_GPU_NEEDS_CPU},
  };
  for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
    uint32_t tm = router_setup(k[i].levels, 32, k[i].t22);
    trjitt_gpu_quote_req_t rq = {.tmpl = tm, .patch_len = 16, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm)};
    trjitt_gpu_receipt_t rc;
    w64(rq.patch, k[i].a);
    w64(rq.patch + 8, k[i].b);
    Q(trjitt_gpu_quote_submit(g_q, &rq, 1, &rc, NULL));
    if (rc.status != k[i].status) DIE("cpi_router, %s: status %u, expected %u", k[i].name, rc.status, k[i].status);
    printf("[LIMIT] cpi_router | %-45s -> status %u\n", k[i].name, rc.status);
    trjitt_gpu_quote_close(g_q);
  }
}

static void suite_router(void) {
  router_refusals();
  uint32_t tm = router_setup(2, g_max, 1);
  static router_ctx c;
  trjitt_gpu_quote_req_t *rq = calloc(g_max, sizeof(*rq));
  CK(rq);
  for (uint32_t i = 0; i < 4096; i++) { c.a[i] = 1000u + 137u * i; c.b[i] = 2500u + 197u * i; }
  for (uint32_t i = 0; i < g_max; i++) {
    rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm, .patch_len = 16, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm)};
    w64(rq[i].patch, c.a[i & 4095u]);
    w64(rq[i].patch + 8, c.b[i & 4095u]);
  }
  double t0 = bench("cpi_router", "interp", rq, g_max, check_router, &c);
  compile("cpi_router", rq, 32);
  double t1 = bench("cpi_router", "compiled", rq, g_max, check_router, &c);
  printf("        units per call: %" PRId64 " / %" PRId64 "\n", 200000 - c.left[0], 200000 - c.left[1]);
  printf("[SPEEDUP] cpi_router: interpreter %.3f ms -> compiled %.3f ms = %.2fx\n", t0, t1, t0 / t1);
  check_reset("cpi_router");
  free(rq);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ h: limits and corner semantics */

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } ins_t;
#define R(d, s) (uint8_t)((d) | ((s) << 4))
#define TEXT_AT 0x120u
#define LDDW(d, v) {0x18, R(d, 0), 0, (int32_t)(uint32_t)(v)}, {0, 0, 0, (int32_t)(uint32_t)((uint64_t)(v) >> 32)}

/* A v0 ELF around `code`, entry at slot 0 */
static size_t tiny_elf(uint8_t *out, const ins_t *code, size_t n) {
  static const char names[] = "\0.text\0.shstrtab";
  size_t text = TEXT_AT, str = text + n * 8, sh = (str + sizeof(names) + 7) & ~(size_t)7;
  Elf64_Ehdr h = {.e_type = ET_DYN, .e_machine = 247, .e_version = 1, .e_entry = TEXT_AT, .e_shoff = sh, .e_ehsize = 64,
                  .e_shentsize = 64, .e_shnum = 3, .e_shstrndx = 2};
  memcpy(h.e_ident, ELFMAG "\2\1\1", 7);
  Elf64_Shdr s[3] = {{0},
                     {.sh_name = 1, .sh_type = SHT_PROGBITS, .sh_flags = SHF_ALLOC | SHF_EXECINSTR, .sh_addr = TEXT_AT, .sh_offset = text, .sh_size = n * 8},
                     {.sh_name = 7, .sh_type = SHT_STRTAB, .sh_offset = str, .sh_size = sizeof(names)}};
  memset(out, 0, sh + sizeof(s));
  memcpy(out, &h, sizeof(h));
  memcpy(out + text, code, n * 8);
  memcpy(out + str, names, sizeof(names));
  memcpy(out + sh, s, sizeof(s));
  return sh + sizeof(s);
}

typedef struct { const char *name; ins_t code[24]; uint32_t n, status; uint64_t r0; int64_t used; } limit_t;

static void run_limits(uint32_t stack, const limit_t *t, uint32_t n) {
  open_q(1, stack, 32768, 1, 4096);
  uint32_t tm[16];
  uint8_t elf[2048];
  CK(n <= 16);
  for (uint32_t i = 0; i < n; i++) {
    uint8_t id[32] = {9, (uint8_t)i};
    uint32_t p;
    Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, t[i].code, t[i].n), id, &p));
    trjitt_gpu_template_t tt = {.program = p, .compute_units = 5000, .heap_bytes = 65536, .data = (const uint8_t *)"12345678", .data_len = 8};
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &tm[i]));
  }
  trjitt_gpu_quote_req_t rq[4096];
  static trjitt_gpu_receipt_t rc[4096];
  memset(rq, 0, sizeof(rq));
  for (uint32_t i = 0; i < 4096; i++) rq[i].tmpl = tm[i % n];
  for (int pass = 0; pass < 2; pass++) {
    if (pass) Q(trjitt_gpu_quote_compile(g_q, rq, n, NULL));
    Q(trjitt_gpu_quote_submit(g_q, rq, 4096, rc, NULL));
    for (uint32_t i = 0; i < 4096; i++) {
      const limit_t *e = &t[i % n];
      if (rc[i].status != e->status || (!e->status && rc[i].r0 != e->r0) || (e->used >= 0 && 5000 - rc[i].units_left != e->used)) {
        DIE("%s (%s): status %u r0 %" PRIu64 " used %" PRId64 ", expected %u %" PRIu64 " %" PRId64, e->name, pass ? "compiled" : "interpreter",
            rc[i].status, rc[i].r0, 5000 - rc[i].units_left, e->status, e->r0, e->used);
      }
    }
  }
  for (uint32_t i = 0; i < n; i++) printf("[LIMIT] stack=%3u KiB | %-58s -> status %u\n", stack / 1024u, t[i].name, t[i].status);
  trjitt_gpu_quote_close(g_q);
}

/* A store at an address the quote chooses, after loading what is there: any leftover of an earlier
   batch shows up in r0. The address moves over the whole stack and heap from batch to batch. */
static void run_reset_sweep(void) {
  open_q(1, 65536, 32768, 1, 4096);
  const ins_t code[] = {
      {0x79, R(3, 2), 0, 0},    /* r3 = address */
      {0x79, R(0, 3), 0, 0},    /* r0 = [r3] */
      {0x7a, R(3, 0), 0, -1},   /* [r3] = ~0 */
      {0x95, 0, 0, 0},
  };
  uint8_t elf[2048], id[32] = {8}, ix[8] = {0};
  uint32_t p, tm;
  Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, code, 4), id, &p));
  trjitt_gpu_template_t tt = {.program = p, .compute_units = 100, .data = ix, .data_len = 8};
  Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &tm));
  trjitt_gpu_quote_req_t *rq = calloc(4096, sizeof(*rq));
  trjitt_gpu_receipt_t *rc = calloc(4096, sizeof(*rc));
  CK(rq && rc);
  uint64_t seed = 0x9e3779b97f4a7c15ull;
  uint32_t stores = 0;
  for (int batch = 0; batch < 48; batch++) {
    for (uint32_t i = 0; i < 4096; i++) {
      seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
      uint64_t at = (seed & 1) ? 0x200000000ull + (seed >> 8) % 65529u : 0x300000000ull + (seed >> 8) % 32761u;
      rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm, .patch_len = 8, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm)};
      w64(rq[i].patch, at);
    }
    if (batch == 24) Q(trjitt_gpu_quote_compile(g_q, rq, 32, NULL));
    Q(trjitt_gpu_quote_submit(g_q, rq, 4096, rc, NULL));
    for (uint32_t i = 0; i < 4096; i++) {
      if (rc[i].status || rc[i].r0) DIE("reset sweep: batch %d lane %u: status %u, found %" PRIx64, batch, i, rc[i].status, rc[i].r0);
    }
    stores += 4096;
  }
  uint32_t dirty = 0;
  Q(trjitt_gpu_quote_check_reset(g_q, &dirty, NULL));
  CK(!dirty);
  printf("[LIMIT] %u stores at random stack and heap addresses over 48 batches: every one found zero first\n", stores);
  free(rq); free(rc);
  trjitt_gpu_quote_close(g_q);
}

/* What the runtime checks after a program: lamports it created must not pass as success */
static void run_account_checks(void) {
  open_q(1, 65536, 32768, 1, 64);
  const ins_t mint_lamports[] = {{0x79, R(3, 1), 80, 0}, {0x07, R(3, 0), 0, 1}, {0x7b, R(1, 3), 80, 0}, {0xb7, 0, 0, 0}, {0x95, 0, 0, 0}};
  const ins_t rewrite_same[] = {{0x79, R(3, 1), 80, 0}, {0x07, R(3, 0), 0, 0}, {0x7b, R(1, 3), 80, 0}, {0xb7, 0, 0, 0}, {0x95, 0, 0, 0}};
  uint8_t elf[2048];
  trjitt_gpu_quote_req_t rq[2];
  trjitt_gpu_receipt_t rc[2];
  memset(rq, 0, sizeof(rq));
  for (int k = 0; k < 2; k++) {
    uint8_t id[32] = {7, (uint8_t)k};
    uint32_t p;
    Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, k ? rewrite_same : mint_lamports, 5), id, &p));
    trjitt_gpu_account_t a = {.lamports = 1000, .is_writable = 1};
    memcpy(a.owner, id, 32);
    trjitt_gpu_template_t tt = {.program = p, .compute_units = 100, .accounts = &a, .n_accounts = 1};
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &rq[k].tmpl));
  }
  Q(trjitt_gpu_quote_submit(g_q, rq, 2, rc, NULL));
  CK(rc[0].status == TRJITT_GPU_NEEDS_CPU && rc[1].status == 0 && rc[1].units_left == 95);
  printf("[LIMIT] a program that creates a lamport is refused; one that rewrites the same balance passes\n");
  trjitt_gpu_quote_close(g_q);
}

/* sol_invoke_signed_c with every structure prebuilt in the instruction data, so each case can bend one
   field: a System transfer of `amount` from account 0 to account 1. */
static void run_system_transfers(void) {
  open_q(2, 65536, 32768, 1, 64);
  enum { DATA = 8 + 3 * (88 + 10240 + 8) + 8, METAS = 0, INFOS = 32, IX = 200, ARG = 240, LEN = 252 };
  const uint64_t in = 0x400000000ull, d = in + DATA;
  const ins_t code[] = {LDDW(1, d + IX), LDDW(2, d + INFOS), {0xb7, R(3, 0), 0, 3}, {0xb7, R(4, 0), 0, 0}, {0xb7, R(5, 0), 0, 0},
                        {0x85, R(0, 15), 0, (int32_t)sys_hash("sol_invoke_signed_c")}, {0x95, 0, 0, 0}};
  uint8_t elf[2048], id[32] = {6};
  uint32_t p;
  Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, code, sizeof(code) / 8), id, &p));
  static const struct { const char *name; uint64_t amount; int bend; uint32_t status; } k[] = {
      {"fits", 250, 0, 0},
      {"more than the balance", 1001, 0, TRJITT_GPU_NEEDS_CPU},
      {"payer is not a signer of the call", 250, 1, TRJITT_GPU_NEEDS_CPU},
      {"receiver is not writable in the caller", 250, 2, TRJITT_GPU_NEEDS_CPU},
      {"AccountInfo lamports pointer moved", 250, 3, TRJITT_GPU_NEEDS_CPU},
  };
  for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
    trjitt_gpu_account_t a[3];
    memset(a, 0, sizeof(a));
    a[0].key[0] = 1; a[1].key[0] = 2; /* account 2: the System program, key 0 */
    a[0].lamports = 1000; a[1].lamports = 5; a[2].lamports = 1;
    a[0].is_signer = k[i].bend != 1; a[0].is_writable = 1; a[1].is_writable = k[i].bend != 2; a[2].executable = 1;
    uint8_t x[LEN] = {0};
    for (uint64_t j = 0; j < 3; j++) {
      uint64_t at = in + 8 + j * (88 + 10240 + 8);
      uint8_t *f = x + INFOS + 56 * j;
      w64(f, at + 8); w64(f + 8, at + 72 + (k[i].bend == 3 && j == 0 ? 8 : 0)); w64(f + 24, at + 88); w64(f + 32, at + 40);
      if (j < 2) { w64(x + METAS + 16 * j, at + 8); x[METAS + 16 * j + 8] = 1; x[METAS + 16 * j + 9] = j == 0; }
    }
    w64(x + IX, in + 8 + 2 * (88 + 10240 + 8) + 8); w64(x + IX + 8, d + METAS); w64(x + IX + 16, 2); w64(x + IX + 24, d + ARG); w64(x + IX + 32, 12);
    x[ARG] = 2; w64(x + ARG + 4, k[i].amount);
    trjitt_gpu_template_t tt = {.program = p, .compute_units = 5000, .accounts = a, .n_accounts = 3, .data = x, .data_len = LEN};
    trjitt_gpu_quote_req_t rq = {0};
    trjitt_gpu_receipt_t rc;
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &rq.tmpl));
    CK(trjitt_gpu_quote_data_offset(g_q, rq.tmpl) == DATA);
    uint32_t pr[4] = {trjitt_gpu_quote_account_offset(g_q, rq.tmpl, 0) - 16, trjitt_gpu_quote_account_offset(g_q, rq.tmpl, 1) - 16,
                      TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE};
    Q(trjitt_gpu_quote_set_probes(g_q, rq.tmpl, pr));
    Q(trjitt_gpu_quote_submit(g_q, &rq, 1, &rc, NULL));
    /* 7 instructions, 946 for the CPI, 150 for the System program */
    if (rc.status != k[i].status || (!rc.status && (rc.probe[0] != 750 || rc.probe[1] != 255 || 5000 - rc.units_left != 7 + 946 + 150))) {
      DIE("system transfer, %s: status %u balances %" PRIu64 " %" PRIu64 " used %" PRId64, k[i].name, rc.status, rc.probe[0], rc.probe[1], 5000 - rc.units_left);
    }
    printf("[LIMIT] System transfer by CPI | %-41s -> status %u\n", k[i].name, rc.status);
  }
  trjitt_gpu_quote_close(g_q);
}

/* A second top-level call: what it inherits, and the ways it may and may not close an account.
   Account 0 (8 bytes of data, 700 lamports) belongs to the second program, account 1 to the first,
   account 2 only the second call has. */
static void run_later_calls(void) {
  open_q(2, 65536, 32768, 1, 64);
  enum { LAM0 = 8 + 72, OWN0 = 8 + 40, LEN0 = 8 + 80, A1 = 8 + 88 + 8 + 10240 + 8, LAM1 = A1 + 72 };
#define ST0(off) {0x7a, R(1, 0), (off), 0}
#define CLOSE ST0(LAM0), ST0(OWN0), ST0(OWN0 + 8), ST0(OWN0 + 16), ST0(OWN0 + 24), ST0(LEN0)
#define PAY(extra) {0x79, R(3, 1), LAM0, 0}, {0x79, R(4, 1), LAM1, 0}, {0x0f, R(4, 3), 0, 0}, {0x07, R(4, 0), 0, (extra)}, {0x7b, R(1, 4), LAM1, 0}
#define RET(v) {0xb7, 0, 0, (v)}, {0x95, 0, 0, 0}
  const ins_t set_return[] = {{0xb7, R(2, 0), 0, 8}, {0x85, R(0, 15), 0, (int32_t)sys_hash("sol_set_return_data")}, RET(0)};
  const ins_t fails[] = {RET(5)};
  const ins_t quiet[] = {RET(0)}, closes[] = {PAY(0), CLOSE, RET(0)}, burns[] = {CLOSE, RET(0)}, mints[] = {PAY(1), CLOSE, RET(0)};
  const ins_t keeps[] = {ST0(OWN0), ST0(OWN0 + 8), ST0(OWN0 + 16), ST0(OWN0 + 24), ST0(LEN0), RET(0)};
  const ins_t gives[] = {PAY(0), CLOSE, {0x7a, R(1, 0), OWN0, 1}, RET(0)};
#define P(c) (c), sizeof(c) / sizeof(ins_t)
  const struct { const char *name; const ins_t *first; size_t n1; const ins_t *then; size_t n2; uint32_t status; uint64_t r0; int64_t used; uint32_t ret; uint64_t data, to; } k[] = {
      {"return data of the first call is gone after the second", P(set_return), P(quiet), 0, 0, -1, 0, 77, 300},
      {"the first call fails: the second does not run", P(fails), P(closes), 0, 5, 2, 0, 77, 300},
      {"the second call fails", P(quiet), P(fails), 10, 5, 4, 0, 77, 300},
      {"closes its account to another: the data reads as zero", P(quiet), P(closes), 0, 0, 15, 0, 0, 1000},
      {"closes it and the lamports vanish", P(quiet), P(burns), TRJITT_GPU_NEEDS_CPU, 0, -1, 0, 0, 0},
      {"closes it and pays out one lamport too many", P(quiet), P(mints), TRJITT_GPU_NEEDS_CPU, 0, -1, 0, 0, 0},
      {"gives it up but leaves lamports in it", P(quiet), P(keeps), TRJITT_GPU_NEEDS_CPU, 0, -1, 0, 0, 0},
      {"empties it for an owner that is not System", P(quiet), P(gives), TRJITT_GPU_NEEDS_CPU, 0, -1, 0, 0, 0},
  };
  uint8_t elf[2048];
  for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
    uint8_t id[2][32] = {{5, (uint8_t)i, 1}, {5, (uint8_t)i, 2}}, data[8] = {77};
    uint32_t p[2];
    Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, k[i].first, k[i].n1), id[0], &p[0]));
    Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, k[i].then, k[i].n2), id[1], &p[1]));
    trjitt_gpu_account_t a[3];
    memset(a, 0, sizeof(a));
    for (int j = 0; j < 3; j++) { a[j].key[0] = (uint8_t)(j + 1); a[j].is_writable = 1; }
    memcpy(a[0].owner, id[1], 32); memcpy(a[1].owner, id[0], 32);
    a[0].lamports = 700; a[1].lamports = 300; a[2].lamports = 9;
    a[0].data = data; a[0].data_len = 8;
    trjitt_gpu_call_t then = {.program = p[1], .accounts = a, .n_accounts = 3};
    trjitt_gpu_template_t tt = {.program = p[0], .compute_units = 5000, .accounts = a, .n_accounts = 2, .then = &then, .n_then = 1};
    trjitt_gpu_quote_req_t rq = {0};
    trjitt_gpu_receipt_t rc;
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &rq.tmpl));
    uint32_t pr[4] = {trjitt_gpu_quote_account_offset(g_q, rq.tmpl, 0), trjitt_gpu_quote_account_offset(g_q, rq.tmpl, 1) - 16,
                      TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE};
    Q(trjitt_gpu_quote_set_probes(g_q, rq.tmpl, pr));
    Q(trjitt_gpu_quote_submit(g_q, &rq, 1, &rc, NULL));
    if (rc.status != k[i].status || (k[i].status != TRJITT_GPU_NEEDS_CPU && (rc.r0 != k[i].r0 || rc.return_data_len != k[i].ret)) ||
        (k[i].used >= 0 && 5000 - rc.units_left != k[i].used) || (!rc.status && (rc.probe[0] != k[i].data || rc.probe[1] != k[i].to))) {
      DIE("later call, %s: status %u r0 %" PRIu64 " used %" PRId64 " return %u data %" PRIu64 " lamports %" PRIu64, k[i].name, rc.status, rc.r0,
          5000 - rc.units_left, rc.return_data_len, rc.probe[0], rc.probe[1]);
    }
    printf("[LIMIT] later call | %-55s -> status %u\n", k[i].name, rc.status);
    if (i == 6) { trjitt_gpu_quote_close(g_q); open_q(2, 65536, 32768, 1, 64); } /* 16 programs at most */
  }
  trjitt_gpu_quote_close(g_q);
}

static void suite_limits(void) {
  const uint64_t text = 0x100000000ull + TEXT_AT;
  const int32_t poseidon = (int32_t)sys_hash("sol_poseidon");
#define CALL(rel) {0x85, R(0, 1), 0, (rel)}
#define EXIT {0x95, 0, 0, 0}
  const limit_t small[] = {
      {"recursion past the lane's frames", {CALL(-1), EXIT}, 2, TRJITT_GPU_NEEDS_CPU, 0, -1},
      {"store above the lane stack, inside the guest's 256 KiB", {LDDW(3, 0x200000000ull + 200000), {0x7a, R(3, 0), 0, 1}, EXIT}, 4, TRJITT_GPU_NEEDS_CPU, 0, -1},
      {"store above the guest stack", {LDDW(3, 0x200000000ull + 262144), {0x7a, R(3, 0), 0, 1}, EXIT}, 4, 3, 0, 2},
      {"store above the lane heap, inside the guest's 64 KiB", {LDDW(3, 0x300000000ull + 40000), {0x7a, R(3, 0), 0, 1}, EXIT}, 4, TRJITT_GPU_NEEDS_CPU, 0, -1},
      {"store above the guest heap", {LDDW(3, 0x300000000ull + 65536), {0x7a, R(3, 0), 0, 1}, EXIT}, 4, 3, 0, 2},
      {"syscall no stage implements", {{0x85, R(0, 15), 0, poseidon}, EXIT}, 2, TRJITT_GPU_NEEDS_CPU, 0, -1},
      {"sol abort", {{0x85, R(0, 15), 0, (int32_t)sys_hash("abort")}, EXIT}, 2, 7, 0, 1},
      {"callx to an unaligned address: the slot index truncates", {LDDW(3, text + 5 * 8 + 3), {0x8d, 0, 0, 3}, EXIT, {0xb7, 0, 0, 1}, {0xb7, 0, 0, 7}, EXIT}, 7, 0, 7, 5},
      {"callx below the text section", {LDDW(3, text - 8), {0x8d, 0, 0, 3}, EXIT}, 4, 5, 0, 2},
      {"callx past the last slot", {LDDW(3, text + 32), {0x8d, 0, 0, 3}, EXIT}, 4, 5, 0, 2},
  };
  run_limits(65536, small, sizeof(small) / sizeof(small[0]));
#define DEEP(limit) {{0xb7, R(1, 0), 0, 0}, CALL(1), EXIT, {0x07, R(1, 0), 0, 1}, {0xa5, R(1, 0), 3, (limit)}, LDDW(2, 8), {0x8d, 0, 0, 2}, CALL(-6), EXIT}
  const limit_t full[] = {
      {"recursion to the guest's call depth", {CALL(-1), EXIT}, 2, 4, 0, 64},
      {"callx to a bad target at full depth: depth is checked first", DEEP(63), 10, 4, 0, 192},
      {"callx to a bad target one frame earlier", DEEP(62), 10, 5, 0, 189},
  };
  run_limits(262144, full, sizeof(full) / sizeof(full[0]));
  run_reset_sweep();
  run_account_checks();
  run_system_transfers();
  run_later_calls();
}

int main(int argc, char **argv) {
  setbuf(stdout, NULL);
  const char *suites = "htfdDpPcwxa";
  for (int i = 1; i + 1 < argc; i += 2) {
    const char *k = argv[i], *v = argv[i + 1];
    if (!strcmp(k, "--include")) g_inc = v;
    else if (!strcmp(k, "--corpus")) g_corpus = v;
    else if (!strcmp(k, "--records")) g_records = v;
    else if (!strcmp(k, "--fixtures")) g_fixtures = v;
    else if (!strcmp(k, "--router")) g_router = v;
    else if (!strcmp(k, "--pipeline-cache")) g_cache = v;
    else if (!strcmp(k, "--suites")) suites = v;
    else if (!strcmp(k, "--reps")) g_reps = (uint32_t)atoi(v);
    else if (!strcmp(k, "--lanes")) g_max = ((uint32_t)atoi(v) + 31u) & ~31u;
    else if (!strcmp(k, "--stage-insns")) g_stage_insns = (uint32_t)atoi(v);
    else DIE("unknown option %s", k);
  }
  if (strchr(suites, 'h')) suite_limits();
  if (strchr(suites, 't')) suite_token(0);
  if (strchr(suites, 'f')) suite_token(1);
  if (g_records && strchr(suites, 'd')) suite_capture("dammHkt7jm", "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN", 1526, 32, 98304, 0);
  if (g_records && strchr(suites, 'D')) suite_capture("dammHkt7jm", "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN", 1526, 32, 98304, 1);
  if (g_records && strchr(suites, 'p')) suite_capture("raydium_cpmm", "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C", 16, 1, 98304, 0);
  if (g_records && strchr(suites, 'P')) suite_capture("raydium_cpmm", "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C", 16, 1, 98304, 1);
  if (g_router && strchr(suites, 'c')) suite_router();
  if (g_records && g_fixtures && strchr(suites, 'w')) suite_fixture("whirlpool", "285.bin", "285-16384.ref");
  if (g_records && g_fixtures && strchr(suites, 'x')) suite_fixture("whirlpool+fee", "fee.bin", "fee-16384.ref");
  if (g_records && g_fixtures && strchr(suites, 'a')) suite_fixture("pumpswap", "pumpswap.bin", NULL);
  printf("ALL SELECTED SUITES PASSED\n");
  return 0;
}
