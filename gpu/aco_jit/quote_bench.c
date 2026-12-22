/* Benchmark and check of libtrjitt_gpu_quote through its public header only.

     h  device limits, call-depth and callx order, and the touched-only reset under random stores
     t  SPL Token TransferChecked, f  Token-2022 TransferChecked with a transfer fee: amount sweeps,
        checked against the transfer law on every receipt
     d  every CPI-free dammHkt7jm call captured in mainnet slot 482,653,434, against the captured status, units
        and r0;  D  the same calls, every writable byte
     p, P  the same for raydium_cpmm calls with PDA derivation
     w  Whirlpool swaps through CPIs into SPL Token and Token-2022, x  the same with a transfer fee:
        amount sweeps against per-amount reference results
     a  a captured PumpSwap swap with its seven CPIs: an amount sweep against per-amount reference results
     b  a captured Pump.fun bonding-curve buy, the same way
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
static const char *g_inc = ".", *g_corpus = "../../corpus/mainnet", *g_records, *g_fixtures, *g_router, *g_cache, *g_trace;
static uint32_t g_reps = 9, g_max = 16384, g_stage_insns, g_rounds, g_cu_sweep, g_stack, g_heap, g_lane_gib;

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
                                  .template_bytes = 1ull << 30, .round_timing = g_rounds};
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

/* `total` quotes in one submission, the first n of them repeated: batches of max_lanes, two in flight */
static uint32_t g_stream, g_stack; /* 0: the suite's own */
static void stream(const char *name, const trjitt_gpu_quote_req_t *rq, uint32_t n, uint32_t total, check_fn check, void *ctx) {
  trjitt_gpu_quote_req_t *all = malloc(total * sizeof(*all));
  trjitt_gpu_receipt_t *rc = calloc(total, sizeof(*rc));
  double host[64], dev[64];
  trjitt_gpu_stats_t st;
  CK(all && rc && g_reps < 64);
  for (uint32_t i = 0; i < total; i++) all[i] = rq[i % n];
  for (uint32_t r = 0; r <= g_reps; r++) {
    memset(rc, 0xee, total * sizeof(*rc));
    Q(trjitt_gpu_quote_submit(g_q, all, total, rc, &st));
    uint32_t bad = 0;
    for (uint32_t i = 0; i < total; i++) bad += !check(i % n, &rc[i], ctx);
    if (bad) DIE("%s stream: %u of %u receipts wrong in submission %u", name, bad, total, r);
    if (r) { host[r - 1] = st.host_ms; dev[r - 1] = st.device_ms; }
  }
  qsort(host, g_reps, 8, by_value); qsort(dev, g_reps, 8, by_value);
  double h = host[g_reps / 2];
  printf("[STREAM] %-19s n=%7u | host %8.3f ms (best %8.3f) | device span %8.3f ms | %10.1f k/s host-to-host | submits=%u dispatches=%u | mismatches=0\n",
         name, total, h, host[0], dev[g_reps / 2], total / h, st.submits, st.dispatches);
  free(all); free(rc);
}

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
         "rounds=%u submits=%u dispatches=%u lane=%u B x%u in %u buffers | mismatches=0\n",
         name, tier, n, h, host[0], dev[g_reps / 2], reset[g_reps / 2], n / h, n / dev[g_reps / 2], st.rounds, st.submits, st.dispatches,
         st.lane_state_bytes, st.lanes_per_dispatch, st.lane_buffers);
  printf("        groups per stage:");
  for (uint32_t s = 0; s < st.n_stages; s++) printf(" %s%" PRIu64, s == 0 ? "interp=" : s == st.n_stages - 2 ? "crypto=" : s == st.n_stages - 1 ? "cpi=" : "", st.stage_groups[s]);
  printf("\n");
  if (g_rounds) {
    /* the last batch, round by round: time, then the stages that ran and their groups */
    double ms, sum = 0;
    uint32_t g[64];
    for (uint32_t r = 0; trjitt_gpu_quote_round(g_q, r, &ms, g) == 0; r++) {
      sum += ms;
      printf("        round %3u %7.3f ms |", r, ms);
      for (uint32_t s = 0; s < st.n_stages; s++) {
        if (g[s]) printf(" %s%u:%u", s == 0 ? "interp" : s == st.n_stages - 2 ? "crypto" : s == st.n_stages - 1 ? "cpi" : "s", s, g[s]);
      }
      printf("\n");
    }
    printf("        rounds sum %.3f ms\n", sum);
  }
  free(rc);
  if (g_stream > n && strcmp(tier, "compiled") == 0) stream(name, rq, n, g_stream, check, ctx);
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
  open_q(1, g_stack ? g_stack : stack, 32768, cow, g_max);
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
  const uint8_t *ref;       /* a full row per quote: (units, every account), or NULL */
  const uint8_t *slim;      /* a slim row per quote: (units, per account its 48-byte header and up to 72 data bytes), or NULL */
  const uint8_t *full;      /* with `slim`: a full row for every full_step-th quote */
  const uint8_t *post;      /* one row block for every quote */
  uint64_t units, budget;
  size_t   row_bytes, slim_bytes, at[4], slim_at[4];
  uint32_t n_probes, full_step;
} fx_ctx;

/* The reference of quote i: its units, and its full row (NULL when only a slim one exists) */
static const uint8_t *fx_row(const fx_ctx *c, uint32_t i, uint64_t *units) {
  if (c->slim) {
    *units = r64(c->slim + (size_t)i * (8u + c->slim_bytes));
    return i % c->full_step ? NULL : c->full + (size_t)(i / c->full_step) * (8u + c->row_bytes) + 8;
  }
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
  if (c->slim) row = c->slim + (size_t)i * (8u + c->slim_bytes) + 8;
  for (uint32_t k = 0; k < c->n_probes; k++) ok &= r->probe[k] == r64(row + (c->slim ? c->slim_at[k] : c->at[k]));
  return ok;
}

/* A reference file of at least `need` bytes, mapped (gigabytes: only what a check reads is loaded); NULL when absent */
static const uint8_t *map_rows(const char *name, size_t need) {
  char p[1200];
  size_t len = 0;
  snprintf(p, sizeof(p), "%s/%s", g_fixtures, name);
  const uint8_t *m = plat_map_file(p, &len);
  if (m && len < need) DIE("%s holds %zu bytes, %zu needed", p, len, need);
  return m;
}

/* `ref` names the per-quote references: <ref>-<quotes>.slim and .full when they exist (see
   gpu/elf_megakernel/cpu), else <ref>-16384.ref with a full row per quote. Quote i carries the
   captured amount + i * step in the u64 at `at` of the instruction data. */
static void suite_fixture(const char *name, const char *file, const char *ref, uint32_t at, int64_t step) {
  size_t n, pn = 0;
  uint8_t *in = slurpf(&n, g_fixtures, file);
  const uint8_t *h = in, *sys = in + 20, *pk = sys + 144;
  uint32_t np = r32(h), na = r32(h + 4), state = r32(h + 8), budget = r32(h + 12);
  const uint8_t *st = pk + 32u * np, *tx = st + state;
  CK(n == (size_t)(tx - in) + 288u && na <= 40);

  trjitt_gpu_quote_options_t o = {.shader_dir = g_inc, .pipeline_cache = g_cache, .max_lanes = g_max, .call_levels = 2,
                                  .stack_bytes = g_stack ? g_stack : 65536, .heap_bytes = g_heap ? g_heap : 32768, .cow_lines = 1,
                                  .stage_insns = g_stage_insns, .max_stages = 48, .lane_bytes = (uint64_t)g_lane_gib << 30,
                                  .round_timing = g_rounds, .trace_dump = g_trace};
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
  size_t row_at[40], slim_row_at[40];
  for (uint32_t i = 0; i < na; i++) {
    const uint8_t *m = st + 96u * i;
    a[i] = (fx_acct){m, m + 32, st + 4u * (size_t)r32(m + 80), r64(m + 64), r32(m + 72), r32(m + 76)};
    row_at[i] = c.row_bytes;
    c.row_bytes += 48u + a[i].len;
    slim_row_at[i] = c.slim_bytes;
    c.slim_bytes += 48u + (a[i].len < 72u ? a[i].len : 72u);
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

  if (ref) {
    char p[256];
    c.full_step = g_max / 128u ? g_max / 128u : 1u;
    snprintf(p, sizeof(p), "%s-%u.slim", ref, g_max);
    c.slim = map_rows(p, (size_t)g_max * (8u + c.slim_bytes));
    snprintf(p, sizeof(p), "%s-%u.full", ref, g_max);
    if (c.slim) c.full = map_rows(p, (size_t)((g_max + c.full_step - 1u) / c.full_step) * (8u + c.row_bytes));
    if (c.slim && !c.full) DIE("%s is missing beside its .slim", p);
    snprintf(p, sizeof(p), "%s-16384.ref", ref);
    if (!c.slim) c.ref = map_rows(p, (size_t)g_max * (8u + c.row_bytes));
    if (!c.slim && !c.ref) DIE("no reference rows for %u quotes of %s", g_max, ref);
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
    c.slim_at[c.n_probes] = slim_row_at[k] + 48u + 64u;
    pr[c.n_probes++] = trjitt_gpu_quote_account_offset(g_q, tm, i) + 64u;
  }
  Q(trjitt_gpu_quote_set_probes(g_q, tm, pr));

  trjitt_gpu_quote_req_t *rq = calloc(g_max, sizeof(*rq));
  CK(rq);
  for (uint32_t i = 0; i < g_max; i++) {
    rq[i].tmpl = tm;
    if (!ref) continue;
    rq[i].patch_offset = trjitt_gpu_quote_data_offset(g_q, tm) + at;
    rq[i].patch_len = 8;
    w64(rq[i].patch, r64(tx + 192 + at) + (uint64_t)((int64_t)i * step));
  }
  double t0 = bench(name, "interp", rq, g_max, check_fx, &c);
  /* The sample spans the batch: a path only the larger amounts take belongs in the same stages */
  trjitt_gpu_quote_req_t sample[32];
  for (uint32_t i = 0; i < 32; i++) sample[i] = rq[(uint64_t)i * (g_max - 1u) / 31u];
  compile(name, sample, 32);
  double t1 = bench(name, "compiled", rq, g_max, check_fx, &c);

  if (g_cu_sweep) {
    /* Where the time goes along the call: the same batch cut off at growing compute budgets. A lane
       that runs out ends there, so the device time of budget B is the time of the call's first B units. */
    trjitt_gpu_quote_req_t *cut = calloc(g_max, sizeof(*cut));
    trjitt_gpu_receipt_t *cr = calloc(g_max, sizeof(*cr));
    CK(cut && cr);
    double prev = 0;
    for (uint64_t b = g_cu_sweep; b < c.units + 2u * g_cu_sweep; b += g_cu_sweep) {
      trjitt_gpu_stats_t st;
      double best = 1e9;
      for (uint32_t i = 0; i < g_max; i++) { cut[i] = rq[i]; cut[i].compute_units = b; }
      for (int r = 0; r < 4; r++) {
        Q(trjitt_gpu_quote_submit(g_q, cut, g_max, cr, &st));
        if (r && st.device_ms - st.reset_ms < best) best = st.device_ms - st.reset_ms;
      }
      printf("[SWEEP] %-12s budget %7" PRIu64 " | status %3u | rounds %3u | %7.3f ms | +%6.3f ms | interp %" PRIu64 " crypto %" PRIu64 " cpi %" PRIu64 "\n",
             name, b, cr[0].status, st.rounds, best, best - prev, st.stage_groups[0] * 32u / g_max, st.stage_groups[st.n_stages - 2] * 32u / g_max,
             st.stage_groups[st.n_stages - 1] * 32u / g_max);
      prev = best;
    }
    free(cut); free(cr);
  }

  /* Owner, balance, length and data of every account: on 128 lanes spread over a full batch when
     the references have a full row for them, else on the first 128 */
  uint32_t deep = g_max < 128 ? g_max : 128, stride = c.slim ? c.full_step : c.ref ? g_max / deep : 1u;
  uint32_t batch = stride > 1u ? g_max : deep;
  trjitt_gpu_receipt_t *rc = calloc(batch, sizeof(*rc));
  uint8_t *b = malloc(11u << 20);
  CK(rc && b);
  trjitt_gpu_stats_t ds;
  Q(trjitt_gpu_quote_submit(g_q, rq, batch, rc, &ds));
  uint64_t bytes = 0;
  /* Accounts can be read for the lanes of the last dispatch: a batch that took several goes again in pieces of one */
  uint32_t room = ds.dispatches > 1u ? ds.lanes_per_dispatch : batch, from = 0;
  for (uint32_t d = 0; d < deep; d++) {
    uint32_t i = d * stride;
    if (room < batch && (d == 0 || i >= from + room)) {
      if (d) from += room;
      Q(trjitt_gpu_quote_submit(g_q, rq + from, batch - from < room ? batch - from : room, rc + from, NULL));
    }
    uint64_t units;
    const uint8_t *row = fx_row(&c, i, &units);
    CK(row && check_fx(i, &rc[i], &c));
    for (uint32_t j = 0; j < nm; j++) {
      uint32_t k = which[j], at_j = trjitt_gpu_quote_account_offset(g_q, tm, j);
      const uint8_t *e = row + row_at[k];
      CK(r64(e + 40) == a[k].len);
      Q(trjitt_gpu_quote_read_input(g_q, i - from, at_j - 48u, 48u, b)); /* owner, lamports, length */
      if (memcmp(b, e, 48)) DIE("%s: quote %u account %u: owner, balance or length differs", name, i, j);
      if (a[k].len) Q(trjitt_gpu_quote_read_input(g_q, i - from, at_j, a[k].len, b));
      if (a[k].len && memcmp(b, e + 48, a[k].len)) DIE("%s: quote %u account %u: data differs", name, i, j);
      bytes += 48u + a[k].len;
    }
  }
  if (stride > 1u) printf("        the %u quotes are every %u-th of one batch of %u\n", deep, stride, batch);
  printf("[BYTES] %-20s %u quotes: owner, balance, length and data of all %u accounts equal to the reference (%" PRIu64 " bytes)\n",
         name, deep, nm, bytes);
  for (uint32_t lv = 0; lv < 2; lv++) {
    trjitt_gpu_footprint_t fp;
    Q(trjitt_gpu_quote_footprint(g_q, lv, &fp));
    printf("[FOOT] %-20s level %u: stack mask %016" PRIx64 ", %u B non-zero, %u B in 256 B chunks, up to byte %u | heap mask %08x, %u B non-zero, %u B in 256 B chunks, bytes %u..%u\n",
           name, lv, fp.stack_mask, fp.stack_words * 4u, fp.stack_256, fp.stack_high, fp.heap_mask, fp.heap_words * 4u, fp.heap_256, fp.heap_low, fp.heap_high);
  }
  printf("[SPEEDUP] %s: interpreter %.3f ms -> compiled %.3f ms = %.2fx\n", name, t0, t1, t0 / t1);
  check_reset(name);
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

/* ------------------------------------------------------------------ i: transfers the CPI service does itself */

/* The router's two transfers (SPL Token, then Token-2022 with a fee) with one thing changed. Each case
   runs with the short cut and without it, several batches each since the first ones only learn; every
   receipt and every account byte has to be the same. */
enum { M_NONE, M_OWNER, M_SRC_MINT, M_DST_MINT, M_AUTHORITY, M_NO_SIGNER, M_DECIMALS, M_SRC_FROZEN, M_DST_FROZEN, M_DELEGATE,
       M_DST_EMPTY, M_NATIVE, M_READONLY, M_MULTISIG, M_ELF, M_ID, M_MINT_DELEGATE, M_DELEGATE_SIGNS, M_DELEGATE_WRONG, M_HOOK_IDLE, M_HOOK_SET, M_HOOK_RUNNING, M_UNPAUSED, M_PAUSED,
       M_IDLE_ALL, M_UNKNOWN_EXT, M_FEE_ZERO, M_DST_MEMO, M_NO_WITHHELD };
/* Append extension `type` with `len` value bytes from `v` (NULL: zeros) at the end of `data` */
static void add_ext(uint8_t *data, uint32_t *data_len, uint32_t type, uint32_t len, const uint8_t *v) {
  w16(data + *data_len, (uint16_t)type);
  w16(data + *data_len + 2, (uint16_t)len);
  if (v) memcpy(data + *data_len + 4, v, len);
  *data_len += 4u + len;
}
/* What a mainnet mint and its accounts carry (the one of the Whirlpool capture), and interest, group
   pointers and a close authority besides: nothing a transfer looks at, or switched off */
static void add_idle_exts(uint8_t *src, uint32_t *src_len, uint8_t *mint, uint32_t *mint_len, uint8_t *dst, uint32_t *dst_len) {
  static const uint8_t unpaused[33] = {9}, one[1] = {1};
  uint8_t some[64];
  memset(some, 0x46, sizeof(some));
  add_ext(mint, mint_len, 18, 64, some); add_ext(mint, mint_len, 12, 32, some);
  add_ext(mint, mint_len, 6, 1, one);    add_ext(mint, mint_len, 25, 56, some);
  add_ext(mint, mint_len, 26, 33, unpaused); add_ext(mint, mint_len, 4, 65, NULL);
  add_ext(mint, mint_len, 14, 64, NULL); add_ext(mint, mint_len, 10, 52, some);
  add_ext(mint, mint_len, 20, 64, some); add_ext(mint, mint_len, 22, 64, some);
  add_ext(mint, mint_len, 3, 32, some);
  add_ext(src, src_len, 27, 0, NULL); add_ext(src, src_len, 15, 1, NULL);
  add_ext(dst, dst_len, 27, 0, NULL); add_ext(dst, dst_len, 15, 1, NULL);
}
static uint32_t transfer_case(int m, int half, int off, trjitt_gpu_quote_req_t *rq, const uint64_t (*amt)[2], uint32_t n,
                              trjitt_gpu_receipt_t *rc, uint8_t *bytes, uint32_t *n_bytes) {
  trjitt_gpu_quote_options_t o = {.shader_dir = g_inc, .pipeline_cache = g_cache, .max_lanes = n, .call_levels = 2, .stack_bytes = 32768,
                                  .heap_bytes = 32768, .cow_lines = 1, .no_inline_transfers = (uint32_t)off};
  if (trjitt_gpu_quote_open(&o, &g_q)) DIE("open: %s", trjitt_gpu_quote_error(NULL));
  uint8_t id[3][32], d[6][1024] = {{0}}, ix[18] = {0};
  unb58(TOKEN, id[0]); unb58(T22, id[1]); memset(id[2], 0x52, 32);
  if (m == M_ID) id[half][31] ^= 1; /* the known build under another address */
  uint32_t p[3], at = half ? 3u : 0u;
  const char *so[2] = {"spl_token.so", "spl_token_2022.so"};
  for (int f = 0; f < 2; f++) {
    size_t en;
    uint8_t *elf = slurpf(&en, g_corpus, so[f]), *own = malloc(en + 1);
    CK(own);
    memcpy(own, elf, en);
    own[en] = 0;
    Q(trjitt_gpu_quote_add_program(g_q, own, en + (m == M_ELF && f == half), id[f], &p[f])); /* one byte more: the same code, not the same file */
    free(elf); free(own);
  }
  size_t en;
  uint8_t *elf = slurp(g_router, &en);
  Q(trjitt_gpu_quote_add_program(g_q, elf, en, id[2], &p[2])); free(elf);
  trjitt_gpu_account_t a[9];
  memset(a, 0, sizeof(a));
  for (int k = 0; k < 9; k++) { memset(a[k].key, 0x60 + k, 32); a[k].lamports = 3000000; }
  memcpy(a[7].key, id[0], 32); memcpy(a[8].key, id[1], 32);
  a[7].executable = a[8].executable = 1; a[6].is_signer = m != M_NO_SIGNER;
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
  uint8_t *src = d[at], *mint = d[at + 1], *dst = d[at + 2];
  static const uint8_t multisig[355] = {1, 1, 1}, unpaused[33] = {9}, paused[33] = {[32] = 1};
  static uint8_t other[32], two[64];
  memset(other, 0x45, sizeof(other)); memset(two, 0x46, sizeof(two));
  w64(ix, 1000); w64(ix + 8, 2500); ix[16] = ix[17] = 6;
  switch (m) {
    case M_OWNER:         memset(a[at].owner, 0x33, 32); break;
    case M_SRC_MINT:      src[3] ^= 1; break;
    case M_DST_MINT:      dst[31] ^= 0x80; break;
    case M_AUTHORITY:     src[63] ^= 1; break;
    case M_DECIMALS:      ix[16 + half] = 7; break;
    case M_SRC_FROZEN:    src[108] = 2; break;
    case M_DST_FROZEN:    dst[108] = 2; break;
    case M_DST_EMPTY:     dst[108] = 0; break;
    case M_DELEGATE:      src[72] = 1; memset(src + 76, 0x44, 32); w64(src + 121, 50); break;
    case M_NATIVE:        src[109] = dst[109] = 1; w64(src + 113, 890880); w64(dst + 113, 890880); break;
    case M_READONLY:      a[at + 2].is_writable = 0; break;
    case M_MULTISIG:      a[6].data = multisig; a[6].data_len = 355; memcpy(a[6].owner, id[half], 32); break;
    case M_MINT_DELEGATE: add_ext(mint, &a[at + 1].data_len, 12, 32, other); break;
    case M_DELEGATE_SIGNS: add_ext(mint, &a[at + 1].data_len, 12, 32, a[6].key); memcpy(src + 32, other, 32); break;
    case M_DELEGATE_WRONG: add_ext(mint, &a[at + 1].data_len, 12, 32, other); src[63] ^= 1; break;
    case M_HOOK_IDLE:     add_ext(mint, &a[at + 1].data_len, 14, 64, NULL); break;
    case M_HOOK_SET:      add_ext(mint, &a[at + 1].data_len, 14, 64, two); break;
    case M_HOOK_RUNNING:  add_ext(mint, &a[at + 1].data_len, 14, 64, NULL); add_ext(dst, &a[at + 2].data_len, 15, 1, other); break;
    case M_UNPAUSED:      add_ext(mint, &a[at + 1].data_len, 26, 33, unpaused); break;
    case M_PAUSED:        add_ext(mint, &a[at + 1].data_len, 26, 33, paused); break;
    case M_IDLE_ALL:
      add_idle_exts(src, &a[at].data_len, mint, &a[at + 1].data_len, dst, &a[at + 2].data_len);
      break;
    case M_UNKNOWN_EXT:   add_ext(mint, &a[at + 1].data_len, 9, 0, NULL); break; /* NonTransferable: its accounts carry the mark that counts */
    case M_FEE_ZERO:      w16(mint + 258, 0); w16(mint + 276, 0); break;
    case M_DST_MEMO:      w16(dst + 182, 8); w16(dst + 184, 1); dst[186] = 1; a[at + 2].data_len = 187; break;
    case M_NO_WITHHELD:   a[at + 2].data_len = 170; w16(dst + 170, 0); w16(dst + 172, 0); break;
    default: break;
  }
  trjitt_gpu_template_t t = {.program = p[2], .compute_units = 200000, .accounts = a, .n_accounts = 9, .data = ix, .data_len = 18};
  uint32_t tm;
  trjitt_gpu_stats_t st;
  Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm));
  for (uint32_t i = 0; i < n; i++) {
    rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm, .patch_len = 16, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm)};
    w64(rq[i].patch, amt[i][0]);
    w64(rq[i].patch + 8, amt[i][1]);
  }
  for (int r = 0; r < 4; r++) Q(trjitt_gpu_quote_submit(g_q, rq, n, rc + (size_t)r * n, &st));
  *n_bytes = 0;
  for (uint32_t i = 0; i < n; i++) {
    for (int k = 0; k < 9; k++) {
      uint32_t o_k = trjitt_gpu_quote_account_offset(g_q, tm, (uint32_t)k), len = 48u + a[k].data_len;
      Q(trjitt_gpu_quote_read_input(g_q, i, o_k - 48u, len, bytes + *n_bytes));
      *n_bytes += len;
    }
  }
  /* One group of plain amounts: the CPI service sees it once per short transfer, twice per callee */
  trjitt_gpu_receipt_t plain[32];
  Q(trjitt_gpu_quote_submit(g_q, rq, 32, plain, &st));
  CK(memcmp(plain, rc, sizeof(plain)) == 0);
  uint32_t cpi = (uint32_t)st.stage_groups[st.n_stages - 1];
  trjitt_gpu_quote_close(g_q);
  return cpi;
}

static void suite_transfers(int half) {
  static const struct { const char *name; int m, half, runs; } k[] = {
      /* runs: visits to the CPI service: 2 both transfers are short, 3 the changed one runs its callee; 0: the call fails */
      {"both as they should be", M_NONE, 0, 2},
      {"SPL: native accounts, lamports move too", M_NATIVE, 0, 2},
      {"SPL: source owned by another program", M_OWNER, 0, 0},
      {"SPL: source of another mint", M_SRC_MINT, 0, 0},
      {"SPL: destination of another mint", M_DST_MINT, 0, 0},
      {"SPL: authority does not own the source", M_AUTHORITY, 0, 0},
      {"SPL: authority did not sign", M_NO_SIGNER, 0, 0},
      {"SPL: wrong decimals", M_DECIMALS, 0, 0},
      {"SPL: source frozen", M_SRC_FROZEN, 0, 0},
      {"SPL: destination frozen", M_DST_FROZEN, 0, 0},
      {"SPL: destination not initialized", M_DST_EMPTY, 0, 0},
      {"SPL: source has a delegate", M_DELEGATE, 0, 3},
      {"SPL: destination read-only", M_READONLY, 0, 0},
      {"SPL: ELF with another SHA-256", M_ELF, 0, 3},
      {"SPL: known ELF under another address", M_ID, 0, 3},
      {"Token-2022: ELF with another SHA-256", M_ELF, 1, 3},
      {"Token-2022: source owned by another program", M_OWNER, 1, 0},
      {"Token-2022: source of another mint", M_SRC_MINT, 1, 0},
      {"Token-2022: destination of another mint", M_DST_MINT, 1, 0},
      {"Token-2022: authority does not own the source", M_AUTHORITY, 1, 0},
      {"Token-2022: wrong decimals", M_DECIMALS, 1, 0},
      {"Token-2022: source frozen", M_SRC_FROZEN, 1, 0},
      {"Token-2022: source has a delegate", M_DELEGATE, 1, 3},
      {"Token-2022: a permanent delegate that does not sign", M_MINT_DELEGATE, 1, 2},
      {"Token-2022: the permanent delegate signs", M_DELEGATE_SIGNS, 1, 2},
      {"Token-2022: neither owner nor permanent delegate", M_DELEGATE_WRONG, 1, 0},
      {"Token-2022: transfer hook without a program", M_HOOK_IDLE, 1, 2},
      {"Token-2022: transfer hook with a program", M_HOOK_SET, 1, 0},
      {"Token-2022: account marked as inside a hook", M_HOOK_RUNNING, 1, 3},
      {"Token-2022: pausable, not paused", M_UNPAUSED, 1, 2},
      {"Token-2022: paused", M_PAUSED, 1, 0},
      {"Token-2022: every extension without a say at once", M_IDLE_ALL, 1, 2},
      {"Token-2022: extension not on the list", M_UNKNOWN_EXT, 1, 3},
      {"Token-2022: fee of 0 basis points", M_FEE_ZERO, 1, 2},
      {"Token-2022: destination wants a memo", M_DST_MEMO, 1, 0},
      {"Token-2022: destination without a withheld fee", M_NO_WITHHELD, 1, 0},
      {"authority is a multisig account", M_MULTISIG, 0, 0},
  };
  /* Amounts at every edge of the transfer and of its fee (1 %, at most 5,000), each beside a plain one,
     and one lane group of plain ones, whose path decides `runs` */
  static const uint64_t edge[] = {0, 1, 2, 99, 100, 101, 9999, 499900, 499901, 499999, 500000, 500001, 1999999, 9999999, 10000000, 10000001,
                                  (1ull << 48) - 1, 1ull << 48, 1ull << 63, UINT64_MAX - 2000000, UINT64_MAX - 1999999, UINT64_MAX};
  enum { E = sizeof(edge) / sizeof(edge[0]), N = 96 };
  uint64_t amt[N][2];
  for (uint32_t i = 0; i < N; i++) {
    amt[i][0] = i >= 32 && i < 32 + E ? edge[i - 32] : 1000 + 977 * i;
    amt[i][1] = i >= 64 && i < 64 + E ? edge[i - 64] : 2500 + 1013 * i;
  }
  trjitt_gpu_quote_req_t *rq = calloc(N, sizeof(*rq));
  trjitt_gpu_receipt_t *rc[2] = {calloc(4 * N, sizeof(**rc)), calloc(4 * N, sizeof(**rc))};
  uint8_t *by[2] = {malloc(N * 8192u), malloc(N * 8192u)};
  CK(rq && rc[0] && rc[1] && by[0] && by[1]);
  for (size_t c = 0; c < sizeof(k) / sizeof(k[0]); c++) {
    if (c && k[c].half != half) continue;
    uint32_t nb[2], runs[2], ok = 0;
    for (int off = 0; off < 2; off++) runs[off] = transfer_case(k[c].m, k[c].half, off, rq, amt, N, rc[off], by[off], &nb[off]);
    for (uint32_t i = 0; i < 4 * N; i++) {
      const trjitt_gpu_receipt_t *x = &rc[0][i], *y = &rc[1][i % N];
      if (memcmp(x, y, sizeof(*x)) || memcmp(&rc[1][i], y, sizeof(*y))) {
        DIE("transfers, %s: quote %u (%" PRIu64 ", %" PRIu64 ") batch %u: status %u units %" PRId64 " with the short cut, %u and %" PRId64 " without",
            k[c].name, i % N, amt[i % N][0], amt[i % N][1], i / N, x->status, x->units_left, y->status, y->units_left);
      }
      ok += i < N && x->status == 0;
    }
    /* A failed call's accounts are nobody's, but both ways leave the same bytes on the successful ones */
    for (uint32_t i = 0; i < N; i++) {
      uint32_t w = nb[0] / N;
      if (rc[1][i].status == 0 && memcmp(by[0] + i * w, by[1] + i * w, w)) DIE("transfers, %s: quote %u: account bytes differ", k[c].name, i);
    }
    CK(nb[0] == nb[1]);
    printf("[INLINE] %-48s | %2u of %u succeed | CPI service visits %2u, without the short cut %2u\n", k[c].name, ok, (unsigned)N, runs[0], runs[1]);
    if (k[c].runs && (runs[0] != (uint32_t)k[c].runs || runs[1] != 4u)) DIE("transfers, %s: %u visits to the CPI service", k[c].name, runs[0]);
    if ((k[c].runs != 0) != (rc[1][0].status == 0)) DIE("transfers, %s: unexpected status %u", k[c].name, rc[1][0].status);
  }
  free(rq); for (int i = 0; i < 2; i++) { free(rc[i]); free(by[i]); }
}

/* ------------------------------------------------------------------ k: what a transfer's units depend on */

/* The CPI service charges a transfer it does itself what the program charged for others of its class
   (tokenTransfer in aco_cpi.glsl). Amounts of every magnitude it accepts, against several fees: within
   a class every one has to cost the same. */
static void suite_costs(void) {
  static const struct { uint32_t bps; uint64_t most; int idle; } k[] = { /* idle: with every extension that has no say */
      {0, 0, 0} /* SPL Token */, {1, UINT64_MAX, 0}, {25, 1000000, 0}, {100, 5000, 0}, {100, UINT64_MAX, 0}, {1000, 1000000000, 0},
      {9999, UINT64_MAX, 0}, {10000, UINT64_MAX, 0}, {0, 0, 1}, {100, 5000, 1}, {100, UINT64_MAX, 1}};
  enum { K = sizeof(k) / sizeof(k[0]), PER = 4096 };
  open_q(1, 65536, 32768, 1, K * PER);
  uint32_t prog[2], tm[K];
  uint8_t id[2][32];
  unb58(TOKEN, id[0]); unb58(T22, id[1]);
  for (int f = 0; f < 2; f++) {
    size_t en;
    uint8_t *elf = slurpf(&en, g_corpus, f ? "spl_token_2022.so" : "spl_token.so");
    Q(trjitt_gpu_quote_add_program(g_q, elf, en, id[f], &prog[f]));
    free(elf);
  }
  trjitt_gpu_quote_req_t *rq = calloc(K * PER, sizeof(*rq));
  trjitt_gpu_receipt_t *rc = calloc(K * PER, sizeof(*rc));
  uint64_t *amt = calloc(K * PER, 8), rnd = 88172645463325252ull;
  CK(rq && rc && amt);
  for (uint32_t c = 0; c < K; c++) {
    int f = c != 0;
    uint8_t d[3][1024] = {{0}}, ix[10] = {12};
    ix[9] = 6;
    trjitt_gpu_account_t a[4];
    memset(a, 0, sizeof(a));
    for (int i = 0; i < 4; i++) { memset(a[i].key, 0x60 + i, 32); a[i].lamports = 3000000; }
    fill_mint(d[1], f);
    if (f) { w64(d[1] + 250, k[c].most); w16(d[1] + 258, (uint16_t)k[c].bps); w64(d[1] + 268, k[c].most); w16(d[1] + 276, (uint16_t)k[c].bps); }
    fill_token(d[0], a[1].key, a[3].key, 1ull << 60, f);
    fill_token(d[2], a[1].key, a[3].key, 5, f);
    for (int i = 0; i < 3; i++) {
      memcpy(a[i].owner, id[f], 32);
      a[i].data = d[i];
      a[i].data_len = i == 1 ? (f ? 278 : 82) : (f ? 182 : 165);
      a[i].is_writable = i != 1;
    }
    if (k[c].idle) add_idle_exts(d[0], &a[0].data_len, d[1], &a[1].data_len, d[2], &a[2].data_len);
    a[3].is_signer = 1;
    trjitt_gpu_template_t t = {.program = prog[f], .compute_units = 200000, .accounts = a, .n_accounts = 4, .data = ix, .data_len = 10};
    Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm[c]));
    for (uint32_t i = 0; i < PER; i++) {
      rnd ^= rnd << 13; rnd ^= rnd >> 7; rnd ^= rnd << 17;
      /* Both ends of every power of two, then random ones of random length */
      uint64_t v = i < 96 ? (1ull << (i / 2)) - (i & 1u) : ((rnd >> 16) | (1ull << 47)) >> (rnd % 48u);
      v &= (1ull << 48) - 1u;
      amt[c * PER + i] = v ? v : 1u;
      rq[c * PER + i] = (trjitt_gpu_quote_req_t){.tmpl = tm[c], .patch_len = 8, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm[c]) + 1u};
      w64(rq[c * PER + i].patch, amt[c * PER + i]);
    }
  }
  Q(trjitt_gpu_quote_submit(g_q, rq, K * PER, rc, NULL));
  for (uint32_t c = 0; c < K; c++) {
    int64_t cost[4] = {0};
    uint32_t seen[4] = {0};
    for (uint32_t i = c * PER; i < (c + 1u) * PER; i++) {
      uint64_t top = amt[i] * k[c].bps + 9999u, raw = top / 10000u;
      int cls = !k[c].bps ? 0 : top < 16384u ? 3 : raw == k[c].most ? 2 : raw > k[c].most; /* 0, 1: accepted; 2, 3: always run the program */
      int64_t used = 200000 - rc[i].units_left;
      if (rc[i].status) DIE("costs: %" PRIu64 " at %u bps: status %u", amt[i], k[c].bps, rc[i].status);
      if (seen[cls]++ && cls < 2 && cost[cls] != used) DIE("costs: %" PRIu64 " at %u bps takes %" PRId64 " units, others of its class %" PRId64, amt[i], k[c].bps, used, cost[cls]);
      cost[cls] = used;
    }
    printf("[COSTS] %-10s %5u bps, at most %20" PRIu64 " | %4u amounts below the maximum: %" PRId64 " units | %4u above: %" PRId64 " | %u at it, %u tiny (left to the program)\n",
           k[c].idle ? "2022, idle" : c ? "Token-2022" : "SPL Token", k[c].bps, k[c].most, seen[0], cost[0], seen[1], cost[1], seen[2], seen[3]);
  }
  free(rq); free(rc); free(amt);
  trjitt_gpu_quote_close(g_q);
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

/* ------------------------------------------------------------------ m: the compiler's 128-bit multiplication */

/* Compiled stages compute it without running it. Two calls in a row, on operands made of the 16
   patched bytes; r0 folds in the product, r0..r9 after the call and what the callee left in its
   frame, so the interpreter's receipt has to be met to the bit, units included. */
static void suite_multiply(void) {
#define FOLD(r) {0x27, R(0, 0), 0, 0x01000193}, {0xaf, R(0, r), 0, 0}
#define FOLDM(off) {0xbf, R(9, 10), 0, 0}, {0x07, R(9, 0), 0, (off)}, {0x79, R(9, 9), 0, 0}, FOLD(9)
#define ROUND_TRIP(call) {0xbf, R(1, 10), 0, 0}, {0x07, R(1, 0), 0, -32}, {0x85, R(0, 1), 0, (call)}, \
    {0xaf, R(0, 6), 0, 0}, FOLD(1), FOLD(2), FOLD(3), FOLD(4), FOLD(5), FOLD(7), FOLD(8), FOLDM(-32), FOLDM(-24), FOLDM(4080), FOLDM(4088)
  enum { TRIP = 3 + 1 + 14 + 20, HEAD = 9, N = 4096 };
  static const ins_t code[] = {
      {0x79, R(6, 2), 8, 0}, {0x79, R(2, 2), 0, 0}, {0xbf, R(3, 6), 0, 0}, {0xbf, R(4, 3), 0, 0},
      {0xbf, R(5, 2), 0, 0}, {0xaf, R(5, 3), 0, 0}, {0xb7, R(7, 0), 0, 77}, {0xb7, R(8, 0), 0, 88}, {0xb7, R(0, 0), 0, 5},
      ROUND_TRIP(TRIP + TRIP - 3 + 2),
      {0xbf, R(6, 0), 0, 0},
      ROUND_TRIP(TRIP - 3 + 1),
      {0x95, 0, 0, 0},
      {0x7b,0x3a,-16,0}, {0x7b,0x1a,-8,0}, {0xbf,0x21,0,0}, {0x67,0x01,0,32}, {0x77,0x01,0,32}, {0xbf,0x47,0,0},
      {0x67,0x07,0,32}, {0x77,0x07,0,32}, {0xbf,0x26,0,0}, {0x77,0x06,0,32}, {0xbf,0x73,0,0}, {0x2f,0x13,0,0},
      {0x2f,0x67,0,0}, {0xbf,0x40,0,0}, {0x77,0x00,0,32}, {0xbf,0x09,0,0}, {0x2f,0x19,0,0}, {0xbf,0x91,0,0},
      {0x0f,0x71,0,0}, {0xb7,0x08,0,1}, {0xad,0x91,1,0}, {0xb7,0x08,0,0}, {0xbf,0x19,0,0}, {0x67,0x09,0,32},
      {0xbf,0x37,0,0}, {0x0f,0x97,0,0}, {0xb7,0x09,0,1}, {0xad,0x37,1,0}, {0xb7,0x09,0,0}, {0x79,0xa3,-8,0},
      {0x7b,0x73,0,0}, {0x77,0x01,0,32}, {0x67,0x08,0,32}, {0x4f,0x18,0,0}, {0x79,0xa1,-16,0}, {0x2f,0x14,0,0},
      {0x2f,0x25,0,0}, {0x2f,0x60,0,0}, {0x0f,0x80,0,0}, {0x0f,0x45,0,0}, {0x0f,0x90,0,0}, {0x0f,0x05,0,0},
      {0x7b,0x53,8,0}, {0x95,0x00,0,0}};
  open_q(1, 65536, 32768, 1, N);
  static uint8_t elf[8192];
  uint8_t id[32] = {9}, ix[16] = {0};
  uint32_t p, tm;
  Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, code, sizeof(code) / sizeof(code[0])), id, &p));
  trjitt_gpu_template_t t = {.program = p, .compute_units = 1000, .data = ix, .data_len = 16};
  Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm));
  static const uint64_t e[] = {0, 1, 2, 0xffffffffu, 0x100000000u, 0xffffffff00000000u, UINT64_MAX, UINT64_MAX - 1, 1ull << 63, 0x80000000u, 0x7fffffffffffffffu};
  enum { E = sizeof(e) / sizeof(e[0]) };
  trjitt_gpu_quote_req_t *rq = calloc(N, sizeof(*rq));
  trjitt_gpu_receipt_t *want = calloc(N, sizeof(*want)), *got = calloc(N, sizeof(*got));
  CK(rq && want && got);
  uint64_t rnd = 88172645463325252ull;
  for (uint32_t i = 0; i < N; i++) {
    uint64_t v[2];
    for (int k = 0; k < 2; k++) { rnd ^= rnd << 13; rnd ^= rnd >> 7; rnd ^= rnd << 17; v[k] = rnd; }
    if (i < E * E) { v[0] = e[i % E]; v[1] = e[i / E]; }
    rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm, .patch_len = 16, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm),
                                     .compute_units = i % 7u == 6u ? 40u + i % 200u : 0u}; /* some run out on the way */
    w64(rq[i].patch, v[0]); w64(rq[i].patch + 8, v[1]);
  }
  trjitt_gpu_stats_t st;
  Q(trjitt_gpu_quote_submit(g_q, rq, N, want, NULL));
  Q(trjitt_gpu_quote_compile(g_q, rq, 32, NULL));
  uint32_t by_units[4] = {0}, out_of = 0;
  for (int r = 0; r < 3; r++) {
    Q(trjitt_gpu_quote_submit(g_q, rq, N, got, &st));
    for (uint32_t i = 0; i < N; i++) {
      if (memcmp(&got[i], &want[i], sizeof(*got))) DIE("multiply: quote %u: r0 %" PRIx64 " units %" PRId64 ", interpreted %" PRIx64 " and %" PRId64, i, got[i].r0, got[i].units_left, want[i].r0, want[i].units_left);
    }
  }
  int64_t most = 0;
  for (uint32_t i = 0; i < N; i++) if (want[i].status != 1 && i % 7u != 6u && want[i].units_left > most) most = want[i].units_left;
  for (uint32_t i = 0; i < N; i++) {
    if (want[i].status == 1) out_of++;
    else if (i % 7u != 6u) { int64_t c = most - want[i].units_left; if (c < 4) by_units[c]++; }
  }
  printf("[MULTIPLY] %u pairs of operands: receipts equal to the interpreter's; units above the least 0: %u, 1: %u, 2: %u, 3: %u; %u ran out\n",
         (unsigned)N, by_units[0], by_units[1], by_units[2], by_units[3], out_of);
  free(rq); free(want); free(got);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ o: Rust's memory functions */

/* memcmp, memcpy and memset through the small functions Rust has for them, which compiled stages do
   without entering: lengths 0 to 80 and a few that fault, every alignment, operands that overlap each
   other or the word the compare function clears, budgets that run out on the way. */
static void suite_memory(void) {
#define FIELD(r, sh, mask) {0xbf, R(r, 7), 0, 0}, {0x77, R(r, 0), 0, (sh)}, {0x57, R(r, 0), 0, (mask)}
#define FOLDALL FOLD(1), FOLD(2), FOLD(3), FOLD(4), FOLD(5), FOLD(8)
#define FOLD8(off) FOLDM(off), FOLDM((off) + 8), FOLDM((off) + 16), FOLDM((off) + 24), FOLDM((off) + 32), FOLDM((off) + 40), FOLDM((off) + 48), FOLDM((off) + 56), FOLDM((off) + 64), FOLDM((off) + 72), FOLDM((off) + 80)
#define COPY8(k) {0x79, R(1, 6), 16 + 8 * (k), 0}, {0x7b, R(10, 1), -600 + 8 * (k), 0}
  static ins_t code[] = {
      {0xbf, R(6, 2), 0, 0}, {0x79, R(7, 6), 0, 0}, {0x79, R(8, 6), 8, 0}, {0xb7, R(0, 0), 0, 5}, {0xb7, R(4, 0), 0, 4}, {0xb7, R(5, 0), 0, 6},
      COPY8(0), COPY8(1), COPY8(2), COPY8(3), COPY8(4), COPY8(5), COPY8(6), COPY8(7),
      /* memcmp(r10 - 600 + a, r10 - 600 + b, n) */
      FIELD(1, 0, 63), {0x0f, R(1, 10), 0, 0}, {0x07, R(1, 0), 0, -600},
      FIELD(2, 8, 8191), {0x0f, R(2, 10), 0, 0}, {0x07, R(2, 0), 0, -600},
      FIELD(3, 24, 0xffffff), {0x85, R(0, 1), 0, 0}, {0xaf, R(0, 8), 0, 0}, FOLDALL, FOLDM(4088),
      {0x7b, R(10, 0), -8, 0},
      /* memcpy(r10 - 700 + c, r10 - 600 + a, n) */
      {0xbf, R(1, 8), 0, 0}, {0x57, R(1, 0), 0, 127}, {0x0f, R(1, 10), 0, 0}, {0x07, R(1, 0), 0, -700},
      FIELD(2, 0, 63), {0x0f, R(2, 10), 0, 0}, {0x07, R(2, 0), 0, -600},
      FIELD(3, 24, 0xffffff), {0x85, R(0, 1), 0, 1}, {0x1f, R(0, 10), 0, 0}, {0x79, R(9, 10), -8, 0}, FOLD(9), FOLDALL, FOLD8(-704),
      {0x7b, R(10, 0), -8, 0},
      /* memset(r10 - 700 + d, v, n) */
      {0xbf, R(1, 8), 0, 0}, {0x77, R(1, 0), 0, 8}, {0x57, R(1, 0), 0, 63}, {0x0f, R(1, 10), 0, 0}, {0x07, R(1, 0), 0, -700},
      {0xbf, R(2, 8), 0, 0}, {0x77, R(2, 0), 0, 16}, FIELD(3, 24, 0xffffff), {0x85, R(0, 1), 0, 2},
      {0x1f, R(0, 10), 0, 0}, {0x79, R(9, 10), -8, 0}, FOLD(9), FOLDALL, FOLD8(-704),
      {0x95, 0, 0, 0},
      {0x62, R(10, 0), -4, 0}, {0xbf, R(4, 10), 0, 0}, {0x07, R(4, 0), 0, -4}, {0x85, R(0, 15), 0, 0}, {0x61, R(0, 10), -4, 0}, {0x67, R(0, 0), 0, 32}, {0xc7, R(0, 0), 0, 32}, {0x95, 0, 0, 0},
      {0xbf, R(6, 1), 0, 0}, {0x85, R(0, 15), 0, 0}, {0xbf, R(0, 6), 0, 0}, {0x95, 0, 0, 0},
      {0xbf, R(6, 1), 0, 0}, {0x85, R(0, 15), 0, 0}, {0xbf, R(0, 6), 0, 0}, {0x95, 0, 0, 0}};
  enum { LEN = sizeof(code) / sizeof(code[0]), CMP = LEN - 16, CPY = LEN - 8, SET = LEN - 4, N = 8192 };
  for (int i = 0; i < CMP; i++) if (code[i].op == 0x85) code[i].imm = (code[i].imm == 0 ? CMP : code[i].imm == 1 ? CPY : SET) - i - 1;
  code[CMP + 3].imm = (int32_t)sys_hash("sol_memcmp_");
  code[CPY + 1].imm = (int32_t)sys_hash("sol_memcpy_");
  code[SET + 1].imm = (int32_t)sys_hash("sol_memset_");
  open_q(1, 65536, 32768, 1, N);
  static uint8_t elf[8192];
  uint8_t id[32] = {10}, ix[80] = {0};
  for (uint32_t i = 0; i < 64; i++) ix[16 + i] = (uint8_t)(i % 16u < 12u ? 7u : i); /* long equal stretches */
  uint32_t p, tm;
  Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, code, LEN), id, &p));
  trjitt_gpu_template_t t = {.program = p, .compute_units = 2000, .data = ix, .data_len = 80};
  Q(trjitt_gpu_quote_prepare_template(g_q, &t, &tm));
  trjitt_gpu_quote_req_t *rq = calloc(N, sizeof(*rq));
  trjitt_gpu_receipt_t *want = calloc(N, sizeof(*want)), *got = calloc(N, sizeof(*got));
  CK(rq && want && got);
  uint64_t rnd = 88172645463325252ull;
  for (uint32_t i = 0; i < N; i++) {
    rnd ^= rnd << 13; rnd ^= rnd >> 7; rnd ^= rnd << 17;
    uint64_t r = rnd;
    uint64_t a = r % 64u, b = (r >> 8) % 64u, n = (r >> 16) % 81u;
    if (i % 9u == 8u) b = 4680u + (r >> 8) % 24u;                       /* at the word memcmp clears: r10 + 4092 */
    if (i % 31u == 30u) n = (r >> 16) % 3u == 0u ? 0xffffffu : 4000u + (r >> 24) % 400u;
    rq[i] = (trjitt_gpu_quote_req_t){.tmpl = tm, .patch_len = 16, .patch_offset = trjitt_gpu_quote_data_offset(g_q, tm),
                                     .compute_units = i % 7u == 6u ? 40u + (r >> 40) % 260u : 0u};
    w64(rq[i].patch, a | b << 8 | n << 24);
    w64(rq[i].patch + 8, r >> 5);
  }
  Q(trjitt_gpu_quote_submit(g_q, rq, N, want, NULL));
  Q(trjitt_gpu_quote_compile(g_q, rq, 32, NULL));
  uint32_t by[12] = {0};
  for (int r = 0; r < 3; r++) {
    Q(trjitt_gpu_quote_submit(g_q, rq, N, got, NULL));
    for (uint32_t i = 0; i < N; i++) {
      if (memcmp(&got[i], &want[i], sizeof(*got))) DIE("memory: quote %u: status %u r0 %" PRIx64 " units %" PRId64 ", interpreted %u, %" PRIx64 " and %" PRId64, i, got[i].status, got[i].r0, got[i].units_left, want[i].status, want[i].r0, want[i].units_left);
    }
  }
  for (uint32_t i = 0; i < N; i++) by[want[i].status < 11 ? want[i].status : 11]++;
  printf("[MEMORY] %u calls: receipts equal to the interpreter's; %u ran through, %u out of units, %u faulted\n", (unsigned)N, by[0] + by[10], by[1], by[3]);
  free(rq); free(want); free(got);
  trjitt_gpu_quote_close(g_q);
}

/* ------------------------------------------------------------------ L: what an instruction costs

   Loops of one shape each, 2,000 iterations, compiled: device time per executed instruction at a lane
   count small enough that every group runs at once, so the figure is latency and not throughput. */
static void suite_latency(void) {
#define ST(off, s) {0x7b, R(10, s), (off), 0}
#define LD(d, off) {0x79, R(d, 10), (off), 0}
#define ADD(d, s)  {0x0f, R(d, s), 0, 0}
#define XOR(d, s)  {0xaf, R(d, s), 0, 0}
#define ADDI(d, k) {0x07, R(d, 0), 0, (k)}
#define MOV(d, s)  {0xbf, R(d, s), 0, 0}
#define MOVI(d, k) {0xb7, R(d, 0), 0, (k)}
#define JA0        {0x05, 0, 0, 0}
#define SYS(name)  {0x85, R(0, 15), 0, (int32_t)sys_hash(name)}
  /* r6 counts iterations, r7 points at the instruction data, r8 at a stack buffer 512 bytes down, and
     [r10 - 8] holds r8. `tail` follows the loop's exit: functions the body calls. */
  const struct { const char *name; uint32_t n, nt; ins_t body[40], tail[4]; } k[] = {
      {"8 ALU", 8, 0, {ADD(2, 3), XOR(3, 2), ADDI(4, 3), ADD(4, 2), XOR(2, 4), ADDI(3, 7), ADD(5, 3), XOR(4, 5)}, {{0}}},
      {"4 loads, 4 ALU", 8, 0, {LD(2, -16), LD(3, -24), LD(4, -32), LD(5, -40), ADD(2, 3), XOR(4, 5), ADD(2, 4), ADDI(2, 1)}, {{0}}},
      {"4 stores, 4 ALU", 8, 0, {ST(-16, 2), ST(-24, 3), ST(-32, 4), ST(-40, 5), ADD(2, 3), XOR(4, 5), ADD(2, 4), ADDI(2, 1)}, {{0}}},
      {"4 loads then 4 stores", 8, 0, {LD(2, -16), LD(3, -24), LD(4, -32), LD(5, -40), ST(-48, 2), ST(-56, 3), ST(-64, 4), ST(-72, 5)}, {{0}}},
      {"load, store alternating, other slots", 8, 0, {LD(2, -16), ST(-48, 2), LD(3, -24), ST(-56, 3), LD(4, -32), ST(-64, 4), LD(5, -40), ST(-72, 5)}, {{0}}},
      {"store, load of the same slot, chained", 8, 0, {ST(-16, 2), LD(3, -16), ADDI(3, 1), ST(-24, 3), LD(2, -24), ADDI(2, 1), ADD(4, 2), XOR(5, 4)}, {{0}}},
      {"2 loads through a pointer into the input", 8, 0, {{0x79, R(2, 7), 0, 0}, ADD(3, 2), {0x79, R(4, 7), 0, 0}, XOR(3, 4), ADDI(3, 1), ADD(5, 3), XOR(4, 5), ADDI(5, 1)}, {{0}}},
      {"2 loads through a pointer into the stack", 8, 0, {{0x79, R(2, 8), 0, 0}, ADD(3, 2), {0x79, R(4, 8), 64, 0}, XOR(3, 4), ADDI(3, 1), ADD(5, 3), XOR(4, 5), ADDI(5, 1)}, {{0}}},
      {"store, then load, through a stack pointer", 8, 0, {{0x7b, R(8, 2), 0, 0}, {0x79, R(3, 8), 8, 0}, ADD(3, 2), {0x7b, R(8, 3), 16, 0}, {0x79, R(2, 8), 24, 0}, ADDI(2, 1), ADD(4, 2), XOR(5, 4)}, {{0}}},
      {"pointer loaded from the stack, then followed", 8, 0, {LD(3, -8), {0x79, R(2, 3), 0, 0}, ADD(4, 2), LD(5, -8), {0x79, R(2, 5), 8, 0}, XOR(4, 2), ADDI(4, 1), ADD(2, 4)}, {{0}}},
      {"8 ALU in 4 blocks", 12, 0, {ADD(2, 3), XOR(3, 2), JA0, ADDI(4, 3), ADD(4, 2), JA0, XOR(2, 4), ADDI(3, 7), JA0, ADD(5, 3), XOR(4, 5), JA0}, {{0}}},
      {"call and return around 2 ALU", 4, 3, {{0x85, R(0, 1), 0, 6}, ADD(2, 0), XOR(3, 2), ADDI(4, 1)}, {ADD(0, 2), XOR(0, 3), {0x95, 0, 0, 0}}},
      {"8 ALU, unrolled to 1,920", 8, 0, {ADD(2, 3), XOR(3, 2), ADDI(4, 3), ADD(4, 2), XOR(2, 4), ADDI(3, 7), ADD(5, 3), XOR(4, 5)}, {{0}}},
      {"2 loads through a pointer, unrolled to 1,920", 8, 0, {{0x79, R(2, 7), 0, 0}, ADD(3, 2), {0x79, R(4, 7), 0, 0}, XOR(3, 4), ADDI(3, 1), ADD(5, 3), XOR(4, 5), ADDI(5, 1)}, {{0}}},
      {"sol_memcmp_ of 32 equal bytes", 8, 0, {MOV(1, 8), MOV(2, 8), ADDI(2, 64), MOVI(3, 32), MOV(4, 10), ADDI(4, -24), SYS("sol_memcmp_"), ADD(5, 0)}, {{0}}},
      {"sol_memcmp_ of 32 bytes, one side off a word", 9, 0, {MOV(1, 8), ADDI(1, 1), MOV(2, 8), ADDI(2, 64), MOVI(3, 32), MOV(4, 10), ADDI(4, -24), SYS("sol_memcmp_"), ADD(5, 0)}, {{0}}},
      {"sol_memcpy_ of 32 bytes to an odd address", 7, 0, {MOV(1, 8), ADDI(1, 3), MOV(2, 8), ADDI(2, 65), MOVI(3, 32), SYS("sol_memcpy_"), ADD(5, 0)}, {{0}}},
      {"sol_memcpy_ of 32 bytes", 6, 0, {MOV(1, 8), MOV(2, 8), ADDI(2, 64), MOVI(3, 32), SYS("sol_memcpy_"), ADD(5, 0)}, {{0}}},
      {"sol_memcpy_ of 256 bytes", 6, 0, {MOV(1, 8), MOV(2, 8), ADDI(2, 256), MOVI(3, 256), SYS("sol_memcpy_"), ADD(5, 0)}, {{0}}},
      {"sol_memcpy_ of 32 bytes from the input", 6, 0, {MOV(1, 8), MOV(2, 7), ADDI(2, 8), MOVI(3, 32), SYS("sol_memcpy_"), ADD(5, 0)}, {{0}}},
  };
  const uint32_t lanes = g_max < 2048 ? g_max : 2048;
  double base = 0;
  for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
    open_q(1, 65536, 32768, 1, lanes);
    static ins_t code[2048];
    const uint32_t unroll = strstr(k[i].name, "unrolled") ? 240u : 1u, iters = unroll > 1u ? 25u : 1000u;
    uint32_t n = 0;
    code[n++] = (ins_t)MOV(7, 2);
    code[n++] = (ins_t)MOV(8, 10);
    code[n++] = (ins_t)ADDI(8, -1024);
    code[n++] = (ins_t)ST(-8, 8);
    code[n++] = (ins_t)MOVI(6, (int32_t)iters);
    code[n++] = (ins_t)JA0; /* the loop is a block of its own */
    for (uint32_t u = 0; u < unroll; u++, n += k[i].n) memcpy(code + n, k[i].body, k[i].n * sizeof(ins_t));
    code[n++] = (ins_t){0x17, R(6, 0), 0, 1};
    code[n] = (ins_t){0x55, R(6, 0), (int16_t)-(int)(k[i].n * unroll + 2), 0};
    n++;
    code[n++] = (ins_t)MOVI(0, 0);
    code[n++] = (ins_t){0x95, 0, 0, 0};
    memcpy(code + n, k[i].tail, k[i].nt * sizeof(ins_t));
    n += k[i].nt;
    static uint8_t elf[32768];
    uint8_t id[32] = {5, (uint8_t)i}, ix[64] = {1, 2, 3};
    uint32_t p, tm;
    Q(trjitt_gpu_quote_add_program(g_q, elf, tiny_elf(elf, code, n), id, &p));
    trjitt_gpu_template_t tt = {.program = p, .compute_units = 1000000, .data = ix, .data_len = 64};
    Q(trjitt_gpu_quote_prepare_template(g_q, &tt, &tm));
    trjitt_gpu_quote_req_t *rq = calloc(lanes, sizeof(*rq));
    trjitt_gpu_receipt_t rc, *all = calloc(lanes, sizeof(*all));
    CK(rq && all);
    for (uint32_t j = 0; j < lanes; j++) rq[j].tmpl = tm;
    Q(trjitt_gpu_quote_submit(g_q, rq, 1, &rc, NULL)); /* interpreted: the reference */
    if (rc.status) DIE("latency case %s: status %u", k[i].name, rc.status);
    Q(trjitt_gpu_quote_compile(g_q, rq, 1, NULL));
    trjitt_gpu_stats_t st;
    double best = 1e9, reset = 0;
    for (uint32_t r = 0; r < g_reps + 1; r++) {
      Q(trjitt_gpu_quote_submit(g_q, rq, lanes, all, &st));
      for (uint32_t j = 0; j < lanes; j++) CK(all[j].status == 0 && all[j].units_left == rc.units_left && all[j].r0 == rc.r0);
      if (r && st.device_ms < best) { best = st.device_ms; reset = st.reset_ms; }
    }
    double per = (best - reset) * 1e6 / (iters * unroll);
    if (i == 0) base = per;
    printf("[LATENCY] %-44s | %u lanes, %u rounds, interp groups %" PRIu64 " | device %7.3f ms (reset %5.3f) | %7.1f ns per iteration, %+8.1f over 8 ALU\n",
           k[i].name, lanes, st.rounds, st.stage_groups[0], best, reset, per, per - base);
    free(rq); free(all);
    trjitt_gpu_quote_close(g_q);
  }
}

int main(int argc, char **argv) {
  setbuf(stdout, NULL);
  const char *suites = "htfdDpPmokijcwxab";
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
    else if (!strcmp(k, "--rounds")) g_rounds = (uint32_t)atoi(v);
    else if (!strcmp(k, "--trace")) g_trace = v;
    else if (!strcmp(k, "--stack")) g_stack = (uint32_t)atoi(v);
    else if (!strcmp(k, "--stream")) g_stream = (uint32_t)atoi(v);
    else if (!strcmp(k, "--cu-sweep")) g_cu_sweep = (uint32_t)atoi(v);
    else if (!strcmp(k, "--stack-bytes")) g_stack = (uint32_t)atoi(v);     /* fixture suites: lane stack per call level */
    else if (!strcmp(k, "--heap-bytes")) g_heap = (uint32_t)atoi(v);       /* fixture suites: lane heap per call level */
    else if (!strcmp(k, "--lane-gib")) g_lane_gib = (uint32_t)atoi(v);     /* fixture suites: cap on lane state */
    else DIE("unknown option %s", k);
  }
  if (strchr(suites, 'L')) suite_latency();
  if (strchr(suites, 'h')) suite_limits();
  if (strchr(suites, 't')) suite_token(0);
  if (strchr(suites, 'f')) suite_token(1);
  if (g_records && strchr(suites, 'd')) suite_capture("dammHkt7jm", "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN", 1526, 32, 65536, 0);
  if (g_records && strchr(suites, 'D')) suite_capture("dammHkt7jm", "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN", 1526, 32, 65536, 1);
  if (g_records && strchr(suites, 'p')) suite_capture("raydium_cpmm", "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C", 16, 1, 98304, 0);
  if (g_records && strchr(suites, 'P')) suite_capture("raydium_cpmm", "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C", 16, 1, 98304, 1);
  if (strchr(suites, 'm')) suite_multiply();
  if (strchr(suites, 'o')) suite_memory();
  if (strchr(suites, 'k')) suite_costs();
  if (g_router && strchr(suites, 'i')) suite_transfers(0);
  if (g_router && strchr(suites, 'j')) suite_transfers(1);
  if (g_router && strchr(suites, 'c')) suite_router();
  if (g_records && g_fixtures && strchr(suites, 'w')) suite_fixture("whirlpool", "285.bin", "285", 8, 1);
  if (g_records && g_fixtures && strchr(suites, 'x')) suite_fixture("whirlpool+fee", "fee.bin", "fee", 8, 1);
  if (g_records && g_fixtures && strchr(suites, 'a')) suite_fixture("pumpswap", "pumpswap.bin", "pumpswap", 8, -1); /* a buy: smaller amounts stay inside its slippage bound */
  if (g_records && g_fixtures && strchr(suites, 'b')) suite_fixture("pumpfun", "pumpfun.bin", "pumpfun", 8, -1);    /* a buy of whatever the lamports pay for */
  printf("ALL SELECTED SUITES PASSED\n");
  return 0;
}
