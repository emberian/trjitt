/* Repeat recordings of quote_record.c on this device and compare every receipt, all 64 bytes, with
   the recorded one.

     quote_replay SHADER_DIR CACHE_DIR REPS COMPILE RECORDING...

   With COMPILE = 0 recorded compiles are skipped and everything is interpreted. With 2 each context
   compiles before its first submission of 256 quotes or more, from 32 spread over it. Each submission is
   timed REPS times after a first one. One line per submission:

     replay,<recording>,<submission>,<interp|compiled>,<quotes>,<needs a CPU>,<mismatches>,<host ms>,<device ms>,<k/s host to host> */
#define _GNU_SOURCE
#include "trjitt_gpu_quote.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "platform.h"

#define DIE(...) do { fprintf(stderr, __VA_ARGS__); fprintf(stderr, "\n"); exit(2); } while (0)

typedef struct { const uint8_t *p, *end; } rd_t;
static const uint8_t *take(rd_t *r, size_t n) {
  if ((size_t)(r->end - r->p) < n) DIE("truncated recording");
  const uint8_t *p = r->p;
  r->p += n;
  return p;
}
static uint32_t u32(rd_t *r) { uint32_t v; memcpy(&v, take(r, 4), 4); return v; }
static uint64_t u64(rd_t *r) { uint64_t v; memcpy(&v, take(r, 8), 8); return v; }
static trjitt_gpu_account_t *accounts(rd_t *r, uint32_t *n) {
  *n = u32(r);
  trjitt_gpu_account_t *a = calloc(*n + 1u, sizeof(*a));
  if (!a) DIE("out of memory");
  for (uint32_t i = 0; i < *n; i++) {
    memcpy(a[i].key, take(r, 32), 32);
    memcpy(a[i].owner, take(r, 32), 32);
    a[i].lamports = u64(r);
    uint32_t f = u32(r);
    a[i].is_signer = f & 1u; a[i].is_writable = (f >> 1) & 1u; a[i].executable = (f >> 2) & 1u;
    a[i].data_len = u32(r);
    a[i].data = take(r, a[i].data_len);
  }
  return a;
}
/* Requests and receipts are not aligned in the file */
static void *rows(rd_t *r, uint32_t n, size_t size) {
  void *v = malloc(n * size + 1u);
  if (!v) DIE("out of memory");
  memcpy(v, take(r, n * size), n * size);
  return v;
}
static int by_value(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
  if (argc < 6) DIE("usage: quote_replay SHADER_DIR CACHE_DIR REPS COMPILE RECORDING...");
  int reps = atoi(argv[3]), compile = atoi(argv[4]);
  if (reps < 1) reps = 1;
  if (reps > 32) reps = 32;
  setbuf(stdout, NULL);
  uint64_t wrong = 0;
  for (int f = 5; f < argc; f++) {
    size_t len = 0;
    const uint8_t *map = plat_map_file(argv[f], &len);
    if (!map || len < 8 || memcmp(map, "TGQREC01", 8)) DIE("%s is not a recording", argv[f]);
    const char *name = argv[f];
    for (const char *c = argv[f]; *c; c++) if (*c == '/' || *c == '\\') name = c + 1;
    char cache[1200];
    snprintf(cache, sizeof(cache), "%s/%s.cache", argv[2], name);
    rd_t r = {map + 8, map + len};
    trjitt_gpu_quote_t *q = NULL;
    int compiled = 0, subs = 0;
#define Q(call) do { int _rc = (call); if (_rc) DIE("%s: %s = %d: %s", name, #call, _rc, trjitt_gpu_quote_error(q)); } while (0)
    while (r.p < r.end) {
      uint32_t kind = u32(&r), n, id;
      if (kind == 1) {
        trjitt_gpu_quote_options_t o = {.shader_dir = argv[1], .pipeline_cache = cache};
        o.max_lanes = u32(&r); o.call_levels = u32(&r); o.stack_bytes = u32(&r); o.heap_bytes = u32(&r); o.cow_lines = u32(&r); o.lane_bytes = u64(&r);
        if (q) trjitt_gpu_quote_close(q);
        q = NULL;
        compiled = 0;
        Q(trjitt_gpu_quote_open(&o, &q));
        if (f == 5) fprintf(stderr, "%s\n", trjitt_gpu_quote_device(q));
      } else if (kind == 2) {
        trjitt_gpu_quote_close(q);
        q = NULL;
      } else if (kind == 3) {
        const uint8_t *key = take(&r, 32);
        n = u32(&r);
        Q(trjitt_gpu_quote_add_program(q, take(&r, n), n, key, &id));
      } else if (kind == 4) {
        const uint8_t *c = take(&r, 64);
        Q(trjitt_gpu_quote_new_slot(q, c, c + 40));
      } else if (kind == 5) {
        trjitt_gpu_template_t t = {.program = u32(&r)};
        t.compute_units = u64(&r); t.heap_bytes = u32(&r);
        trjitt_gpu_account_t *own[33] = {accounts(&r, &t.n_accounts)};
        t.accounts = own[0]; t.data_len = u32(&r); t.data = take(&r, t.data_len);
        trjitt_gpu_call_t then[32];
        t.n_then = u32(&r); t.then = then;
        if (t.n_then > 32) DIE("%s: too many later calls", name);
        for (uint32_t c = 0; c < t.n_then; c++) {
          then[c].program = u32(&r); then[c].accounts = own[1 + c] = accounts(&r, &then[c].n_accounts);
          then[c].data_len = u32(&r); then[c].data = take(&r, then[c].data_len);
        }
        Q(trjitt_gpu_quote_prepare_template(q, &t, &id));
        for (int i = 0; i < 33; i++) if (i <= (int)t.n_then) free(own[i]);
      } else if (kind == 6) {
        uint32_t off[4];
        id = u32(&r);
        memcpy(off, take(&r, 16), 16);
        Q(trjitt_gpu_quote_set_probes(q, id, off));
      } else if (kind == 7 || kind == 8) {
        n = u32(&r);
        trjitt_gpu_quote_req_t *rq = rows(&r, n, sizeof(*rq));
        if (kind == 7) {
          if (compile) { Q(trjitt_gpu_quote_compile(q, rq, n, NULL)); compiled = 1; }
          free(rq);
          continue;
        }
        trjitt_gpu_receipt_t *want = rows(&r, n, sizeof(*want)), *got = malloc(n * sizeof(*got) + 1u);
        if (!got) DIE("out of memory");
        if (compile == 2 && !compiled && n >= 256) {
          trjitt_gpu_quote_req_t some[32];
          for (uint32_t i = 0; i < 32; i++) some[i] = rq[(uint64_t)i * (n - 1u) / 31u];
          Q(trjitt_gpu_quote_compile(q, some, 32, NULL));
          compiled = 1;
        }
        double host[32], dev[32];
        uint32_t bad = 0, cpu = 0;
        for (int k = 0; k <= reps; k++) {
          trjitt_gpu_stats_t st;
          memset(got, 0xee, n * sizeof(*got));
          Q(trjitt_gpu_quote_submit(q, rq, n, got, &st));
          if (k) { host[k - 1] = st.host_ms; dev[k - 1] = st.device_ms; }
          for (uint32_t i = 0; i < n; i++) {
            /* For a call the device declines, the status is the whole statement. */
            int same = want[i].status == TRJITT_GPU_NEEDS_CPU ? got[i].status == want[i].status : !memcmp(&got[i], &want[i], sizeof(*got));
            if (!same && bad++ < 3) fprintf(stderr, "%s submission %d quote %u: status %u/%u units %" PRId64 "/%" PRId64 " r0 %" PRIx64 "/%" PRIx64 "\n",
                                            name, subs, i, got[i].status, want[i].status, got[i].units_left, want[i].units_left, got[i].r0, want[i].r0);
          }
        }
        for (uint32_t i = 0; i < n; i++) cpu += want[i].status == TRJITT_GPU_NEEDS_CPU;
        qsort(host, (size_t)reps, sizeof(double), by_value);
        qsort(dev, (size_t)reps, sizeof(double), by_value);
        printf("replay,%s,%d,%s,%u,%u,%u,%.3f,%.3f,%.1f\n", name, subs++, compiled ? "compiled" : "interp", n, cpu, bad, host[reps / 2], dev[reps / 2], n / host[reps / 2]);
        wrong += bad;
        free(rq); free(want); free(got);
      } else {
        DIE("%s: unknown record %u", name, kind);
      }
    }
    if (q) trjitt_gpu_quote_close(q);
    plat_unmap(map, len);
  }
  return wrong != 0;
}
