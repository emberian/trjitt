/* A stand-in for libtrjitt_gpu_quote that passes every call to the real one and writes the calls,
   with their receipts, to a file. quote_replay repeats the file on another device or driver.

     QUOTE_RECORD_LIB   the real library      QUOTE_RECORD_FILE   the recording

   Only the calls Gear 3 of the simulation engine makes are here. Layout: records of a u32 kind and
   the arguments, little-endian; accounts and calls as written below. One context at a time. */
#define TRJITT_GPU_QUOTE_BUILD 1
#include "trjitt_gpu_quote.h"

#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REAL(f) ((__typeof__(&trjitt_gpu_quote_##f))real("trjitt_gpu_quote_" #f))

static FILE *g_f;

static void *real(const char *name) {
  static void *lib;
  if (!lib) {
    const char *p = getenv("QUOTE_RECORD_LIB"), *f = getenv("QUOTE_RECORD_FILE");
    lib = p ? dlopen(p, RTLD_NOW | RTLD_LOCAL) : NULL;
    g_f = f ? fopen(f, "wb") : NULL;
    if (!lib || !g_f) { fprintf(stderr, "quote_record: set QUOTE_RECORD_LIB and QUOTE_RECORD_FILE\n"); abort(); }
    fwrite("TGQREC01", 1, 8, g_f);
  }
  return dlsym(lib, name);
}
static void u32(uint32_t v) { fwrite(&v, 4, 1, g_f); }
static void u64(uint64_t v) { fwrite(&v, 8, 1, g_f); }
static void blob(const void *p, size_t n) { u32((uint32_t)n); if (n) fwrite(p, 1, n, g_f); }
static void accounts(const trjitt_gpu_account_t *a, uint32_t n) {
  u32(n);
  for (uint32_t i = 0; i < n; i++) {
    fwrite(a[i].key, 1, 32, g_f); fwrite(a[i].owner, 1, 32, g_f); u64(a[i].lamports);
    u32((uint32_t)a[i].is_signer | (uint32_t)a[i].is_writable << 1 | (uint32_t)a[i].executable << 2);
    blob(a[i].data, a[i].data_len);
  }
}
static void requests(const trjitt_gpu_quote_req_t *r, uint32_t n) { u32(n); fwrite(r, sizeof(*r), n, g_f); }

int trjitt_gpu_quote_open(const trjitt_gpu_quote_options_t *o, trjitt_gpu_quote_t **out) {
  int rc = REAL(open)(o, out);
  if (rc) return rc;
  u32(1); u32(o->max_lanes); u32(o->call_levels); u32(o->stack_bytes); u32(o->heap_bytes); u32(o->cow_lines); u64(o->lane_bytes);
  return rc;
}
void trjitt_gpu_quote_close(trjitt_gpu_quote_t *q) { REAL(close)(q); u32(2); fflush(g_f); }
const char *trjitt_gpu_quote_error(const trjitt_gpu_quote_t *q) { return REAL(error)(q); }
const char *trjitt_gpu_quote_device(const trjitt_gpu_quote_t *q) { return REAL(device)(q); }
int trjitt_gpu_quote_add_program(trjitt_gpu_quote_t *q, const uint8_t *elf, size_t n, const uint8_t id[32], uint32_t *out) {
  int rc = REAL(add_program)(q, elf, n, id, out);
  if (!rc) { u32(3); fwrite(id, 1, 32, g_f); blob(elf, n); }
  return rc;
}
int trjitt_gpu_quote_new_slot(trjitt_gpu_quote_t *q, const uint8_t clock[40], const uint8_t rent[24]) {
  int rc = REAL(new_slot)(q, clock, rent);
  if (!rc) { u32(4); fwrite(clock, 1, 40, g_f); fwrite(rent, 1, 24, g_f); }
  return rc;
}
int trjitt_gpu_quote_prepare_template(trjitt_gpu_quote_t *q, const trjitt_gpu_template_t *t, uint32_t *out) {
  int rc = REAL(prepare_template)(q, t, out);
  if (rc) return rc;
  if (t->regions) abort(); /* not recorded */
  u32(5); u32(t->program); u64(t->compute_units); u32(t->heap_bytes); accounts(t->accounts, t->n_accounts); blob(t->data, t->data_len);
  u32(t->n_then);
  for (uint32_t c = 0; c < t->n_then; c++) {
    u32(t->then[c].program); accounts(t->then[c].accounts, t->then[c].n_accounts); blob(t->then[c].data, t->then[c].data_len);
  }
  return rc;
}
uint32_t trjitt_gpu_quote_data_offset(const trjitt_gpu_quote_t *q, uint32_t t) { return REAL(data_offset)(q, t); }
uint32_t trjitt_gpu_quote_account_offset(const trjitt_gpu_quote_t *q, uint32_t t, uint32_t a) { return REAL(account_offset)(q, t, a); }
int trjitt_gpu_quote_set_probes(trjitt_gpu_quote_t *q, uint32_t t, const uint32_t offsets[4]) {
  int rc = REAL(set_probes)(q, t, offsets);
  if (!rc) { u32(6); u32(t); fwrite(offsets, 4, 4, g_f); }
  return rc;
}
int trjitt_gpu_quote_compile(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *r, uint32_t n, trjitt_gpu_compile_info_t *info) {
  int rc = REAL(compile)(q, r, n, info);
  if (!rc) { u32(7); requests(r, n); }
  return rc;
}
int trjitt_gpu_quote_submit(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *r, uint32_t n, trjitt_gpu_receipt_t *out, trjitt_gpu_stats_t *st) {
  int rc = REAL(submit)(q, r, n, out, st);
  if (!rc) { u32(8); requests(r, n); fwrite(out, sizeof(*out), n, g_f); }
  return rc;
}
