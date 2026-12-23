// SPDX-License-Identifier: AGPL-3.0-or-later
/* keep_run_replay: paths of real program runs, kept by trjitt_keep_run, against what the programs did.
 *   keep_run_replay ELF_DIR RUN_FILE...
 * A run file: the program's address (32 bytes), the job for trjitt_keep_run, then what came of it: error, result, units used,
 * and every account's lamports and data. Each run is recorded, compiled and run natively, and each path is then tried on the
 * runs of the files after it that have the same program and shape. */
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { uint64_t *w, n; uint64_t shape_end, pieces, after; const uint8_t *slot[256]; uint64_t len[256]; uint64_t n_acct; char pid[65]; } Run;
typedef struct { Run *r; uint64_t *k; trjitt_fn_t fn; uint64_t *in, *put; uint64_t n_in, n_put; } Path;

static uint64_t *slurp(const char *p, uint64_t *n) {
    FILE *f = fopen(p, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); const long z = ftell(f); rewind(f);
    uint64_t *b = calloc((size_t)z / 8U + 2U, 8U);
    if (!b || fread(b, 1, (size_t)z, f) != (size_t)z) { fclose(f); return NULL; }
    fclose(f); *n = (uint64_t)z; return b;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }

static int load(Run *r, const char *path) {
    uint64_t z; uint64_t *b = slurp(path, &z); if (!b) return -1;
    memset(r, 0, sizeof(*r));
    for (int i = 0; i < 32; i++) sprintf(r->pid + 2 * i, "%02x", ((uint8_t *)b)[i]);
    r->w = b + 4; r->n = z / 8U - 4U;
    const uint64_t *w = r->w; uint64_t i = 3U + 3U, na = w[i], ni = w[i + 1U]; i += 2U + 12U * na; r->n_acct = na;
    for (uint64_t k = 0; k < ni; k++) i += 4U + (w[i + 1U] + 7U) / 8U + (w[i + 2U] + 7U) / 8U + 2U * w[i + 3U];
    r->shape_end = i; const uint64_t np = w[i++];
    for (uint64_t k = 0; k < np; k++) { const uint64_t s = w[i], n = w[i + 1U]; i += 2U; if (s < 256U) { r->slot[s] = (const uint8_t *)(w + i); r->len[s] = n; } i += (n + 7U) / 8U; }
    r->after = i; return 0;
}
/* Shapes are equal when the accounts' parts are, and the instruction's but for its bytes. */
static int same_shape(const Run *a, const Run *b) {
    if (strcmp(a->pid, b->pid) || a->n_acct != b->n_acct || a->w[2] != b->w[2] || a->shape_end != b->shape_end) return 0;
    const uint64_t s = 6U + 2U, e = s + 12U * a->n_acct;
    return !memcmp(a->w + s, b->w + s, (e - s) * 8U) && !memcmp(a->w + e, b->w + e, (4U + (a->w[e + 1U] + 7U) / 8U) * 8U);
}
static inline uint64_t get8(const uint8_t *const *slot, const uint64_t *len, uint64_t a) {
    const uint64_t s = a >> 24, o = a & 0xFFFFFFU; uint64_t v = 0;
    if (o + 8U <= len[s]) memcpy(&v, slot[s] + o, 8U); else if (o < len[s]) memcpy(&v, slot[s] + o, len[s] - o);
    return v;
}
static const char *run(const Path *p, const Run *r, uint8_t *const *out, uint64_t *units) {
    static uint64_t stack[512] __attribute__((aligned(64)));
    static TrjittNativeCtx c;
    if (r->w[1] < p->k[1]) return "budget";
    for (uint64_t i = 0; i < p->n_in; i++) stack[p->in[2U * i]] = get8(r->slot, r->len, p->in[2U * i + 1U]);
    c.regs[10] = 0x200001000ULL; c.cu = 1LL << 40; c.exit_code = 0; c.fault_kind = 0; c.fault_vaddr = 0; c.fault_len = 0;
    c.stack_ptr = c.stack_wptr = (uint8_t *)stack; c.stack_len = c.stack_wlen = sizeof(stack); c.rodata_vaddr = 0x100000000ULL;
    p->fn(&c);
    if (c.exit_code != 0U || c.regs[0] != 1ULL) return "miss";
    *units = p->k[5] ? p->k[6] : stack[p->k[6]];
    if (p->k[2] == 0ULL) for (uint64_t i = 0; i < p->n_put; i++) { const uint64_t *q = p->put + 4U * i, v = q[2] ? q[3] : stack[q[3]]; memcpy(out[q[1] >> 24] + (q[1] & 0xFFFFFFU), &v, (size_t)q[0]); }
    return NULL;
}
int main(int argc, char **argv) {
    enum { MAXP = 4096 }; Run *R = calloc((size_t)argc, sizeof(Run)); Path *P = calloc(MAXP, sizeof(Path)); int np = 0;
    long rets = 0, kept = 0, refused = 0, held = 0, other = 0, miss = 0, wrong = 0; double keep_ns = 0, comp_ns = 0, run_ns = 0; long timed = 0;
    for (int f = 2; f < argc; f++) {
        Run *r = &R[f]; if (load(r, argv[f])) { fprintf(stderr, "%s\n", argv[f]); continue; }
        const uint64_t *x = r->w + r->after; if (x[0] != 0ULL) continue;    /* the machine stopped it */
        int first = -1;
        for (int i = 0; i < np; i++) if (same_shape(P[i].r, r)) {
            uint8_t *out[256] = {0}; for (int s = 0; s < 256; s++) if (r->len[s]) { out[s] = malloc(r->len[s] + 8U); memcpy(out[s], r->slot[s], r->len[s]); }
            uint64_t u = 0; const char *e = run(&P[i], r, out, &u);
            if (!e) {
                int ok = P[i].k[2] == x[1] && u == x[2]; const uint64_t *y = x + 4; 
                if (ok && x[1] == 0ULL) for (uint64_t s = 0; s < x[3] && ok; s++) { ok = y[0] == r->len[s] && !memcmp(y + 1, out[s], y[0]); y += 1U + (y[0] + 7U) / 8U; }
                if (!ok) { wrong++; printf("WRONG %s on the path of another run\n", argv[f]); }
                held++; first = i;
                const double t0 = now(); for (int j = 0; j < 200; j++) (void)run(&P[i], r, out, &u); run_ns += (now() - t0) / 200.0; timed++;
            }
            for (int s = 0; s < 256; s++) free(out[s]);
            if (first >= 0) break;
        }
        if (first >= 0) continue;
        char q[4096]; snprintf(q, sizeof(q), "%s/%s", argv[1], r->pid); uint64_t ez; uint64_t *elf = slurp(q, &ez); if (!elf || np == MAXP) continue;
        uint64_t cap = 1U << 20; uint64_t *k = malloc(cap * 8U); double t0 = now();
        const int64_t n = trjitt_keep_run((const uint8_t *)elf, ez, r->w, r->n, k, cap); keep_ns += now() - t0; free(elf);
        if (n <= 0) { if (n == 0 && strstr((char *)k, "inner call")) other++; else { refused++; if (getenv("WHY")) printf("%s: %s\n", argv[f], n ? "?" : (char *)k); } free(k); continue; }
        Path *p = &P[np]; p->r = malloc(sizeof(Run)); if (load(p->r, argv[f])) continue; p->k = k; p->n_in = k[3]; p->n_put = k[4]; p->in = k + 10; p->put = p->in + 2U * p->n_in; TrjittHostProgram *h = NULL;
        const TrjittHostConfig cfg = { .text_vaddr = 0x100000000ULL, .max_call_depth = 64U }; t0 = now();
        const int64_t rc = trjitt_host_compile_with_config((const uint8_t *)(p->put + 4U * p->n_put + 2U * k[9]), k[7], 0U, 0U, &cfg, &h); comp_ns += now() - t0;
        if (rc != 0 || !(p->fn = trjitt_host_fn_ptr(h))) { printf("%s does not compile: %lld\n", argv[f], (long long)rc); wrong++; continue; }
        kept++; rets += k[8] != 0U; np++; f--; /* the run itself goes over its own path next */
        free(R[f + 1].w - 4);
    }
    (void)miss;
    printf("paths %ld (%ld with return data), runs on them %ld, WRONG %ld; with inner calls %ld, not kept %ld; keep %.2f ms, compile %.2f ms a path; %.0f ns a run with gathering and writing\n",
           kept, rets, held, wrong, other, refused, keep_ns / 1e6 / (double)(kept ? kept : 1), comp_ns / 1e6 / (double)(kept ? kept : 1), run_ns / (double)(timed ? timed : 1));
    return wrong != 0 || kept == 0;
}
