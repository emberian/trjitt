/* fission_gpu DUMP [--pools P] [--reps R] [--reducer interp|wave|gen|gen+wave] [--div bits|ballot|short]
 *                  [--no-barrier] [--corrupt] [--dir DIR] [--src DIR] [--gen-max N] [--gen-no-short] [--quiet]
 *
 * Phase 2 of sim/pool_fission.h on the GPU, on a reduce problem written by
 * tests/pool_fission_conformance.c (FISSION_DUMP; the layout is in README.md beside this file).
 *
 * One batch is one command buffer and one vkQueueSubmit: the inputs are copied from a staging
 * buffer to device-local buffers, three compute dispatches run (fission_pre.comp over the
 * digests, fission_reduce.comp with one workgroup per pool, fission_post.comp over the
 * transactions), and the results are copied to a readback buffer. The host then compares which
 * path held for every transaction, the shared words each read and the final shared bytes with
 * what the engine recorded in the dump, and the post stage's records with what it derives from
 * the dump itself. Any difference is a non-zero exit.
 *
 * --pools P runs P copies of the problem as P independent pools: each has its own digests,
 * parameters, shared bytes and outputs in the buffers (the shapes are shared), and each is
 * compared with the dump.
 * --corrupt flips one bit of one parameter word of a digest in the middle of the batch (of the
 * middle pool) before the upload: the comparison has to report differences. --corrupt-chain
 * makes that digest its own `next` instead: the pre stage has to reject it.
 */
#define _POSIX_C_SOURCE 200809L
#include "../../sim/pool_fission.h"

#include <vulkan/vulkan.h>

#include <inttypes.h>
#include <libgen.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---- mirrors of fission_common.glsl ---------------------------------------------------------- */
#define FX_UNSET 0xFFFFFFFCU
#define FX_MAX_CHAIN 4U
enum { SHP_WORDS = 16, SHP_FLAGS = 0, SHP_N_PARAMS, SHP_N_CONSTS, SHP_N_OPS, SHP_N_VALUES, SHP_N_LOADS, SHP_N_STORES,
       SHP_OPS_OFF, SHP_CONSTS_OFF, SHP_STORES_OFF, SHP_LOADS_OFF, SHP_MAX_END, SHP_GEN_ID, SHP_SCHED_OFF, SHP_N_STEPS, SHP_MAX_OUT };
enum { PST_WORDS = 8, PST_DONE = 0, PST_STOP, PST_DETAIL, PST_EVALS, PST_MISSES, PST_SUBGROUP, PST_MAGIC };
enum { CNT_WORDS = 8 };
#define ARENA_MAX_BYTES 8192U
#define MAX_VALUES 1024U
#define LANES 32U
typedef struct PoolDesc {
    uint32_t digest_base, n_digests, n_tx, tx_base;
    uint32_t param_base, n_params, arena_base, arena_len;
    uint32_t out_base, n_out_words, pad0, pad1;
} PoolDesc;

enum { B_POOLS, B_DIGESTS, B_PARAMS, B_SHAPES, B_OUTOFF, B_RECS, B_ARENA, B_TAKEN, B_OUTW, B_STATUS, B_RESULTS, B_COUNTS,
       B_OPS, B_CONSTS, B_SCHED, B_COUNT };

/* ---- the dump (as fission_ref.c reads it) ------------------------------------------------------ */
typedef struct Shape {
    uint32_t n_params, n_consts, n_ops, n_values, n_loads, n_guards, n_stores, n_calls, klass, members;
    const uint64_t *consts;
    const TrjittFissionOp *ops;
} Shape;

typedef struct Problem {
    uint64_t n_tx, n_digests, n_shapes, n_params, arena_len, n_out_words;
    const TrjittPoolDigest *digests;
    const uint64_t *params;
    const uint8_t *arena0, *arena_final;
    const uint32_t *taken, *out_off;
    const uint64_t *out_words;
    Shape *shapes;
} Problem;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void die(const char *what) { fprintf(stderr, "fission_gpu: %s\n", what); exit(2); }

static int load(const char *path, Problem *p) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)len + 8U);
    if (!buf || fread(buf, 1U, (size_t)len, f) != (size_t)len) { fclose(f); return -1; }
    fclose(f);
    if (len < 56 || memcmp(buf, "FXDUMP01", 8U) != 0) return -1;
    memcpy(p, buf + 8U, 48U);
    const uint8_t *at = buf + 56U, *const end = buf + len;
    #define TAKE(ptr, type, bytes) do { if ((uint64_t)(bytes) > (uint64_t)(end - at)) return -1; \
                                        (ptr) = (const type *)at; at += ((size_t)(bytes) + 7U) & ~(size_t)7U; } while (0)
    if (p->n_digests > UINT32_MAX / 64U || p->n_params > UINT32_MAX / 16U || p->n_out_words > UINT32_MAX / 16U ||
        p->n_tx > p->n_digests || p->n_shapes > 65535U || p->arena_len > UINT32_MAX / 2U) return -1;
    TAKE(p->digests, TrjittPoolDigest, p->n_digests * sizeof(TrjittPoolDigest));
    TAKE(p->params, uint64_t, p->n_params * 8U);
    TAKE(p->arena0, uint8_t, p->arena_len);
    TAKE(p->arena_final, uint8_t, p->arena_len);
    TAKE(p->taken, uint32_t, p->n_tx * 4U);
    TAKE(p->out_off, uint32_t, p->n_tx * 4U);
    TAKE(p->out_words, uint64_t, p->n_out_words * 8U);
    p->shapes = (Shape *)calloc(p->n_shapes ? p->n_shapes : 1U, sizeof(Shape));
    for (uint64_t s = 0U; s < p->n_shapes; s++) {
        Shape *sh = &p->shapes[s];
        if (end - at < 48) return -1;
        memcpy(sh, at, 40U);
        at += 48U;
        TAKE(sh->consts, uint64_t, (uint64_t)sh->n_consts * 8U);
        TAKE(sh->ops, TrjittFissionOp, (uint64_t)sh->n_ops * sizeof(TrjittFissionOp));
    }
    #undef TAKE
    return (at <= end) ? 0 : -1;
}

/* ---- shapes: checks, the lists the reducer follows, generated GLSL, the wave schedule ---------- */

/* What an operation reads and whether it defines a value: 0 none, 1 a, 2 a and b, 4 a, b, c, d. */
static int op_reads(uint8_t op) {
    if (op >= TRJITT_FX_ADD && op <= TRJITT_FX_SET) return 2;
    if (op >= TRJITT_FX_NEG && op <= TRJITT_FX_BSWAP64) return 1;
    switch (op) {
        case TRJITT_FX_GUARD: case TRJITT_FX_STORE: case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: return 1;
        case TRJITT_FX_UDIVMOD128: return 4;
        default: return 0;
    }
}
static int op_defines(uint8_t op) {
    return (op >= TRJITT_FX_ADD && op <= TRJITT_FX_BSWAP64) || op == TRJITT_FX_LOAD || op == TRJITT_FX_UDIVMOD128 ||
           op == TRJITT_FX_PART || op == TRJITT_FX_ACCEQ;
}

/* The tape is one every reducer here evaluates exactly as fission_ref.c does: every operand is a
 * value defined earlier in the tape, widths and counts are within what the format allows, a
 * division is followed by its three PARTs. Returns the SHP_FLAGS word. */
static uint32_t check_shape(const Shape *sh, uint32_t *max_end, uint32_t *max_out) {
    const uint32_t base = sh->n_params + sh->n_consts;
    *max_end = 0U; *max_out = 0U;
    if (sh->n_params > TRJITT_FISSION_MAX_PARAMS || sh->n_consts > 65535U || sh->n_ops > 65535U) return 0U;
    if (sh->n_values != base + sh->n_ops || sh->n_values > MAX_VALUES) return 0U;
    uint8_t *defd = (uint8_t *)calloc((size_t)sh->n_values + 4U, 1U);
    memset(defd, 1, base);
    uint32_t flags = 1U, n_ld = 0U, n_st = 0U, parts = 0U;
    uint64_t end = 0U;
    for (uint32_t i = 0U; i < sh->n_ops && flags == 1U; i++) {
        const TrjittFissionOp *o = &sh->ops[i];
        const uint32_t r = base + i, opnd[4] = { o->a, o->b, o->c, o->d };
        if (o->op == TRJITT_FX_CALLF || o->op == TRJITT_FX_CALLOUT) { flags = 2U; break; }
        if (o->op >= TRJITT_FX_OP_COUNT || o->op == TRJITT_FX_CONST || o->op == TRJITT_FX_OUT) { flags = 0U; break; }
        if ((o->op == TRJITT_FX_PART) != (parts != 0U)) { flags = 0U; break; }
        if (parts) { parts--; continue; }
        for (int k = 0; k < op_reads(o->op); k++) if (opnd[k] >= r || !defd[opnd[k]]) flags = 0U;
        if (o->op == TRJITT_FX_LOAD || o->op == TRJITT_FX_STORE) {
            if (o->aux < 1U || o->aux > 8U) flags = 0U;
            if ((uint64_t)o->imm + o->aux > end) end = (uint64_t)o->imm + o->aux;
        }
        if (o->op == TRJITT_FX_LOAD) { n_ld++; if (o->d >= sh->n_loads) flags = 0U; else if (o->d + 1U > *max_out) *max_out = o->d + 1U; }
        if (o->op == TRJITT_FX_STORE) n_st++;
        if (o->op == TRJITT_FX_UDIVMOD128) { parts = 3U; defd[r + 1U] = defd[r + 2U] = defd[r + 3U] = 1U; }
        defd[r] = (uint8_t)op_defines(o->op);
    }
    free(defd);
    if (parts != 0U && flags == 1U) flags = 0U;
    if (flags == 1U && (n_ld != sh->n_loads || sh->n_loads > TRJITT_FISSION_MAX_LOADS || n_st != sh->n_stores || n_st > 64U ||
                        end > ARENA_MAX_BYTES)) flags = 0U;
    *max_end = (uint32_t)(end > UINT32_MAX ? UINT32_MAX : end);
    return flags;
}

typedef struct Tables {
    uint32_t *shp; size_t shp_words;
    TrjittFissionOp *ops; size_t n_ops;
    uint64_t *consts; size_t n_consts;
    uint32_t *sched; size_t sched_words;         /* uvec4 per (step, lane) */
    uint32_t n_valid, n_gen, n_call;
    uint64_t sched_steps_weighted, ops_weighted; /* over digests, for the report */
} Tables;

static void operand(char *buf, size_t cap, const Shape *sh, uint32_t x) {
    if (x < sh->n_params) snprintf(buf, cap, "p%u", x);
    else if (x < sh->n_params + sh->n_consts) snprintf(buf, cap, "0x%" PRIx64 "ul", sh->consts[x - sh->n_params]);
    else snprintf(buf, cap, "v%u", x);
}
static int is_const(const Shape *sh, uint32_t x, uint64_t *v) {
    if (x < sh->n_params || x >= sh->n_params + sh->n_consts) return 0;
    *v = sh->consts[x - sh->n_params];
    return 1;
}

/* Straight-line GLSL for one shape: values are locals, constants are literals, guards accumulate
 * into `ok` (tested before each division and before the stores), a division by a constant below
 * 2^16 is the short division with the divisor as a literal. */
static void gen_shape(FILE *f, const Shape *sh, uint32_t s, int no_short) {
    const uint32_t base = sh->n_params + sh->n_consts;
    char A[40], B[40], C[40], D[40];
    fprintf(f, "bool gen_shape_%u(uint pa, uint oa) {\n    bool ok = true;\n    uint64_t aal = 0ul, aah = 0ul, abl = 0ul, abh = 0ul;\n", s);
    for (uint32_t k = 0U; k < sh->n_params; k++) fprintf(f, "    const uint64_t p%u = params[pa + %uu];\n", k, k);
    for (uint32_t i = 0U; i < sh->n_ops; i++) {
        const TrjittFissionOp *o = &sh->ops[i];
        const uint32_t r = base + i;
        uint64_t cv = 0U, cw = 0U;
        operand(A, sizeof A, sh, o->a); operand(B, sizeof B, sh, o->b);
        const char *e = NULL;
        char expr[200];
        switch (o->op) {
            case TRJITT_FX_NOP: case TRJITT_FX_PART: case TRJITT_FX_STORE: continue;
            case TRJITT_FX_LOAD:
                if (o->aux == 8U && (o->imm & 3U) == 0U) snprintf(expr, sizeof expr, "pack64(arena[%uu], arena[%uu])", o->imm / 4U, o->imm / 4U + 1U);
                else snprintf(expr, sizeof expr, "ld(%uu, %uu)", o->imm, (unsigned)o->aux);
                e = expr; break;
            case TRJITT_FX_GUARD: fprintf(f, "    ok = ok && (%s %s 0ul);\n", A, o->aux ? "!=" : "=="); continue;
            case TRJITT_FX_UDIVMOD128:
                operand(C, sizeof C, sh, o->c); operand(D, sizeof D, sh, o->d);
                fprintf(f, "    uint64_t v%u = 0ul, v%u = 0ul, v%u = 0ul, v%u = 0ul;\n", r, r + 1U, r + 2U, r + 3U);
                if (!no_short && is_const(sh, o->c, &cv) && is_const(sh, o->d, &cw) && cw == 0U && cv < 65536U) {
                    if (cv == 0U) fprintf(f, "    ok = false;\n");
                    else fprintf(f, "    if (ok) udivmod128_short(%s, %s, %uu, v%u, v%u, v%u, v%u);\n", A, B, (unsigned)cv, r, r + 1U, r + 2U, r + 3U);
                } else fprintf(f, "    if (ok) ok = udivmod128(%s, %s, %s, %s, v%u, v%u, v%u, v%u);\n", A, B, C, D, r, r + 1U, r + 2U, r + 3U);
                continue;
            case TRJITT_FX_ACCZ: fprintf(f, "    aal = 0ul; aah = 0ul; abl = 0ul; abh = 0ul;\n"); continue;
            case TRJITT_FX_ACCA: fprintf(f, "    aal += %s; aah += uint64_t(aal < %s);\n", A, A); continue;
            case TRJITT_FX_ACCB: fprintf(f, "    abl += %s; abh += uint64_t(abl < %s);\n", A, A); continue;
            case TRJITT_FX_ACCEQ: e = "uint64_t(aal == abl && aah == abh)"; break;
            case TRJITT_FX_ADD: snprintf(expr, sizeof expr, "%s + %s", A, B); e = expr; break;
            case TRJITT_FX_SUB: snprintf(expr, sizeof expr, "%s - %s", A, B); e = expr; break;
            case TRJITT_FX_MUL: snprintf(expr, sizeof expr, "%s * %s", A, B); e = expr; break;
            case TRJITT_FX_OR:  snprintf(expr, sizeof expr, "%s | %s", A, B); e = expr; break;
            case TRJITT_FX_AND: snprintf(expr, sizeof expr, "%s & %s", A, B); e = expr; break;
            case TRJITT_FX_XOR: snprintf(expr, sizeof expr, "%s ^ %s", A, B); e = expr; break;
            case TRJITT_FX_SHL: case TRJITT_FX_SHR:
                if (is_const(sh, o->b, &cv)) snprintf(expr, sizeof expr, "%s %s %uu", A, o->op == TRJITT_FX_SHL ? "<<" : ">>", (unsigned)(cv & 63U));
                else snprintf(expr, sizeof expr, "%s %s (uint(%s) & 63u)", A, o->op == TRJITT_FX_SHL ? "<<" : ">>", B);
                e = expr; break;
            case TRJITT_FX_EQ:  snprintf(expr, sizeof expr, "uint64_t(%s == %s)", A, B); e = expr; break;
            case TRJITT_FX_NE:  snprintf(expr, sizeof expr, "uint64_t(%s != %s)", A, B); e = expr; break;
            case TRJITT_FX_LTU: snprintf(expr, sizeof expr, "uint64_t(%s < %s)", A, B); e = expr; break;
            case TRJITT_FX_LEU: snprintf(expr, sizeof expr, "uint64_t(%s <= %s)", A, B); e = expr; break;
            case TRJITT_FX_LTS: snprintf(expr, sizeof expr, "uint64_t(int64_t(%s) < int64_t(%s))", A, B); e = expr; break;
            case TRJITT_FX_LES: snprintf(expr, sizeof expr, "uint64_t(int64_t(%s) <= int64_t(%s))", A, B); e = expr; break;
            case TRJITT_FX_SET: snprintf(expr, sizeof expr, "uint64_t((%s & %s) != 0ul)", A, B); e = expr; break;
            default: snprintf(expr, sizeof expr, "op2(%uu, %s, %s)", (unsigned)o->op, A, o->op >= TRJITT_FX_NEG ? "0ul" : B); e = expr; break;
        }
        fprintf(f, "    const uint64_t v%u = %s;\n", r, e);
    }
    fprintf(f, "    if (ok && lane0) {\n");
    for (uint32_t i = 0U; i < sh->n_ops; i++) if (sh->ops[i].op == TRJITT_FX_LOAD) fprintf(f, "        outw[oa + %uu] = v%u;\n", (unsigned)sh->ops[i].d, base + i);
    for (uint32_t i = 0U; i < sh->n_ops; i++) if (sh->ops[i].op == TRJITT_FX_STORE) {
        operand(A, sizeof A, sh, sh->ops[i].a);
        fprintf(f, "        st(%uu, %uu, %s);\n", sh->ops[i].imm, (unsigned)sh->ops[i].aux, A);
    }
    fprintf(f, "    }\n    sync();\n    return ok;\n}\n\n");
}

/* if (gen < mid) { .. } else { .. } down to one function per leaf: the generated ids are 1 .. n,
 * the shapes with the most digests first. */
static void gen_tree(FILE *f, const uint32_t *shape_of, uint32_t lo, uint32_t hi, int depth) {
    if (hi - lo == 1U) { fprintf(f, "%*sh = gen_shape_%u(pa, oa);\n", 4 * depth, "", shape_of[lo]); return; }
    const uint32_t mid = lo + (hi - lo) / 2U;
    fprintf(f, "%*sif (gen < %uu) {\n", 4 * depth, "", mid);
    gen_tree(f, shape_of, lo, mid, depth + 1);
    fprintf(f, "%*s} else {\n", 4 * depth, "");
    gen_tree(f, shape_of, mid, hi, depth + 1);
    fprintf(f, "%*s}\n", 4 * depth, "");
}

/* The wave schedule of one shape. A step is LANES entries, one per lane; the entries of a step do
 * not read each other's results, so the lanes evaluate them at once. Operations are placed in
 * tape order at the first step after the steps of everything they read with a free lane. An
 * entry is a uvec4:
 *   x = op | aux << 8 | whole-wave << 15 | dst << 16     dst: the value it defines (0xFFFF: none)
 *   y = a | b << 16,  z = c | d << 16,  w = imm
 * Stores and no-ops have no entry: the stores are applied from the shape's store list. */
typedef struct Sched { uint32_t *w; uint32_t n_steps, cap_steps; uint32_t *fill; } Sched;

static void sched_shape(const Shape *sh, Sched *sc) {
    const uint32_t base = sh->n_params + sh->n_consts;
    uint32_t *ready = (uint32_t *)calloc((size_t)sh->n_values + 4U, 4U);   /* first step that may read the value */
    uint32_t acc_ready = 0U;
    sc->n_steps = 0U;
    for (uint32_t i = 0U; i < sh->n_ops; i++) {
        const TrjittFissionOp *o = &sh->ops[i];
        if (o->op == TRJITT_FX_NOP || o->op == TRJITT_FX_PART || o->op == TRJITT_FX_STORE) continue;
        const uint32_t r = base + i, opnd[4] = { o->a, o->b, o->c, o->d };
        uint32_t step = 0U;
        for (int k = 0; k < op_reads(o->op); k++) if (ready[opnd[k]] > step) step = ready[opnd[k]];
        /* evaluated by the whole wave on the same values: the accumulator operations (the accumulators are
         * registers of every lane) and everything that divides (the ballot division needs all 32 lanes) */
        const int acc = (o->op >= TRJITT_FX_ACCZ && o->op <= TRJITT_FX_ACCEQ);
        const int all = acc || o->op == TRJITT_FX_UDIVMOD128 || (o->op >= TRJITT_FX_DIV && o->op <= TRJITT_FX_SMOD);
        if (acc && acc_ready > step) step = acc_ready;
        for (;; step++) {
            if (step == sc->cap_steps) {
                sc->cap_steps = sc->cap_steps ? sc->cap_steps * 2U : 64U;
                sc->w = (uint32_t *)realloc(sc->w, (size_t)sc->cap_steps * LANES * 16U);
                sc->fill = (uint32_t *)realloc(sc->fill, (size_t)sc->cap_steps * 4U);
            }
            if (step >= sc->n_steps) { memset(sc->w + (size_t)step * LANES * 4U, 0, LANES * 16U); sc->fill[step] = 0U; sc->n_steps = step + 1U; }
            if (all ? sc->fill[step] == 0U : (sc->fill[step] < LANES)) break;
        }
        for (uint32_t k = all ? 0U : sc->fill[step]; k < (all ? LANES : sc->fill[step] + 1U); k++) {
            uint32_t *e = sc->w + ((size_t)step * LANES + k) * 4U;
            e[0] = (uint32_t)o->op | ((uint32_t)o->aux << 8) | (all ? 0x8000U : 0U) | ((op_defines(o->op) ? r : 0xFFFFU) << 16);
            e[1] = (uint32_t)o->a | ((uint32_t)o->b << 16);
            e[2] = (uint32_t)o->c | ((uint32_t)o->d << 16);
            e[3] = o->imm;
        }
        sc->fill[step] = all ? LANES : sc->fill[step] + 1U;
        ready[r] = step + 1U;
        if (o->op == TRJITT_FX_UDIVMOD128) ready[r + 1U] = ready[r + 2U] = ready[r + 3U] = step + 1U;
        if (acc) acc_ready = step + 1U;
    }
    free(ready);
}

static void build_tables(const Problem *p, Tables *t, uint32_t gen_max, const char *gen_path, int no_short) {
    memset(t, 0, sizeof *t);
    size_t n_ops = 0U, n_consts = 0U, lists = 0U;
    for (uint64_t s = 0U; s < p->n_shapes; s++) { n_ops += p->shapes[s].n_ops; n_consts += p->shapes[s].n_consts; lists += 2U * ((size_t)p->shapes[s].n_loads + p->shapes[s].n_stores); }
    t->shp_words = p->n_shapes * SHP_WORDS + lists + 4U;
    t->shp = (uint32_t *)calloc(t->shp_words + 2U * n_ops, 4U);
    t->ops = (TrjittFissionOp *)calloc(n_ops + 1U, sizeof(TrjittFissionOp));
    t->consts = (uint64_t *)calloc(n_consts + 1U, 8U);
    /* the shapes with the most digests get a generated function */
    uint32_t *order = (uint32_t *)calloc(p->n_shapes + 1U, 4U);
    for (uint32_t s = 0U; s < p->n_shapes; s++) order[s] = s;
    for (uint32_t i = 1U; i < p->n_shapes; i++)
        for (uint32_t j = i; j > 0U && p->shapes[order[j]].members > p->shapes[order[j - 1U]].members; j--) { const uint32_t x = order[j]; order[j] = order[j - 1U]; order[j - 1U] = x; }
    size_t at = p->n_shapes * SHP_WORDS;
    Sched sc = { 0 };
    size_t sched_cap = 0U;
    for (uint64_t s = 0U; s < p->n_shapes; s++) {
        const Shape *sh = &p->shapes[s];
        uint32_t *h = t->shp + s * SHP_WORDS, max_end, max_out;
        h[SHP_FLAGS] = check_shape(sh, &max_end, &max_out);
        t->n_valid += (h[SHP_FLAGS] == 1U);
        t->n_call += (h[SHP_FLAGS] == 2U);
        h[SHP_N_PARAMS] = sh->n_params; h[SHP_N_CONSTS] = sh->n_consts; h[SHP_N_OPS] = sh->n_ops; h[SHP_N_VALUES] = sh->n_values;
        h[SHP_N_LOADS] = sh->n_loads; h[SHP_N_STORES] = sh->n_stores; h[SHP_MAX_END] = max_end; h[SHP_MAX_OUT] = max_out;
        h[SHP_OPS_OFF] = (uint32_t)t->n_ops; h[SHP_CONSTS_OFF] = (uint32_t)t->n_consts;
        memcpy(t->ops + t->n_ops, sh->ops, (size_t)sh->n_ops * sizeof(TrjittFissionOp));
        memcpy(t->consts + t->n_consts, sh->consts, (size_t)sh->n_consts * 8U);
        t->n_ops += sh->n_ops; t->n_consts += sh->n_consts;
        t->ops_weighted += (uint64_t)sh->n_ops * sh->members;
        if (h[SHP_FLAGS] != 1U) continue;
        const uint32_t base = sh->n_params + sh->n_consts;
        h[SHP_STORES_OFF] = (uint32_t)at;
        for (uint32_t i = 0U; i < sh->n_ops; i++) if (sh->ops[i].op == TRJITT_FX_STORE) { t->shp[at++] = sh->ops[i].imm; t->shp[at++] = (uint32_t)sh->ops[i].a | ((uint32_t)sh->ops[i].aux << 16); }
        h[SHP_LOADS_OFF] = (uint32_t)at;
        for (uint32_t i = 0U; i < sh->n_ops; i++) if (sh->ops[i].op == TRJITT_FX_LOAD) { t->shp[at++] = sh->ops[i].d; t->shp[at++] = base + i; }
        sched_shape(sh, &sc);
        h[SHP_SCHED_OFF] = (uint32_t)(t->sched_words / 4U);
        h[SHP_N_STEPS] = sc.n_steps;
        const size_t add = (size_t)sc.n_steps * LANES * 4U;
        if (t->sched_words + add > sched_cap) { sched_cap = (t->sched_words + add) * 2U; t->sched = (uint32_t *)realloc(t->sched, sched_cap * 4U); }
        memcpy(t->sched + t->sched_words, sc.w, add * 4U);
        t->sched_words += add;
        t->sched_steps_weighted += (uint64_t)sc.n_steps * sh->members;
    }
    free(sc.w); free(sc.fill);
    if (!t->sched) { t->sched = (uint32_t *)calloc(4U, 4U); }
    if (gen_path) {
        FILE *f = fopen(gen_path, "w");
        if (!f) die("cannot write the generated shader source");
        fprintf(f, "/* Written by fission_gpu from the dump: one straight-line function per shape. */\n\n");
        for (uint32_t k = 0U; k < p->n_shapes && t->n_gen < gen_max; k++) {
            const uint32_t s = order[k];
            if (t->shp[s * SHP_WORDS + SHP_FLAGS] != 1U || p->shapes[s].members == 0U) continue;
            gen_shape(f, &p->shapes[s], s, no_short);
            t->shp[s * SHP_WORDS + SHP_GEN_ID] = ++t->n_gen;
        }
        uint32_t *shape_of = (uint32_t *)calloc(p->n_shapes + 2U, 4U);
        for (uint32_t s = 0U; s < p->n_shapes; s++) if (t->shp[s * SHP_WORDS + SHP_GEN_ID]) shape_of[t->shp[s * SHP_WORDS + SHP_GEN_ID]] = s;
        fprintf(f, "bool eval_gen(uint gen, uint pa, uint oa) {\n    bool h = false;\n");
        if (t->n_gen) gen_tree(f, shape_of, 1U, t->n_gen + 1U, 1);
        fprintf(f, "    return h;\n}\n");
        free(shape_of);
        fclose(f);
    }
    free(order);
}

/* ---- Vulkan ------------------------------------------------------------------------------------ */
#define VK(call) do { const VkResult vk_r_ = (call); if (vk_r_ != VK_SUCCESS) { fprintf(stderr, "fission_gpu: %s = %d\n", #call, (int)vk_r_); exit(2); } } while (0)

typedef struct Gpu {
    VkInstance inst;
    VkPhysicalDevice phys;
    VkPhysicalDeviceProperties props;
    VkPhysicalDeviceMemoryProperties mem;
    VkDevice dev;
    uint32_t family;
    VkQueue queue;
    uint64_t submits;
} Gpu;

static void gpu_open(Gpu *g) {
    const VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .pApplicationName = "fission_gpu", .apiVersion = VK_API_VERSION_1_3 };
    const VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VK(vkCreateInstance(&ici, NULL, &g->inst));
    uint32_t n = 16U;
    VkPhysicalDevice devs[16];
    const VkResult er = vkEnumeratePhysicalDevices(g->inst, &n, devs);
    if (er != VK_SUCCESS && er != VK_INCOMPLETE) die("vkEnumeratePhysicalDevices failed");
    g->phys = VK_NULL_HANDLE;
    for (uint32_t i = 0U; i < n; i++) {
        VkPhysicalDeviceProperties pr;
        vkGetPhysicalDeviceProperties(devs[i], &pr);
        /* the discrete AMD card by name and vendor: never a software rasterizer or the integrated GPU */
        if (pr.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU && pr.vendorID == 0x1002U &&
            (strstr(pr.deviceName, "AMD") || strstr(pr.deviceName, "Radeon")) && !strstr(pr.deviceName, "llvmpipe")) { g->phys = devs[i]; g->props = pr; break; }
    }
    if (g->phys == VK_NULL_HANDLE) die("no discrete AMD device");
    vkGetPhysicalDeviceMemoryProperties(g->phys, &g->mem);

    VkPhysicalDeviceVulkan13Features f13 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES };
    VkPhysicalDeviceFeatures2 f2 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f13 };
    vkGetPhysicalDeviceFeatures2(g->phys, &f2);
    if (!f2.features.shaderInt64) die("the device has no shaderInt64");
    if (!f13.subgroupSizeControl || !f13.computeFullSubgroups) die("the device has no subgroup size control");
    VkPhysicalDeviceVulkan13Properties p13 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_PROPERTIES };
    VkPhysicalDeviceVulkan11Properties p11 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_PROPERTIES, .pNext = &p13 };
    VkPhysicalDeviceProperties2 p2 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &p11 };
    vkGetPhysicalDeviceProperties2(g->phys, &p2);
    if (p13.minSubgroupSize > LANES || p13.maxSubgroupSize < LANES || !(p13.requiredSubgroupSizeStages & VK_SHADER_STAGE_COMPUTE_BIT))
        die("the device cannot run compute with subgroup size 32");
    if (!(p11.subgroupSupportedOperations & VK_SUBGROUP_FEATURE_BALLOT_BIT) || !(p11.subgroupSupportedStages & VK_SHADER_STAGE_COMPUTE_BIT))
        die("the device has no subgroup ballot in compute");

    uint32_t nq = 16U;
    VkQueueFamilyProperties qf[16];
    vkGetPhysicalDeviceQueueFamilyProperties(g->phys, &nq, qf);
    g->family = UINT32_MAX;
    for (uint32_t i = 0U; i < nq; i++) if ((qf[i].queueFlags & VK_QUEUE_COMPUTE_BIT) && qf[i].timestampValidBits == 64U) { g->family = i; break; }
    if (g->family == UINT32_MAX) die("no compute queue with 64-bit timestamps");
    const float prio = 1.0f;
    const VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = g->family, .queueCount = 1U, .pQueuePriorities = &prio };
    VkPhysicalDeviceVulkan13Features e13 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .subgroupSizeControl = VK_TRUE, .computeFullSubgroups = VK_TRUE };
    const VkPhysicalDeviceFeatures2 e2 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &e13, .features = { .shaderInt64 = VK_TRUE } };
    const VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &e2, .queueCreateInfoCount = 1U, .pQueueCreateInfos = &qci };
    VK(vkCreateDevice(g->phys, &dci, NULL, &g->dev));
    vkGetDeviceQueue(g->dev, g->family, 0U, &g->queue);
}

typedef struct Buf { VkBuffer buf; VkDeviceMemory mem; VkDeviceSize size; void *map; } Buf;

static Buf buf_new(Gpu *g, VkDeviceSize size, VkBufferUsageFlags usage, VkMemoryPropertyFlags want, VkMemoryPropertyFlags avoid, int map) {
    Buf b = { .size = size < 16U ? 16U : ((size + 15U) & ~(VkDeviceSize)15U) };
    const VkBufferCreateInfo bci = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = b.size, .usage = usage, .sharingMode = VK_SHARING_MODE_EXCLUSIVE };
    VK(vkCreateBuffer(g->dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(g->dev, b.buf, &mr);
    uint32_t type = UINT32_MAX;
    for (int pass = 0; pass < 2 && type == UINT32_MAX; pass++)
        for (uint32_t i = 0U; i < g->mem.memoryTypeCount; i++) {
            const VkMemoryPropertyFlags fl = g->mem.memoryTypes[i].propertyFlags;
            if ((mr.memoryTypeBits & (1U << i)) && (fl & want) == want && (pass == 1 || !(fl & avoid))) { type = i; break; }
        }
    if (type == UINT32_MAX) die("no memory type for a buffer");
    const VkMemoryAllocateInfo mai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = mr.size, .memoryTypeIndex = type };
    VK(vkAllocateMemory(g->dev, &mai, NULL, &b.mem));
    VK(vkBindBufferMemory(g->dev, b.buf, b.mem, 0U));
    if (map) VK(vkMapMemory(g->dev, b.mem, 0U, VK_WHOLE_SIZE, 0U, &b.map));
    return b;
}

static uint32_t *read_spv(const char *path, size_t *bytes) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "fission_gpu: cannot read %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    const long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t *w = (uint32_t *)malloc((size_t)len + 4U);
    if (fread(w, 1U, (size_t)len, f) != (size_t)len) die("short read of a SPIR-V file");
    fclose(f);
    *bytes = (size_t)len;
    return w;
}

static VkPipeline pipeline_new(Gpu *g, VkPipelineLayout layout, const char *spv, int wave32, const uint32_t *spec, uint32_t n_spec) {
    size_t bytes;
    uint32_t *code = read_spv(spv, &bytes);
    const VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = bytes, .pCode = code };
    VkShaderModule mod;
    VK(vkCreateShaderModule(g->dev, &smi, NULL, &mod));
    VkSpecializationMapEntry ent[4];
    for (uint32_t i = 0U; i < n_spec; i++) ent[i] = (VkSpecializationMapEntry){ .constantID = i, .offset = 4U * i, .size = 4U };
    const VkSpecializationInfo si = { .mapEntryCount = n_spec, .pMapEntries = ent, .dataSize = 4U * n_spec, .pData = spec };
    const VkPipelineShaderStageRequiredSubgroupSizeCreateInfo sg = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO, .requiredSubgroupSize = LANES };
    const VkComputePipelineCreateInfo ci = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .layout = layout,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .pNext = wave32 ? &sg : NULL,
                   .flags = wave32 ? VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT : 0U,
                   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = mod, .pName = "main", .pSpecializationInfo = n_spec ? &si : NULL } };
    VkPipeline p;
    VK(vkCreateComputePipelines(g->dev, VK_NULL_HANDLE, 1U, &ci, NULL, &p));
    vkDestroyShaderModule(g->dev, mod, NULL);
    free(code);
    return p;
}

static int cmp_d(const void *a, const void *b) { const double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
typedef struct Stat { double med, min, max; } Stat;
static Stat stat_of(double *v, uint32_t n) {
    qsort(v, n, sizeof(double), cmp_d);
    return (Stat){ .med = (n & 1U) ? v[n / 2U] : 0.5 * (v[n / 2U - 1U] + v[n / 2U]), .min = v[0], .max = v[n - 1U] };
}

int main(int argc, char **argv) {
    const char *dump = NULL, *dir = NULL, *src = NULL, *reducer = "gen+wave", *div = "short";
    uint32_t n_pools = 1U, reps = 5U, gen_max = 16U;
    int corrupt = 0, barrier = 1, quiet = 0, gen_no_short = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--pools") && i + 1 < argc) n_pools = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--reps") && i + 1 < argc) reps = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--gen-max") && i + 1 < argc) gen_max = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--reducer") && i + 1 < argc) reducer = argv[++i];
        else if (!strcmp(argv[i], "--div") && i + 1 < argc) div = argv[++i];
        else if (!strcmp(argv[i], "--dir") && i + 1 < argc) dir = argv[++i];
        else if (!strcmp(argv[i], "--src") && i + 1 < argc) src = argv[++i];
        else if (!strcmp(argv[i], "--corrupt")) corrupt = 1;
        else if (!strcmp(argv[i], "--corrupt-chain")) corrupt = 2;
        else if (!strcmp(argv[i], "--no-barrier")) barrier = 0;
        else if (!strcmp(argv[i], "--gen-no-short")) gen_no_short = 1;
        else if (!strcmp(argv[i], "--quiet")) quiet = 1;
        else if (argv[i][0] != '-' && !dump) dump = argv[i];
        else { fprintf(stderr, "usage: fission_gpu DUMP [--pools P] [--reps R] [--reducer interp|wave|gen|gen+wave] [--div bits|ballot|short] [--no-barrier] [--corrupt] [--corrupt-chain] [--dir DIR] [--src DIR] [--gen-max N] [--gen-no-short] [--quiet]\n"); return 2; }
    }
    if (!dump || n_pools == 0U || reps == 0U || reps > 1000U) die("usage: fission_gpu DUMP [--pools P] [--reps R] ...");
    const int r_gen = !strncmp(reducer, "gen", 3), r_wave = !strcmp(reducer, "wave") || !strcmp(reducer, "gen+wave");
    if (strcmp(reducer, "interp") && strcmp(reducer, "wave") && strcmp(reducer, "gen") && strcmp(reducer, "gen+wave")) die("--reducer is interp, wave, gen or gen+wave");
    const uint32_t div_mode = !strcmp(div, "bits") ? 0U : !strcmp(div, "ballot") ? 1U : !strcmp(div, "short") ? 2U : 99U;
    if (div_mode == 99U) die("--div is bits, ballot or short");
    char dirbuf[1024];
    if (!dir) { snprintf(dirbuf, sizeof dirbuf, "%s", argv[0]); dir = dirname(dirbuf); }
#ifdef FISSION_SRC_DIR
    if (!src) src = FISSION_SRC_DIR;
#endif
    if (!src) src = dir;
    setvbuf(stdout, NULL, _IOLBF, 0);

    Problem p;
    if (load(dump, &p) != 0) { fprintf(stderr, "fission_gpu: cannot read %s\n", dump); return 2; }
    if (p.arena_len > ARENA_MAX_BYTES) die("more shared bytes than the reducer keeps in LDS");
    if ((uint64_t)n_pools * p.n_digests > UINT32_MAX / 64U || (uint64_t)n_pools * p.n_params > UINT32_MAX / 16U ||
        (uint64_t)n_pools * p.n_out_words > UINT32_MAX / 16U) die("too many pools for 32-bit indices");

    /* shapes; for --reducer gen the generated GLSL and its SPIR-V */
    char path[1400], gen_src[1200], cmd[4200];
    snprintf(gen_src, sizeof gen_src, "%s/fission_shapes_gen.glsl", dir);
    Tables t;
    build_tables(&p, &t, gen_max, r_gen ? gen_src : NULL, gen_no_short);
    double gen_compile_ms = 0.0;
    if (r_gen) {
        const uint64_t c0 = now_ns();
        snprintf(cmd, sizeof cmd, "glslangValidator -V --quiet --target-env vulkan1.2 -DREDUCE_GEN %s -I'%s' -I'%s' '%s/fission_reduce.comp' -o '%s/fission_reduce_gen.spv'", r_wave ? "-DREDUCE_WAVE" : "", dir, src, src, dir);
        if (system(cmd) != 0) die("glslangValidator failed on the generated reducer");
        gen_compile_ms = (double)(now_ns() - c0) / 1e6;
    }

    /* which transactions the engine itself could not reduce from a tape */
    uint64_t first_fallback = p.n_tx;
    for (uint64_t i = 0U; i < p.n_tx; i++) if (p.taken[i] == TRJITT_FISSION_FALLBACK || p.taken[i] >= p.n_digests) { first_fallback = i; break; }
    /* the first transaction whose path has a call that has to be re-run: not reducible here */
    uint64_t first_call = p.n_tx;
    for (uint64_t i = 0U; i < p.n_tx && first_call == p.n_tx; i++) {
        uint32_t d = (uint32_t)i;
        for (uint32_t hop = 0U; hop < FX_MAX_CHAIN && d < p.n_digests; hop++) {
            const uint32_t s = p.digests[d].shape;
            if (s < p.n_shapes && t.shp[s * SHP_WORDS + SHP_FLAGS] == 2U) { first_call = i; break; }
            if (d == p.taken[i]) break;
            d = p.digests[d].next;
        }
    }

    /* ---- host copies of the batch: P pools, each with its own digests, parameters, bytes ---- */
    const uint32_t n_tx = (uint32_t)p.n_tx, n_dig = (uint32_t)p.n_digests, n_par = (uint32_t)p.n_params, n_ow = (uint32_t)p.n_out_words;
    const uint32_t arena_words = ((uint32_t)p.arena_len + 3U) / 4U;
    size_t in_size[B_COUNT] = { 0 }, out_size[B_COUNT] = { 0 }, dev_size[B_COUNT];
    in_size[B_POOLS] = (size_t)n_pools * sizeof(PoolDesc);
    in_size[B_DIGESTS] = (size_t)n_pools * n_dig * 16U;
    in_size[B_PARAMS] = (size_t)n_pools * n_par * 8U;
    in_size[B_SHAPES] = t.shp_words * 4U;
    in_size[B_OUTOFF] = (size_t)n_pools * n_tx * 4U;
    in_size[B_ARENA] = (size_t)n_pools * arena_words * 4U;
    in_size[B_OPS] = t.n_ops * 16U;
    in_size[B_CONSTS] = t.n_consts * 8U;
    in_size[B_SCHED] = r_wave ? t.sched_words * 4U : 16U;
    out_size[B_ARENA] = in_size[B_ARENA];
    out_size[B_TAKEN] = (size_t)n_pools * n_tx * 4U;
    out_size[B_OUTW] = (size_t)n_pools * n_ow * 8U;
    out_size[B_STATUS] = (size_t)n_pools * PST_WORDS * 4U;
    out_size[B_RESULTS] = (size_t)n_pools * n_tx * 16U;
    out_size[B_COUNTS] = (size_t)n_pools * CNT_WORDS * 4U;
    size_t in_off[B_COUNT], out_off_[B_COUNT], up_size = 0U, down_size = 0U;
    for (int b = 0; b < B_COUNT; b++) {
        dev_size[b] = in_size[b] > out_size[b] ? in_size[b] : out_size[b];
        in_off[b] = up_size; up_size += (in_size[b] + 15U) & ~(size_t)15U;
        out_off_[b] = down_size; down_size += (out_size[b] + 15U) & ~(size_t)15U;
    }
    dev_size[B_RECS] = (size_t)n_pools * n_dig * 32U;
    uint8_t *host_in = (uint8_t *)calloc(up_size + 16U, 1U), *host_out = (uint8_t *)calloc(down_size + 16U, 1U);
    if (!host_in || !host_out) die("out of memory");
    for (uint32_t q = 0U; q < n_pools; q++) {
        PoolDesc *pd = (PoolDesc *)(host_in + in_off[B_POOLS]) + q;
        *pd = (PoolDesc){ .digest_base = q * n_dig, .n_digests = n_dig, .n_tx = n_tx, .tx_base = q * n_tx, .param_base = q * n_par, .n_params = n_par,
                          .arena_base = q * arena_words, .arena_len = (uint32_t)p.arena_len, .out_base = q * n_ow, .n_out_words = n_ow };
        memcpy(host_in + in_off[B_DIGESTS] + (size_t)q * n_dig * 16U, p.digests, (size_t)n_dig * 16U);
        memcpy(host_in + in_off[B_PARAMS] + (size_t)q * n_par * 8U, p.params, (size_t)n_par * 8U);
        memcpy(host_in + in_off[B_OUTOFF] + (size_t)q * n_tx * 4U, p.out_off, (size_t)n_tx * 4U);
        memcpy(host_in + in_off[B_ARENA] + (size_t)q * arena_words * 4U, p.arena0, p.arena_len);
    }
    memcpy(host_in + in_off[B_SHAPES], t.shp, in_size[B_SHAPES]);
    memcpy(host_in + in_off[B_OPS], t.ops, in_size[B_OPS]);
    memcpy(host_in + in_off[B_CONSTS], t.consts, in_size[B_CONSTS]);
    if (r_wave) memcpy(host_in + in_off[B_SCHED], t.sched, in_size[B_SCHED]);

    uint32_t bad_pool = UINT32_MAX;
    if (corrupt) {
        bad_pool = n_pools / 2U;
        uint32_t d = n_tx / 2U;
        while (d < n_dig && (p.digests[d].shape >= p.n_shapes || p.digests[d].n_params == 0U)) d++;
        if (d >= n_dig) die("--corrupt: no digest with a parameter in the second half of the batch");
        if (corrupt == 2) {
            /* a digest that is its own `next`: the pre stage has to reject the chain, and the reducer to stop there */
            TrjittPoolDigest *dg = (TrjittPoolDigest *)(host_in + in_off[B_DIGESTS] + ((size_t)bad_pool * n_dig + d) * 16U);
            dg->next = d;
            printf("CORRUPT: digest %u of pool %u is its own next; that pool has to stop there with an invalid record (stop 3, detail 0x603)\n", d, bad_pool);
        } else {
            const size_t word = (size_t)bad_pool * n_par + p.digests[d].param_off;
            uint64_t x;
            memcpy(&x, host_in + in_off[B_PARAMS] + word * 8U, 8U);
            x ^= 1ULL;
            memcpy(host_in + in_off[B_PARAMS] + word * 8U, &x, 8U);
            printf("CORRUPT: flipped bit 0 of parameter word %u of digest %u (shape %u) in pool %u; that pool has to differ from the dump\n",
                   p.digests[d].param_off, d, p.digests[d].shape, bad_pool);
        }
    }

    /* ---- device ---- */
    Gpu g = { 0 };
    gpu_open(&g);
    Buf dev[B_COUNT];
    for (int b = 0; b < B_COUNT; b++)
        dev[b] = buf_new(&g, dev_size[b], VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                         VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT, 0);
    Buf up = buf_new(&g, up_size, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 1);
    Buf down = buf_new(&g, down_size, VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                       VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT | VK_MEMORY_PROPERTY_HOST_CACHED_BIT, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 1);

    VkDescriptorSetLayoutBinding lb[B_COUNT];
    for (uint32_t b = 0U; b < B_COUNT; b++) lb[b] = (VkDescriptorSetLayoutBinding){ .binding = b, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 1U, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT };
    const VkDescriptorSetLayoutCreateInfo dli = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = B_COUNT, .pBindings = lb };
    VkDescriptorSetLayout dsl;
    VK(vkCreateDescriptorSetLayout(g.dev, &dli, NULL, &dsl));
    const VkPushConstantRange pcr = { .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT, .offset = 0U, .size = 16U };
    const VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1U, .pSetLayouts = &dsl, .pushConstantRangeCount = 1U, .pPushConstantRanges = &pcr };
    VkPipelineLayout layout;
    VK(vkCreatePipelineLayout(g.dev, &pli, NULL, &layout));
    const VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = B_COUNT };
    const VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 1U, .poolSizeCount = 1U, .pPoolSizes = &dps };
    VkDescriptorPool dpool;
    VK(vkCreateDescriptorPool(g.dev, &dpi, NULL, &dpool));
    const VkDescriptorSetAllocateInfo dai = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = dpool, .descriptorSetCount = 1U, .pSetLayouts = &dsl };
    VkDescriptorSet set;
    VK(vkAllocateDescriptorSets(g.dev, &dai, &set));
    VkDescriptorBufferInfo dbi[B_COUNT];
    VkWriteDescriptorSet wr[B_COUNT];
    for (uint32_t b = 0U; b < B_COUNT; b++) {
        dbi[b] = (VkDescriptorBufferInfo){ .buffer = dev[b].buf, .offset = 0U, .range = VK_WHOLE_SIZE };
        wr[b] = (VkWriteDescriptorSet){ .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = set, .dstBinding = b, .descriptorCount = 1U, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &dbi[b] };
    }
    vkUpdateDescriptorSets(g.dev, B_COUNT, wr, 0U, NULL);

    const uint64_t pc0 = now_ns();
    const uint32_t spec[2] = { div_mode, (uint32_t)barrier };
    snprintf(path, sizeof path, "%s/fission_pre.spv", dir);
    const VkPipeline pipe_pre = pipeline_new(&g, layout, path, 0, NULL, 0U);
    snprintf(path, sizeof path, "%s/fission_reduce%s.spv", dir, r_gen ? "_gen" : r_wave ? "_wave" : "");
    const VkPipeline pipe_reduce = pipeline_new(&g, layout, path, 1, spec, 2U);
    snprintf(path, sizeof path, "%s/fission_post.spv", dir);
    const VkPipeline pipe_post = pipeline_new(&g, layout, path, 0, NULL, 0U);
    const double pipeline_ms = (double)(now_ns() - pc0) / 1e6;

    enum { TS_BEGIN, TS_UPLOADED, TS_PRE, TS_REDUCE, TS_POST, TS_READBACK, TS_COUNT };
    const VkQueryPoolCreateInfo qpi = { .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = TS_COUNT };
    VkQueryPool qpool;
    VK(vkCreateQueryPool(g.dev, &qpi, NULL, &qpool));
    const VkCommandPoolCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = g.family };
    VkCommandPool cpool;
    VK(vkCreateCommandPool(g.dev, &cpi, NULL, &cpool));
    const VkCommandBufferAllocateInfo cai = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1U };
    VkCommandBuffer cb;
    VK(vkAllocateCommandBuffers(g.dev, &cai, &cb));
    const VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
    VkFence fence;
    VK(vkCreateFence(g.dev, &fci, NULL, &fence));

    /* ---- the one command buffer of a batch ---- */
    const uint32_t ctl[4] = { n_pools, (uint32_t)p.n_shapes, n_dig, n_tx };
    const VkCommandBufferBeginInfo cbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
    #define STAGE_BARRIER(src_stage, src_access, dst_stage, dst_access) do { \
        const VkMemoryBarrier mb_ = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = (src_access), .dstAccessMask = (dst_access) }; \
        vkCmdPipelineBarrier(cb, (src_stage), (dst_stage), 0U, 1U, &mb_, 0U, NULL, 0U, NULL); } while (0)
    VK(vkBeginCommandBuffer(cb, &cbi));
    vkCmdResetQueryPool(cb, qpool, 0U, TS_COUNT);
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_BEGIN);
    for (int b = 0; b < B_COUNT; b++) if (in_size[b]) {
        const VkBufferCopy bc = { .srcOffset = in_off[b], .dstOffset = 0U, .size = in_size[b] };
        vkCmdCopyBuffer(cb, up.buf, dev[b].buf, 1U, &bc);
    }
    /* every output starts from a known value in every batch, so nothing of an earlier batch can pass for this one's */
    vkCmdFillBuffer(cb, dev[B_RECS].buf, 0U, VK_WHOLE_SIZE, 0U);
    vkCmdFillBuffer(cb, dev[B_TAKEN].buf, 0U, VK_WHOLE_SIZE, FX_UNSET);
    vkCmdFillBuffer(cb, dev[B_OUTW].buf, 0U, VK_WHOLE_SIZE, 0U);
    vkCmdFillBuffer(cb, dev[B_STATUS].buf, 0U, VK_WHOLE_SIZE, 0U);
    vkCmdFillBuffer(cb, dev[B_RESULTS].buf, 0U, VK_WHOLE_SIZE, 0U);
    vkCmdFillBuffer(cb, dev[B_COUNTS].buf, 0U, VK_WHOLE_SIZE, 0U);
    STAGE_BARRIER(VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_UPLOADED);
    vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0U, 1U, &set, 0U, NULL);
    vkCmdPushConstants(cb, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0U, 16U, ctl);
    vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_pre);
    vkCmdDispatch(cb, (n_dig + 63U) / 64U, n_pools, 1U);
    STAGE_BARRIER(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_WRITE_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_PRE);
    vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_reduce);
    vkCmdDispatch(cb, n_pools, 1U, 1U);
    STAGE_BARRIER(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_WRITE_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_REDUCE);
    vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_post);
    vkCmdDispatch(cb, (n_tx + 63U) / 64U, n_pools, 1U);
    STAGE_BARRIER(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_WRITE_BIT, VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_READ_BIT);
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_POST);
    for (int b = 0; b < B_COUNT; b++) if (out_size[b]) {
        const VkBufferCopy bc = { .srcOffset = 0U, .dstOffset = out_off_[b], .size = out_size[b] };
        vkCmdCopyBuffer(cb, dev[b].buf, down.buf, 1U, &bc);
    }
    vkCmdWriteTimestamp(cb, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, TS_READBACK);
    VK(vkEndCommandBuffer(cb));

    /* ---- what the post stage has to produce, from the dump alone ---- */
    uint32_t *want_res = (uint32_t *)calloc((size_t)n_tx * 4U + 4U, 4U), want_cnt[CNT_WORDS] = { 0 };
    uint64_t words_compared = 0U;
    for (uint32_t i = 0U; i < n_tx; i++) {
        uint32_t kind = 2U, hop = 0U, nw = 0U;
        uint64_t h = 0xcbf29ce484222325ULL;
        if (i < first_fallback) {
            uint32_t d = i;
            for (uint32_t k = 0U; k < FX_MAX_CHAIN && d < n_dig; k++) {
                if (d == p.taken[i]) {
                    hop = k;
                    const uint32_t s = p.digests[d].shape;
                    if (s == TRJITT_FISSION_NOOP) kind = 1U;
                    else if (s < p.n_shapes) { kind = 0U; nw = p.shapes[s].n_loads; }
                    break;
                }
                d = p.digests[d].next;
            }
            for (uint32_t k = 0U; k < nw; k++) h = (h ^ p.out_words[p.out_off[i] + k]) * 0x100000001b3ULL;
        }
        if (kind == 2U) { hop = 0U; nw = 0U; h = 0xcbf29ce484222325ULL; }
        want_res[4U * i] = hop | (kind << 8); want_res[4U * i + 1U] = nw; want_res[4U * i + 2U] = (uint32_t)h; want_res[4U * i + 3U] = (uint32_t)(h >> 32);
        want_cnt[kind == 0U ? hop : 3U + kind]++;
        want_cnt[6] += nw;
        words_compared += nw;
    }

    printf("device: %s (Vulkan %u.%u.%u, driver %u.%u.%u), timestamp period %.1f ns\n", g.props.deviceName,
           VK_API_VERSION_MAJOR(g.props.apiVersion), VK_API_VERSION_MINOR(g.props.apiVersion), VK_API_VERSION_PATCH(g.props.apiVersion),
           VK_API_VERSION_MAJOR(g.props.driverVersion), VK_API_VERSION_MINOR(g.props.driverVersion), VK_API_VERSION_PATCH(g.props.driverVersion),
           (double)g.props.limits.timestampPeriod);
    printf("problem: %u transactions, %u digests, %" PRIu64 " shapes (%u pass the tape checks, %u have a call), %" PRIu64 " shared bytes, %u output words (%" PRIu64 " read by the paths taken)\n",
           n_tx, n_dig, p.n_shapes, t.n_valid, t.n_call, p.arena_len, n_ow, words_compared);
    printf("batch: %u pool%s, %" PRIu64 " transactions; upload %.2f MiB, readback %.2f MiB\n", n_pools, n_pools == 1U ? "" : "s", (uint64_t)n_pools * n_tx,
           (double)up_size / 1048576.0, (double)down_size / 1048576.0);
    printf("reducer: %s, 128-bit division %s, %s; pipelines created in %.1f ms", reducer, div, barrier ? "barrier() after shared writes" : "no barrier()", pipeline_ms);
    if (r_gen) printf("; %u generated shape functions%s, glslangValidator %.1f ms", t.n_gen, gen_no_short ? " (constant divisors not specialized)" : "", gen_compile_ms);
    if (r_wave) printf("; wave schedule %.1f steps for %.1f operations per digest", (double)t.sched_steps_weighted / (double)n_dig, (double)t.ops_weighted / (double)n_dig);
    printf("\n");
    if (first_fallback < n_tx) printf("transaction %" PRIu64 " was executed in full by the engine: the reducer has to stop there\n", first_fallback);
    if (first_call < n_tx) printf("transaction %" PRIu64 " has a path with a call that has to be re-run: not reducible on the GPU, the reducer has to stop there\n", first_call);
    const uint64_t expect_done = first_fallback < first_call ? first_fallback : first_call;

    /* ---- batches ---- */
    double *ms[TS_COUNT + 1];
    for (int k = 0; k <= TS_COUNT; k++) ms[k] = (double *)calloc(reps, sizeof(double));
    uint64_t tot_taken = 0U, tot_out = 0U, tot_arena = 0U, tot_post = 0U, tot_stat = 0U, pools_bad = 0U, max_submits = 0U;
    const double period = (double)g.props.limits.timestampPeriod;
    for (uint32_t rep = 0U; rep < reps; rep++) {
        memset(host_out, 0xA5, down_size);
        const uint64_t submits0 = g.submits;
        const uint64_t w0 = now_ns();
        memcpy(up.map, host_in, up_size);
        const VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1U, .pCommandBuffers = &cb };
        VK(vkQueueSubmit(g.queue, 1U, &si, fence));
        g.submits++;
        VK(vkWaitForFences(g.dev, 1U, &fence, VK_TRUE, 120000000000ULL));
        memcpy(host_out, down.map, down_size);
        const uint64_t w1 = now_ns();
        VK(vkResetFences(g.dev, 1U, &fence));
        uint64_t ts[TS_COUNT];
        VK(vkGetQueryPoolResults(g.dev, qpool, 0U, TS_COUNT, sizeof ts, ts, 8U, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
        for (int k = 1; k < TS_COUNT; k++) ms[k][rep] = (double)(ts[k] - ts[k - 1]) * period / 1e6;
        ms[0][rep] = (double)(ts[TS_READBACK] - ts[TS_BEGIN]) * period / 1e6;
        ms[TS_COUNT][rep] = (double)(w1 - w0) / 1e6;
        const uint64_t submits = g.submits - submits0;
        if (submits > max_submits) max_submits = submits;

        /* compare every pool with the dump */
        uint64_t bad_taken = 0U, bad_out = 0U, bad_arena = 0U, bad_post = 0U, bad_stat = 0U, bad_pools = 0U;
        const uint32_t *o_taken = (const uint32_t *)(host_out + out_off_[B_TAKEN]), *o_stat = (const uint32_t *)(host_out + out_off_[B_STATUS]);
        const uint32_t *o_res = (const uint32_t *)(host_out + out_off_[B_RESULTS]), *o_cnt = (const uint32_t *)(host_out + out_off_[B_COUNTS]);
        const uint64_t *o_outw = (const uint64_t *)(host_out + out_off_[B_OUTW]);
        const uint8_t *o_arena = host_out + out_off_[B_ARENA];
        for (uint32_t q = 0U; q < n_pools; q++) {
            uint64_t b_taken = 0U, b_out = 0U, b_arena = 0U, b_post = 0U, b_stat = 0U;
            const uint32_t *st = o_stat + (size_t)q * PST_WORDS;
            if (st[PST_MAGIC] != 0xF155104EU) b_stat++;
            if (st[PST_SUBGROUP] != (LANES | (1U << 16))) b_stat++;
            if (st[PST_DONE] != expect_done) b_stat++;
            for (uint32_t i = 0U; i < n_tx; i++) {
                const uint32_t got = o_taken[(size_t)q * n_tx + i];
                if (i >= expect_done) { b_taken += (i == expect_done) ? (got != TRJITT_FISSION_FALLBACK) : (got != FX_UNSET); continue; }
                b_taken += (got != p.taken[i]);
                const uint32_t s = p.digests[p.taken[i]].shape;
                if (s >= p.n_shapes) continue;
                for (uint32_t k = 0U; k < p.shapes[s].n_loads; k++) b_out += (o_outw[(size_t)q * n_ow + p.out_off[i] + k] != p.out_words[p.out_off[i] + k]);
            }
            if (expect_done == n_tx) for (uint32_t k = 0U; k < p.arena_len; k++) b_arena += (o_arena[(size_t)q * arena_words * 4U + k] != p.arena_final[k]);
            if (expect_done == first_fallback) {
                for (uint32_t i = 0U; i < 4U * n_tx; i++) b_post += (o_res[(size_t)q * n_tx * 4U + i] != want_res[i]);
                for (uint32_t k = 0U; k < CNT_WORDS; k++) b_post += (o_cnt[(size_t)q * CNT_WORDS + k] != want_cnt[k]);
            }
            bad_taken += b_taken; bad_out += b_out; bad_arena += b_arena; bad_post += b_post; bad_stat += b_stat;
            if (b_taken | b_out | b_arena | b_post | b_stat) {
                bad_pools++;
                if (bad_pools <= 4U && !quiet)
                    printf("  pool %u differs: paths %" PRIu64 ", shared words read %" PRIu64 ", final shared bytes %" PRIu64 ", post records %" PRIu64 ", status %" PRIu64
                           " (reduced %u of %u, stop %u, detail 0x%x, subgroup %u x %u)\n", q, b_taken, b_out, b_arena, b_post, b_stat,
                           st[PST_DONE], n_tx, st[PST_STOP], st[PST_DETAIL], st[PST_SUBGROUP] & 0xffffU, st[PST_SUBGROUP] >> 16);
            }
        }
        tot_taken += bad_taken; tot_out += bad_out; tot_arena += bad_arena; tot_post += bad_post; tot_stat += bad_stat; pools_bad += bad_pools;
        if (!quiet)
            printf("batch %u: vkQueueSubmit calls %" PRIu64 "; GPU upload %.3f pre %.3f reduce %.3f post %.3f readback %.3f ms; host to host %.3f ms; "
                   "differences: paths %" PRIu64 ", shared words read %" PRIu64 ", final shared bytes %" PRIu64 ", post records %" PRIu64 ", pool status %" PRIu64 " (%" PRIu64 " of %u pools differ)\n",
                   rep, submits, ms[TS_UPLOADED][rep], ms[TS_PRE][rep], ms[TS_REDUCE][rep], ms[TS_POST][rep], ms[TS_READBACK][rep], ms[TS_COUNT][rep],
                   bad_taken, bad_out, bad_arena, bad_post, bad_stat, bad_pools, n_pools);
        if (rep == 0U) {
            const uint32_t *c = o_cnt, *st = o_stat;
            printf("pool 0 after the post stage: path 0 held for %u, path 1 for %u, path 2 for %u, path 3 for %u, no-op %u, not reduced %u; %u output words; "
                   "the reducer evaluated %u tapes, %u did not hold\n", c[0], c[1], c[2], c[3], c[4], c[5], c[6], st[PST_EVALS], st[PST_MISSES]);
        }
    }

    const uint64_t total_tx = (uint64_t)n_pools * expect_done;
    const Stat s_up = stat_of(ms[TS_UPLOADED], reps), s_pre = stat_of(ms[TS_PRE], reps), s_red = stat_of(ms[TS_REDUCE], reps), s_post = stat_of(ms[TS_POST], reps),
               s_rb = stat_of(ms[TS_READBACK], reps), s_gpu = stat_of(ms[0], reps), s_wall = stat_of(ms[TS_COUNT], reps);
    const int clean = (tot_taken | tot_out | tot_arena | tot_post | tot_stat) == 0U;
    printf("over %u batches (median [min .. max], ms): GPU upload %.3f [%.3f .. %.3f], pre %.3f [%.3f .. %.3f], reduce %.3f [%.3f .. %.3f], post %.3f [%.3f .. %.3f], "
           "readback %.3f [%.3f .. %.3f], GPU total %.3f [%.3f .. %.3f]; host to host %.3f [%.3f .. %.3f]\n", reps,
           s_up.med, s_up.min, s_up.max, s_pre.med, s_pre.min, s_pre.max, s_red.med, s_red.min, s_red.max, s_post.med, s_post.min, s_post.max,
           s_rb.med, s_rb.min, s_rb.max, s_gpu.med, s_gpu.min, s_gpu.max, s_wall.med, s_wall.min, s_wall.max);
    printf("differences over all batches and pools: paths %" PRIu64 ", shared words read %" PRIu64 ", final shared bytes %" PRIu64 ", post records %" PRIu64
           ", pool status %" PRIu64 "; vkQueueSubmit calls per batch: %" PRIu64 "\n", tot_taken, tot_out, tot_arena, tot_post, tot_stat, max_submits);
    if (clean)
        printf("RESULT dump=%s reducer=%s%s div=%s barrier=%d pools=%u tx=%" PRIu64 " reps=%u submits_per_batch=%" PRIu64 " differences=0 "
               "upload_ms=%.3f pre_ms=%.3f reduce_ms=%.3f reduce_min_ms=%.3f reduce_max_ms=%.3f post_ms=%.3f readback_ms=%.3f gpu_ms=%.3f "
               "wall_ms=%.3f wall_min_ms=%.3f wall_max_ms=%.3f reduce_us_per_tx_per_pool=%.3f tx_per_s_reduce=%.0f tx_per_s_wall=%.0f\n",
               basename((char *)dump), reducer, gen_no_short ? "+no-short" : "", div, barrier, n_pools, total_tx, reps, max_submits, s_up.med, s_pre.med, s_red.med, s_red.min, s_red.max, s_post.med, s_rb.med, s_gpu.med,
               s_wall.med, s_wall.min, s_wall.max, expect_done ? s_red.med * 1e3 / (double)expect_done : 0.0,
               s_red.med > 0.0 ? (double)total_tx * 1e3 / s_red.med : 0.0, s_wall.med > 0.0 ? (double)total_tx * 1e3 / s_wall.med : 0.0);
    const int complete = (expect_done == n_tx);
    printf("%s\n", !clean ? "FAIL" : complete ? "PASS" : "PARTIAL");
    if (corrupt) printf("CORRUPT: %s\n", (!clean && pools_bad == reps) ? "the comparison reported differences, in one pool of each batch" : "UNEXPECTED: the corrupted batch did not differ in exactly one pool");
    return (clean && complete) ? 0 : 1;
}
