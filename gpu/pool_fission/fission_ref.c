/* fission_ref DUMP [REPS]
 *
 * Phase 2 of sim/pool_fission.h on a reduce problem written by tests/pool_fission_conformance.c
 * (FISSION_DUMP): a second, self-contained implementation of the tape semantics, with no part of
 * the engine linked in. It reduces the digests in order on the recorded initial shared bytes and
 * compares what it gets (which path held for each transaction, the shared words each read, the
 * final shared bytes) with what the engine recorded. Transactions the engine executed in full
 * cannot be reduced from a tape; a dump that has any is reduced up to the first of them.
 *
 * The file layout is described in README.md beside this file.
 */
#define _POSIX_C_SOURCE 200809L
#include "../../sim/pool_fission.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct Shape {
    uint32_t n_params, n_consts, n_ops, n_values, n_loads, n_guards, n_stores, n_calls, klass, members;
    const uint64_t *consts;
    const TrjittFissionOp *ops;
    uint64_t *v;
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
    const uint8_t *at = buf + 56U;
    #define TAKE(ptr, type, bytes) do { (ptr) = (const type *)at; at += ((size_t)(bytes) + 7U) & ~(size_t)7U; } while (0)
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
        memcpy(sh, at, 40U);
        at += 48U;
        TAKE(sh->consts, uint64_t, (size_t)sh->n_consts * 8U);
        TAKE(sh->ops, TrjittFissionOp, (size_t)sh->n_ops * sizeof(TrjittFissionOp));
        sh->v = (uint64_t *)calloc((size_t)sh->n_values + 8U, 8U);
        if (sh->n_values) memcpy(sh->v + sh->n_params, sh->consts, (size_t)sh->n_consts * 8U);
    }
    #undef TAKE
    return (at <= buf + len) ? 0 : -1;
}

/* One operation on two 64-bit values, as sim/pool_fission.h defines them. */
static uint64_t op2(uint8_t op, uint64_t a, uint64_t b) {
    switch (op) {
        case TRJITT_FX_ADD:    return a + b;
        case TRJITT_FX_SUB:    return a - b;
        case TRJITT_FX_MUL:    return a * b;
        case TRJITT_FX_DIV:    return b ? a / b : 0ULL;
        case TRJITT_FX_MOD:    return b ? a % b : 0ULL;
        case TRJITT_FX_SDIV:   return (b == 0ULL || (a == 0x8000000000000000ULL && b == UINT64_MAX)) ? 0ULL : (uint64_t)((int64_t)a / (int64_t)b);
        case TRJITT_FX_SMOD:   return (b == 0ULL || (a == 0x8000000000000000ULL && b == UINT64_MAX)) ? 0ULL : (uint64_t)((int64_t)a % (int64_t)b);
        case TRJITT_FX_OR:     return a | b;
        case TRJITT_FX_AND:    return a & b;
        case TRJITT_FX_XOR:    return a ^ b;
        case TRJITT_FX_SHL:    return a << (b & 63ULL);
        case TRJITT_FX_SHR:    return a >> (b & 63ULL);
        case TRJITT_FX_SAR:    return (uint64_t)((int64_t)a >> (b & 63ULL));
        case TRJITT_FX_UMULH:  return (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64);
        case TRJITT_FX_SMULH:  return (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64);
        case TRJITT_FX_SHL32:  return (uint64_t)((uint32_t)a << ((uint32_t)b & 31U));
        case TRJITT_FX_SHR32:  return (uint64_t)((uint32_t)a >> ((uint32_t)b & 31U));
        case TRJITT_FX_SAR32:  return (uint64_t)(uint32_t)((int32_t)(uint32_t)a >> ((uint32_t)b & 31U));
        case TRJITT_FX_DIV32:  return (uint32_t)b ? (uint64_t)((uint32_t)a / (uint32_t)b) : 0ULL;
        case TRJITT_FX_MOD32:  return (uint32_t)b ? (uint64_t)((uint32_t)a % (uint32_t)b) : 0ULL;
        case TRJITT_FX_SDIV32: return ((uint32_t)b == 0U || ((uint32_t)a == 0x80000000U && (uint32_t)b == UINT32_MAX)) ? 0ULL
                                      : (uint64_t)(uint32_t)((int32_t)(uint32_t)a / (int32_t)(uint32_t)b);
        case TRJITT_FX_SMOD32: return ((uint32_t)b == 0U || ((uint32_t)a == 0x80000000U && (uint32_t)b == UINT32_MAX)) ? 0ULL
                                      : (uint64_t)(uint32_t)((int32_t)(uint32_t)a % (int32_t)(uint32_t)b);
        case TRJITT_FX_EQ:     return a == b;
        case TRJITT_FX_NE:     return a != b;
        case TRJITT_FX_LTU:    return a < b;
        case TRJITT_FX_LEU:    return a <= b;
        case TRJITT_FX_LTS:    return (int64_t)a < (int64_t)b;
        case TRJITT_FX_LES:    return (int64_t)a <= (int64_t)b;
        case TRJITT_FX_SET:    return (a & b) != 0ULL;
        case TRJITT_FX_NEG:    return 0ULL - a;
        case TRJITT_FX_ZEXT32: return (uint64_t)(uint32_t)a;
        case TRJITT_FX_SEXT32: return (uint64_t)(int64_t)(int32_t)(uint32_t)a;
        case TRJITT_FX_BSWAP16:return (uint64_t)__builtin_bswap16((uint16_t)a);
        case TRJITT_FX_BSWAP32:return (uint64_t)__builtin_bswap32((uint32_t)a);
        case TRJITT_FX_BSWAP64:return __builtin_bswap64(a);
        case TRJITT_FX_CMP8:
            for (int k = 0; k < 64; k += 8) {
                const int64_t d = (int64_t)((a >> k) & 0xFFULL) - (int64_t)((b >> k) & 0xFFULL);
                if (d) return (uint64_t)d;
            }
            return 0ULL;
        default:               return 0ULL;
    }
}

/* A shape's tape with parameters `par` on `arena`: 1 with its stores applied when every guard
 * holds, 0 with the arena untouched when one does not, -1 when the tape has an operation this
 * program cannot evaluate (a call that has to be re-run in the virtual machine). */
static int eval(const Shape *s, const uint64_t *par, uint8_t *arena, uint64_t *out) {
    uint64_t *const v = s->v, *const r = v + s->n_params + s->n_consts;
    struct { uint32_t at, w; uint64_t val; } st[64];
    uint32_t n_st = 0U;
    __uint128_t acca = 0, accb = 0;
    for (uint32_t k = 0U; k < s->n_params; k++) v[k] = par[k];
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        const TrjittFissionOp *o = &s->ops[i];
        switch (o->op) {
            case TRJITT_FX_LOAD: { uint64_t x = 0ULL; memcpy(&x, arena + o->imm, o->aux); r[i] = x; out[o->d] = x; break; }
            case TRJITT_FX_GUARD: if ((v[o->a] != 0ULL) != (o->aux != 0U)) return 0; break;
            case TRJITT_FX_STORE: st[n_st].at = o->imm; st[n_st].w = o->aux; st[n_st].val = v[o->a]; n_st++; break;
            case TRJITT_FX_UDIVMOD128: {
                const __uint128_t a = ((__uint128_t)v[o->b] << 64) | v[o->a], d = ((__uint128_t)v[o->d] << 64) | v[o->c];
                if (d == 0) return 0;
                const __uint128_t q = a / d, m = a % d;
                r[i] = (uint64_t)q; r[i + 1U] = (uint64_t)(q >> 64); r[i + 2U] = (uint64_t)m; r[i + 3U] = (uint64_t)(m >> 64);
                break;
            }
            case TRJITT_FX_PART: case TRJITT_FX_NOP: break;
            case TRJITT_FX_ACCZ: acca = 0; accb = 0; break;
            case TRJITT_FX_ACCA: acca += v[o->a]; break;
            case TRJITT_FX_ACCB: accb += v[o->a]; break;
            case TRJITT_FX_ACCEQ: r[i] = (acca == accb); break;
            case TRJITT_FX_CALLF: case TRJITT_FX_CALLOUT: case TRJITT_FX_ROLOAD: return -1;
            default: r[i] = op2(o->op, v[o->a], (o->op >= TRJITT_FX_NEG && o->op != TRJITT_FX_CMP8) ? 0ULL : v[o->b]); break;
        }
    }
    for (uint32_t k = 0U; k < n_st; k++) memcpy(arena + st[k].at, &st[k].val, st[k].w);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: fission_ref DUMP [REPS]\n"); return 2; }
    Problem p;
    if (load(argv[1], &p) != 0) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
    const uint32_t reps = (argc > 2) ? (uint32_t)strtoul(argv[2], NULL, 10) : 1U;
    uint8_t *arena = (uint8_t *)malloc(p.arena_len + 8U);
    uint32_t *taken = (uint32_t *)malloc((p.n_tx + 1U) * 4U);
    uint64_t *out = (uint64_t *)calloc(p.n_out_words + TRJITT_FISSION_MAX_LOADS + 1U, 8U);
    uint64_t done = 0U, unsupported = 0U, best = UINT64_MAX, ops = 0U;
    for (uint32_t rep = 0U; rep < reps; rep++) {
        memcpy(arena, p.arena0, p.arena_len);
        ops = 0U;
        const uint64_t t0 = now_ns();
        for (done = 0U; done < p.n_tx; done++) {
            if (p.taken[done] == TRJITT_FISSION_FALLBACK) break;        /* the engine executed it in full */
            uint32_t d = (uint32_t)done, held = TRJITT_FISSION_FALLBACK;
            while (d != TRJITT_FISSION_NONE) {
                const TrjittPoolDigest *dg = &p.digests[d];
                if (dg->shape == TRJITT_FISSION_FALLBACK) break;
                if (dg->shape == TRJITT_FISSION_NOOP) { held = d; break; }
                const int rc = eval(&p.shapes[dg->shape], p.params + dg->param_off, arena, out + p.out_off[done]);
                if (rc < 0) { unsupported++; break; }
                ops += p.shapes[dg->shape].n_ops;
                if (rc) { held = d; break; }
                d = dg->next;
            }
            taken[done] = held;
            if (held == TRJITT_FISSION_FALLBACK) break;
        }
        const uint64_t t = now_ns() - t0;
        if (t < best) best = t;
    }
    uint64_t bad_taken = 0U, bad_out = 0U, bad_arena = 0U;
    for (uint64_t i = 0U; i < done; i++) {
        bad_taken += (taken[i] != p.taken[i]);
        const uint32_t sh = p.digests[taken[i]].shape;
        if (sh == TRJITT_FISSION_NOOP) continue;
        for (uint32_t k = 0U; k < p.shapes[sh].n_loads; k++) bad_out += (out[p.out_off[i] + k] != p.out_words[p.out_off[i] + k]);
    }
    if (done == p.n_tx) for (uint64_t k = 0U; k < p.arena_len; k++) bad_arena += (arena[k] != p.arena_final[k]);
    printf("%" PRIu64 " transactions, %" PRIu64 " digests, %" PRIu64 " shapes, %" PRIu64 " shared bytes\n", p.n_tx, p.n_digests, p.n_shapes, p.arena_len);
    printf("reduced %" PRIu64 " in %.3f ms (%.1f ns each, %.0f per second, %.1f operations each)%s\n", done, (double)best / 1e6,
           done ? (double)best / (double)done : 0.0, done ? (double)done * 1e9 / (double)best : 0.0, done ? (double)ops / (double)done : 0.0,
           done < p.n_tx ? (unsupported ? "; stopped at a tape with a call to re-run" : "; stopped at a transaction the engine executed in full") : "");
    printf("paths that differ from the engine's: %" PRIu64 "; shared words read that differ: %" PRIu64 "; final shared bytes that differ: %" PRIu64 "%s\n",
           bad_taken, bad_out, bad_arena, done == p.n_tx ? "" : " (final bytes not compared: not all transactions were reduced)");
    const int ok = (bad_taken == 0U && bad_out == 0U && bad_arena == 0U && done == p.n_tx);
    printf("%s\n", ok ? "PASS" : (done < p.n_tx && bad_taken == 0U && bad_out == 0U) ? "PARTIAL" : "FAIL");
    return ok ? 0 : 1;
}
