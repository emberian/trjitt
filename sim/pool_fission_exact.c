/* SPDX-License-Identifier: Apache-2.0 */
/*
 * pool_fission_exact.c
 * How many instructions a program's 128-bit division takes, from its operands.
 *
 * The certifier (`trjitt_certify_intrinsic_cost`) proves of a function that it divides, and gives the count of
 * its instructions as an expression of the operands, in words (`decode` in `Trjitt/Decompile/Udiv128Code.lean`).
 * `replay_intrinsic` there says that quotient, remainder and this count are what re-running the callee
 * gives, so a call site needs no re-run. This file reads the words, evaluates them, and makes native code of
 * them (`fx_jit_exact`).
 */
#include "pool_fission_internal.h"

#include <stdlib.h>
#include <string.h>

#define EX_EITHER 2

/* Reads a sum from `at` on: where it ends, or 0. */
static uint32_t ex_bits(const FxExact *x, uint32_t at, uint32_t depth) {
    while (at && at < x->n_code && depth < 64U) {
        const uint64_t w = x->code[at];
        if ((w & 15U) == 0U) return at + 1U;
        if ((w & 15U) != 1U || EX_AT(w, 4) >= x->n_terms) return 0U;
        at = ex_bits(x, at + 1U, depth + 1U);
        if (at) at = ex_bits(x, at, depth + 1U);
    }
    return 0U;
}
static int ex_roles_ok(const FxExact *x, uint64_t w) {
    for (uint32_t i = 0U; i < 5U; i++) if (EX_AT(w, 4U + 12U * i) >= x->n_terms) return 0;
    return 1;
}
/* Where a way ends, or 0. `loop`: 0 outside a loop, 1 in one, EX_EITHER for words that were read before. */
static uint32_t ex_way(const FxExact *x, uint32_t at, uint32_t depth, int loop) {
    if (!at || at >= x->n_code || depth > 64U) return 0U;
    const uint64_t w = x->code[at];
    switch (w & 15U) {
        case 2U: return at + 1U;
        case 3U: return loop && ex_roles_ok(x, w) ? at + 1U : 0U;
        case 4U:
            if (EX_AT(w, 4) >= x->n_terms) return 0U;
            at = ex_way(x, ex_bits(x, at + 1U, 0U), depth + 1U, loop);
            return at ? ex_way(x, ex_bits(x, at, 0U), depth + 1U, loop) : 0U;
        case 5U: return loop != 1 && ex_roles_ok(x, w) && at + 2U < x->n_code ? ex_way(x, ex_bits(x, at + 2U, 0U), depth + 1U, 1) : 0U;
        default: return 0U;
    }
}
uint32_t fx_exact_bits_end(const FxExact *x, uint32_t at) { return ex_bits(x, at, 0U); }
uint32_t fx_exact_way_end(const FxExact *x, uint32_t at) { return ex_way(x, at, 0U, EX_EITHER); }

FxExact *fx_exact_new(const uint64_t *w, uint32_t n) {
    if (n < 4U || w[0] == 0ULL || w[0] > 4096ULL || 2ULL * w[0] + 4ULL > n) return NULL;
    FxExact *x = (FxExact *)calloc(1U, sizeof(*x) + (size_t)w[0] * sizeof(FxExTerm) + (size_t)n * 8U);
    if (!x) return NULL;
    x->n_terms = (uint32_t)w[0];
    x->t = (FxExTerm *)(x + 1);
    uint64_t *code = (uint64_t *)(x->t + x->n_terms);
    x->n_code = n - 1U - 2U * x->n_terms;
    memcpy(code, w + 1U + 2U * x->n_terms, (size_t)x->n_code * 8U);
    x->code = code;
    for (uint32_t i = 0U; i < x->n_terms; i++) {
        FxExTerm *t = &x->t[i];
        const uint64_t a = w[1U + 2U * i];
        t->tag = (uint8_t)a; t->k = w[2U + 2U * i];
        t->fn = (uint8_t)(a >> 8);
        const uint32_t kids = (t->tag == EX_APP) ? 4U : (t->tag == EX_ADD) ? 2U : 0U;
        for (uint32_t j = 0U; j < kids; j++) {
            t->a[j] = (uint16_t)EX_AT(a, 16U + 12U * j);
            if (t->a[j] >= i) { free(x); return NULL; }
            t->inner |= x->t[t->a[j]].inner;
        }
        /* the operands are the variables 2 to 5, a loop's own 6 to 10; the functions are those that these divisions leave in a cost */
        if (t->tag > EX_ADD || (t->tag == EX_VAR && (t->fn < 2U || t->fn > 10U)) ||
            (t->tag == EX_APP && !((1U << (t->fn & 31U)) & EX_KNOWN))) { free(x); return NULL; }
        if (t->tag == EX_VAR && t->fn >= 6U) t->inner = 1U;
    }
    const uint32_t e = ex_way(x, ex_bits(x, 1U, 0U), 0U, 0);
    if (e != x->n_code) { free(x); return NULL; }
    return x;
}
void fx_exact_free(FxExact *x) { free(x); }

/* ---- evaluation ------------------------------------------------------------------------------------------ */

/* `Fn.eval`: `s` is the third operand of the shifts that take two words, the second of the others. */
static uint64_t ex_op(uint8_t fn, uint64_t a, uint64_t b, uint64_t s) {
    switch (fn) {
        case EXF_LOW32: return (uint32_t)a;
        case EXF_CLZ:   return a ? (uint64_t)__builtin_clzll(a) : 64ULL;
        case EXF_MUL:   return a * b;
        case EXF_MULHI: return (uint64_t)(((__uint128_t)a * b) >> 64);
        case EXF_DIVU:  return b ? a / b : 0ULL;
        case EXF_OR:    return a | b;
        case EXF_AND:   return a & b;
        case EXF_XOR:   return a ^ b;
        case EXF_SHL:   return a << (b & 63U);
        case EXF_SHR:   return a >> (b & 63U);
        case EXF_LTU:   return a < b;
        case EXF_EQZ:   return a == 0ULL;
        case EXF_SHLLO: return (s & 64U) ? 0ULL : a << (s & 63U);
        case EXF_SHRHI: return (s & 64U) ? 0ULL : a >> (s & 63U);
        case EXF_SHLHI: return (s & 64U) ? a << (s & 63U) : s == 0ULL ? b : (b << (s & 63U)) | (a >> ((0ULL - s) & 63U));
        case EXF_SHRLO: return (s & 64U) ? b >> (s & 63U) : s == 0ULL ? a : (a >> (s & 63U)) | (b << ((0ULL - s) & 63U));
        default: return 0ULL;
    }
}

typedef struct ExRun {
    const FxExact *x;
    uint64_t  var[11];
    uint64_t *val;
    uint8_t  *has;
} ExRun;

static uint64_t ex_val(ExRun *r, uint32_t i) {
    if (r->has[i]) return r->val[i];
    const FxExTerm *t = &r->x->t[i];
    uint64_t v = 0ULL;
    if (t->tag == EX_K) v = t->k;
    else if (t->tag == EX_VAR) v = r->var[t->fn];
    else if (t->tag == EX_ADD) v = t->k * ex_val(r, t->a[0]) + ex_val(r, t->a[1]);
    else {
        const uint64_t a = ex_val(r, t->a[0]), b = ex_val(r, t->a[1]), s = (t->fn == EXF_SHLHI || t->fn == EXF_SHRLO) ? ex_val(r, t->a[2]) : b;
        v = ex_op(t->fn, a, b, s);
    }
    r->val[i] = v; r->has[i] = 1U;
    return v;
}
static uint64_t ex_sum(ExRun *r, uint32_t at) {
    uint64_t n = 0ULL;
    for (;;) {
        const uint64_t w = r->x->code[at];
        if ((w & 15U) == 0U) return n;
        const uint32_t b = ex_bits(r->x, at + 1U, 0U);
        n += ex_val(r, EX_AT(w, 4)) ? EX_KA(w) + ex_sum(r, at + 1U) : EX_KB(w) + ex_sum(r, b);
        at = ex_bits(r->x, b, 0U);
    }
}
uint64_t fx_exact_steps(const FxExact *x, const uint64_t v[4]) {
    uint64_t val[4096];
    uint8_t has[4096];
    ExRun r = { .x = x, .val = val, .has = has };
    memset(has, 0, x->n_terms);
    memcpy(&r.var[2], v, 32U);
    uint64_t n = x->code[0] + ex_sum(&r, 1U);
    uint32_t at = ex_bits(x, 1U, 0U), head = 0U;
    for (uint32_t passes = 0U; passes < 4U;) {
        const uint64_t w = x->code[at];
        switch (w & 15U) {
            case 4U: {
                const uint32_t a = ex_bits(x, at + 1U, 0U);
                if (ex_val(&r, EX_AT(w, 4))) { n += EX_KA(w) + ex_sum(&r, at + 1U); at = a; }
                else { const uint32_t b = ex_way(x, a, 0U, EX_EITHER); n += EX_KB(w) + ex_sum(&r, b); at = ex_bits(x, b, 0U); }
                break;
            }
            case 5U: case 3U: {
                uint64_t role[5];
                for (uint32_t i = 0U; i < 5U; i++) role[i] = ex_val(&r, EX_AT(w, 4U + 12U * i));
                memcpy(&r.var[6], role, sizeof(role));
                for (uint32_t i = 0U; i < x->n_terms; i++) if (x->t[i].inner) has[i] = 0U;
                if ((w & 15U) == 5U) head = at + 1U;
                passes++;
                n += x->code[head] + ex_sum(&r, head + 1U);
                at = ex_bits(x, head + 1U, 0U);
                break;
            }
            default: return n;
        }
    }
    return 0ULL;    /* more passes than there can be */
}

/* ---- native code -------------------------------------------------------------------------------------------
 *
 * One function per call site: quotient and remainder by the machine's own division, and the count. The
 * cost is a tree of ways, so a value has one state at any place of the code: it is in a register, in memory, or not yet
 * computed. A fork writes one side after the other from the same state; a loop's head has every value it needs
 * in memory. What only adds to the count is added without a branch. Where a fork has found an operand to be zero, that is
 * folded into everything after it. */
#if defined(__x86_64__)
#include "pool_fission_asm.h"

#include <cpuid.h>

#define EG_TERMS 512U
#define EG_WORDS (EG_TERMS / 64U)
#define EG_COUNT RSI
static const uint8_t EG_POOL[10] = { R8, R9, R10, R11, RBX, RBP, R12, R13, R14, R15 };   /* rax, rcx, rdx: scratch */
#define EG_REGS 10U
#define EG_ENDS 256U

typedef struct EgSet { uint64_t w[EG_WORDS]; } EgSet;
typedef struct EgState {
    int8_t   reg[EG_TERMS];         /* or -1 */
    int16_t  slot[EG_TERMS];        /* or -1: where its value is in memory */
    int16_t  holds[16];             /* or -1 */
    uint32_t used[16], now;
    /* what the forks taken say of a term: it is a constant, or the same as one before it */
    uint16_t same[EG_TERMS];
    uint8_t  known[EG_TERMS];
    uint64_t k[EG_TERMS];
    EgSet    short_count;       /* shift counts that were found to be less than 128 */
    uint8_t  looped;            /* in a loop */
} EgState;
typedef struct Eg {
    FxAsm a;
    const FxExact *x;
    EgState s;
    uint32_t n_slots;
    size_t   bail[64]; uint32_t n_bail;
    size_t   head;
    uint32_t role_term[5];          /* the terms that are the loop's variables 6 to 10, or EG_TERMS */
    EgSet    head_need;
    int      bad;
} Eg;

static inline int  es_has(const EgSet *s, uint32_t i) { return (int)(s->w[i >> 6] >> (i & 63U)) & 1; }
static inline void es_add(EgSet *s, uint32_t i) { s->w[i >> 6] |= 1ULL << (i & 63U); }
static inline void es_or(EgSet *s, const EgSet *t) { for (uint32_t i = 0U; i < EG_WORDS; i++) s->w[i] |= t->w[i]; }
static inline uint32_t eg_kids(const FxExTerm *t) { return t->tag == EX_APP ? ((t->fn == EXF_SHLHI || t->fn == EXF_SHRLO) ? 3U : (t->fn == EXF_LOW32 || t->fn == EXF_CLZ || t->fn == EXF_EQZ) ? 1U : 2U) : t->tag == EX_ADD ? 2U : 0U; }

static void eg_fold(Eg *g) {
    EgState *s = &g->s;
    for (uint32_t i = 0U; i < g->x->n_terms; i++) {
        const FxExTerm *t = &g->x->t[i];
        if (s->known[i] || t->tag == EX_VAR) continue;
        const uint32_t n = eg_kids(t);
        uint32_t a[3] = { 0U, 0U, 0U };
        uint64_t v[3] = { 0ULL, 0ULL, 0ULL };
        uint32_t c = 0U;
        for (uint32_t j = 0U; j < n; j++) { a[j] = s->same[t->a[j]]; if (s->known[a[j]]) { c |= 1U << j; v[j] = s->k[a[j]]; } }
        #define ZERO(j) ((c >> (j) & 1U) && v[j] == 0ULL)
        if (t->tag == EX_ADD) {
            if (c == 3U) { s->known[i] = 1U; s->k[i] = t->k * v[0] + v[1]; }
            else if (ZERO(0)) s->same[i] = (uint16_t)a[1];
            continue;
        }
        if (c == (1U << n) - 1U) { s->known[i] = 1U; s->k[i] = ex_op(t->fn, v[0], v[1], n > 2U ? v[2] : v[1]); continue; }
        switch (t->fn) {
            case EXF_MUL: case EXF_MULHI: case EXF_AND: if (ZERO(0) || ZERO(1)) s->known[i] = 1U; break;     /* k[i] is 0 */
            case EXF_DIVU: case EXF_SHL: case EXF_SHR: case EXF_SHLLO: case EXF_SHRHI: if (ZERO(0)) s->known[i] = 1U; break;
            case EXF_SHLHI: case EXF_SHRLO: if (ZERO(0) && ZERO(1)) s->known[i] = 1U; break;
            case EXF_LTU: if (ZERO(1)) s->known[i] = 1U; break;
            case EXF_OR: case EXF_XOR: if (ZERO(0)) s->same[i] = (uint16_t)a[1]; else if (ZERO(1)) s->same[i] = (uint16_t)a[0]; break;
            default: break;
        }
        #undef ZERO
    }
}

/* A term and all it is still to be made of. */
static void eg_want(const Eg *g, EgSet *s, uint32_t i) {
    i = g->s.same[i];
    if (g->s.known[i] || es_has(s, i)) return;
    es_add(s, i);
    if (g->s.reg[i] >= 0 || g->s.slot[i] >= 0) return;      /* it is there: what it was made of is not wanted for it */
    const FxExTerm *t = &g->x->t[i];
    for (uint32_t j = 0U; j < eg_kids(t); j++) eg_want(g, s, t->a[j]);
}
static uint32_t eg_want_sum(const Eg *g, EgSet *s, uint32_t at) {
    while ((g->x->code[at] & 15U) == 1U) {
        const uint32_t c = g->s.same[EX_AT(g->x->code[at], 4)];
        const int both = !g->s.known[c], yes = both || g->s.k[c];
        eg_want(g, s, c);
        at = yes ? eg_want_sum(g, s, at + 1U) : fx_exact_bits_end(g->x, at + 1U);
        at = both || !yes ? eg_want_sum(g, s, at) : fx_exact_bits_end(g->x, at);
    }
    return at + 1U;
}
/* What the way at `at` needs. Of a loop's variables only those that decide something are carried around. */
static uint32_t eg_want_way(const Eg *g, EgSet *s, uint32_t at, uint32_t roles) {
    const uint64_t w = g->x->code[at];
    switch (w & 15U) {
        case 3U: for (uint32_t i = 0U; i < 5U; i++) if (roles >> i & 1U) eg_want(g, s, EX_AT(w, 4U + 12U * i)); return at + 1U;
        case 4U:
            eg_want(g, s, EX_AT(w, 4));
            if (g->s.known[g->s.same[EX_AT(w, 4)]]) {
                const int yes = g->s.k[g->s.same[EX_AT(w, 4)]] != 0ULL;
                const uint32_t b = fx_exact_way_end(g->x, fx_exact_bits_end(g->x, at + 1U)), end = fx_exact_way_end(g->x, fx_exact_bits_end(g->x, b));
                (void)eg_want_way(g, s, eg_want_sum(g, s, yes ? at + 1U : b), roles);
                return end;
            }
            at = eg_want_way(g, s, eg_want_sum(g, s, at + 1U), roles);
            return eg_want_way(g, s, eg_want_sum(g, s, at), roles);
        case 5U: {
            /* the loop's own values are made inside it; from outside come the roles' first values and what does not change in it */
            EgSet in = { { 0ULL } };
            uint32_t live = 0U, end = 0U;
            for (uint32_t before = 32U; before != live;) {
                before = live;
                end = eg_want_way(g, &in, eg_want_sum(g, &in, at + 2U), live);
                for (uint32_t i = 0U; i < g->x->n_terms; i++) if (es_has(&in, i) && g->x->t[i].tag == EX_VAR && g->x->t[i].fn >= 6U) live |= 1U << (g->x->t[i].fn - 6U);
            }
            for (uint32_t i = 0U; i < g->x->n_terms; i++) if (es_has(&in, i) && !g->x->t[i].inner) es_add(s, i);
            for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) eg_want(g, s, EX_AT(w, 4U + 12U * i));
            return end;
        }
        default: return at + 1U;
    }
}

static inline FxX eg_slot(int16_t s) { return x_mem(RSP, 8 * (int32_t)s); }
static int16_t eg_new_slot(Eg *g) { if (g->n_slots >= 1000U) { g->bad = 1; return 0; } return (int16_t)g->n_slots++; }
static void eg_drop(Eg *g, uint8_t r) { if (g->s.holds[r] >= 0) { g->s.reg[g->s.holds[r]] = -1; g->s.holds[r] = -1; } }
static void eg_bind(Eg *g, uint32_t v, uint8_t r) { g->s.holds[r] = (int16_t)v; g->s.reg[v] = (int8_t)r; g->s.used[r] = ++g->s.now; }

/* A register for a new value: not one of `pin`. What it held is stored if it is needed again. */
static uint8_t eg_take(Eg *g, const EgSet *need, uint32_t pin) {
    int best = -1;
    uint64_t cost = UINT64_MAX;
    for (uint32_t i = 0U; i < EG_REGS; i++) {
        const uint8_t r = EG_POOL[i];
        if (pin >> r & 1U) continue;
        const int16_t v = g->s.holds[r];
        const uint64_t c = (v < 0) ? 0ULL : !es_has(need, (uint32_t)v) ? 1ULL : (g->s.slot[v] >= 0 ? 0ULL : 1ULL << 40) + 2ULL + g->s.used[r];
        if (c < cost) { cost = c; best = r; }
    }
    if (best < 0) { g->bad = 1; return R8; }
    const int16_t v = g->s.holds[best];
    if (v >= 0 && es_has(need, (uint32_t)v) && g->s.slot[v] < 0) { g->s.slot[v] = eg_new_slot(g); a_store(&g->a, eg_slot(g->s.slot[v]), (uint8_t)best); }
    eg_drop(g, (uint8_t)best);
    return (uint8_t)best;
}
static void eg_make(Eg *g, uint32_t i, const EgSet *need);
/* The value as an operand; made if it is not there yet. */
static FxX eg_x(Eg *g, uint32_t i, const EgSet *need) {
    i = g->s.same[i];
    const FxExTerm *t = &g->x->t[i];
    if (g->s.known[i]) return x_imm(g->s.k[i]);
    if (g->s.reg[i] < 0 && g->s.slot[i] < 0 && !(t->tag == EX_VAR && t->fn < 6U)) eg_make(g, i, need);
    if (g->s.reg[i] >= 0) { g->s.used[g->s.reg[i]] = ++g->s.now; return x_reg((uint8_t)g->s.reg[i]); }
    if (g->s.slot[i] >= 0) return eg_slot(g->s.slot[i]);
    if (t->tag == EX_VAR) return x_mem(RDI, 8 * (int32_t)(t->fn - 1U));     /* r2 to r5 of the call */
    g->bad = 1;
    return x_imm(0ULL);
}
/* ... in a register. */
static uint8_t eg_r(Eg *g, uint32_t i, const EgSet *need, uint32_t pin) {
    const FxX x = eg_x(g, i, need);
    if (x.kind == X_REG) return x.r;
    const uint8_t r = eg_take(g, need, pin);
    a_mov(&g->a, r, x);
    if (x.kind == X_MEM) eg_bind(g, g->s.same[i], r); else g->s.used[r] = ++g->s.now;
    return r;
}
static inline uint32_t eg_pin(FxX x) { return x.kind == X_REG ? 1U << x.r : 0U; }
static void eg_bail_on(Eg *g, int cc) { if (g->n_bail < 64U) g->bail[g->n_bail++] = a_jcc(&g->a, cc); else g->bad = 1; }
/* The operands must be there before registers are chosen. */
static void eg_kids_first(Eg *g, const FxExTerm *t, const EgSet *need) { for (uint32_t j = 0U; j < eg_kids(t); j++) (void)eg_x(g, t->a[j], need); }

/* Compares for a condition term: the condition code that says it holds. Clobbers rax. */
static int eg_test(Eg *g, uint32_t i, const EgSet *need) {
    i = g->s.same[i];
    const FxExTerm *t = &g->x->t[i];
    FxAsm *a = &g->a;
    if (t->tag == EX_APP && t->fn == EXF_LTU) {
        eg_kids_first(g, t, need);
        const FxX x = eg_x(g, t->a[0], need), y = eg_x(g, t->a[1], need);
        if (x.kind == X_REG) a_alu(a, 1, X_CMP, x.r, y, RDX);
        else { a_mov(a, RAX, x); a_alu(a, 1, X_CMP, RAX, y, RDX); }
        return CC_B;
    }
    if (t->tag == EX_APP && t->fn == EXF_EQZ) {
        const uint32_t zi = g->s.same[t->a[0]];
        const FxExTerm *z = &g->x->t[zi];
        if (g->s.reg[zi] < 0 && z->tag == EX_APP && z->fn == EXF_AND && g->x->t[z->a[1]].tag == EX_K && g->x->t[z->a[1]].k <= 0x7FFFFFFFULL) {
            const FxX x = eg_x(g, z->a[0], need);
            a_mov(a, RAX, x);
            a_b(a, 0xA9U); a_32(a, (uint32_t)g->x->t[z->a[1]].k);      /* test eax, imm32 */
            return CC_E;
        }
        /* x - y is zero: compare the two */
        if (g->s.reg[zi] < 0 && g->s.slot[zi] < 0 && z->tag == EX_ADD) {
            const uint32_t r = g->s.same[z->a[1]];
            const FxExTerm *u = &g->x->t[r];
            if (!g->s.known[r] && u->tag == EX_ADD && g->s.known[g->s.same[u->a[1]]] && g->s.k[g->s.same[u->a[1]]] == 0ULL && z->k + u->k == 0ULL && (z->k == 1ULL || u->k == 1ULL)) {
                (void)eg_x(g, z->a[0], need);
                const FxX y = eg_x(g, u->a[0], need), x = eg_x(g, z->a[0], need);
                if (x.kind == X_REG) a_alu(a, 1, X_CMP, x.r, y, RDX);
                else { a_mov(a, RAX, x); a_alu(a, 1, X_CMP, RAX, y, RDX); }
                return CC_E;
            }
        }
        const FxX x = eg_x(g, zi, need);
        if (x.kind == X_REG) a_test(a, 1, x.r, x.r);
        else { a_mov(a, RAX, x); a_test(a, 1, RAX, RAX); }
        return CC_E;
    }
    const FxX x = eg_x(g, i, need);
    a_mov(a, RAX, x);
    a_test(a, 1, RAX, RAX);
    return CC_NE;
}

static void a_cmov(FxAsm *a, int cc, uint8_t d, FxX s) { a_op(a, 0, 1, 0, 1, (uint8_t)(0x40 | cc), d, s); }

/* Makes a value in a register. Its operands are made first, and stay where they are. */
static void eg_make(Eg *g, uint32_t i, const EgSet *need) {
    const FxExTerm *t = &g->x->t[i];
    FxAsm *a = &g->a;
    if (t->tag == EX_K || t->tag == EX_VAR) { g->bad = 1; return; }
    EgSet mine = *need;                 /* the operands are needed until this is done */
    for (uint32_t j = 0U; j < eg_kids(t); j++) es_add(&mine, g->s.same[t->a[j]]);
    need = &mine;
    if (t->tag == EX_APP && (t->fn == EXF_LTU || t->fn == EXF_EQZ)) {
        const int cc = eg_test(g, i, need);
        a_setcc(a, cc, RAX);
        const uint8_t d = eg_take(g, need, 0U);
        a_mov(a, d, x_reg(RAX));
        eg_bind(g, i, d);
        return;
    }
    eg_kids_first(g, t, need);
    const FxX x = eg_x(g, t->a[0], need), y = eg_kids(t) > 1U ? eg_x(g, t->a[1], need) : x_imm(0ULL);
    const uint32_t pin = eg_pin(x) | eg_pin(y);
    if (t->tag == EX_ADD) {
        const uint8_t d = eg_take(g, need, pin);
        if (t->k == UINT64_MAX) { a_mov(a, d, y); a_alu(a, 1, X_SUB, d, x, RAX); }
        else {
            a_mov(a, d, x);
            if (t->k == 0x100000000ULL) a_shifti(a, 1, 4U, d, 32U);
            else if (t->k != 1ULL) { a_movi(a, RAX, t->k); a_op(a, 0, 1, 0, 1, 0xAFU, d, x_reg(RAX)); }
            if (y.kind != X_IMM || y.c != 0ULL) a_alu(a, 1, X_ADD, d, y, RAX);
        }
        eg_bind(g, i, d);
        return;
    }
    switch (t->fn) {
        case EXF_LOW32: { const uint8_t d = eg_take(g, need, pin); a_mov32(a, d, x); eg_bind(g, i, d); return; }
        case EXF_CLZ: {
            const uint8_t d = eg_take(g, need, pin);
            FxX s = x;
            if (s.kind == X_IMM) { a_mov(a, RAX, s); s = x_reg(RAX); }
            a_op(a, 0xF3, 1, 0, 1, 0xBDU, d, s);                /* lzcnt */
            eg_bind(g, i, d); return;
        }
        case EXF_MUL: case EXF_OR: case EXF_AND: case EXF_XOR: {
            const uint8_t d = eg_take(g, need, pin);
            a_mov(a, d, x);
            if (t->fn == EXF_MUL) { FxX s = y; if (s.kind == X_IMM) { a_mov(a, RAX, s); s = x_reg(RAX); } a_op(a, 0, 1, 0, 1, 0xAFU, d, s); }
            else a_alu(a, 1, t->fn == EXF_OR ? X_OR : t->fn == EXF_AND ? X_AND : X_XOR, d, y, RAX);
            eg_bind(g, i, d); return;
        }
        case EXF_MULHI: {
            const uint8_t d = eg_take(g, need, pin);
            FxX s = y;
            if (s.kind == X_IMM) { a_mov(a, RDX, s); s = x_reg(RDX); }
            a_mov(a, RAX, x);
            a_op(a, 0, 1, 0, 0, 0xF7U, 4U, s);                  /* mul */
            a_mov(a, d, x_reg(RDX)); eg_bind(g, i, d); return;
        }
        case EXF_DIVU: {
            const uint8_t d = eg_take(g, need, pin);
            a_mov(a, RCX, y);
            a_movi(a, RAX, 0ULL);
            a_test(a, 1, RCX, RCX);
            const size_t zero = a_jcc(a, CC_E);
            a_mov(a, RAX, x);
            a_op(a, 0, 0, 0, 0, 0x31U, RDX, x_reg(RDX));
            a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(RCX));         /* div */
            a_here(a, zero);
            a_mov(a, d, x_reg(RAX)); eg_bind(g, i, d); return;
        }
        case EXF_SHL: case EXF_SHR: {
            const uint8_t d = eg_take(g, need, pin);
            if (y.kind == X_IMM) { a_mov(a, d, x); if (y.c & 63U) a_shifti(a, 1, t->fn == EXF_SHL ? 4U : 5U, d, (uint8_t)(y.c & 63U)); }
            else { a_mov(a, RCX, y); a_mov(a, d, x); a_shiftcl(a, 1, t->fn == EXF_SHL ? 4U : 5U, d); }
            eg_bind(g, i, d); return;
        }
        case EXF_SHLLO: case EXF_SHRHI: {
            const uint8_t d = eg_take(g, need, pin);
            a_mov(a, RCX, y); a_mov(a, d, x);
            a_shiftcl(a, 1, t->fn == EXF_SHLLO ? 4U : 5U, d);
            a_op(a, 0, 0, 0, 0, 0x31U, RAX, x_reg(RAX));
            a_op(a, 0, 0, 0, 0, 0xF7U, 0U, x_reg(RCX)); a_32(a, 64U);
            a_cmov(a, CC_NE, d, x_reg(RAX));
            eg_bind(g, i, d); return;
        }
        case EXF_SHLHI: case EXF_SHRLO: {
            /* the word that stays and the one whose bits come in */
            const FxX s = eg_x(g, t->a[2], need), keep = t->fn == EXF_SHLHI ? y : x, in = t->fn == EXF_SHLHI ? x : y;
            const uint8_t d = eg_take(g, need, pin | eg_pin(s));
            a_mov(a, RCX, s);
            if (!es_has(&g->s.short_count, g->s.same[t->a[2]])) {
                a_alui(a, 1, X_CMP, x_reg(RCX), 127);
                eg_bail_on(g, CC_A);                            /* no shift of these divisions; the callee's own code says what it does */
                es_add(&g->s.short_count, g->s.same[t->a[2]]);
            }
            a_mov(a, d, keep); a_mov(a, RAX, in);
            a_op(a, 0, 1, 0, 1, t->fn == EXF_SHLHI ? 0xA5U : 0xADU, RAX, x_reg(d));     /* shld, shrd d, rax, cl */
            a_shiftcl(a, 1, t->fn == EXF_SHLHI ? 4U : 5U, RAX);
            a_op(a, 0, 0, 0, 0, 0xF7U, 0U, x_reg(RCX)); a_32(a, 64U);
            a_cmov(a, CC_NE, d, x_reg(RAX));
            eg_bind(g, i, d); return;
        }
        default: g->bad = 1; return;
    }
}

static void eg_add_k(Eg *g, uint8_t d, uint64_t k) { if (k) a_alui(&g->a, 1, X_ADD, x_reg(d), (int32_t)k); }

static uint32_t eg_sum(Eg *g, uint32_t at, const EgSet *need, int32_t d_slot, uint32_t roles, uint64_t *k);
/* A nested sum whose condition is known: it is added to the count by way of a slot. */
static uint32_t eg_known_sum(Eg *g, uint32_t at, const EgSet *need, uint32_t roles, uint64_t *k) {
    if ((g->x->code[at] & 15U) == 0U) return at + 1U;
    const int16_t s = eg_new_slot(g);
    a_op(&g->a, 0, 1, 0, 0, 0xC7U, 0U, eg_slot(s)); a_32(&g->a, 0U);
    at = eg_sum(g, at, need, s, roles, k);
    a_op(&g->a, 0, 1, 0, 0, 0x03U, EG_COUNT, eg_slot(s));
    return at;
}

/* Adds the first term of the sum at `at` to slot `d_slot`, or to the count (`d_slot` < 0); the constant part goes to `*k`. Conditions are
 * evaluated on both sides: a nested sum is chosen, not branched to. Returns where the next term is. */
static uint32_t eg_term(Eg *g, uint32_t at, const EgSet *need, int32_t d_slot, uint32_t roles, uint64_t *k) {
    FxAsm *a = &g->a;
    const uint64_t w = g->x->code[at];
    const uint32_t c = EX_AT(w, 4);
    const uint64_t ka = EX_KA(w), kb = EX_KB(w);
    if (g->s.known[g->s.same[c]]) {
        const uint32_t b = fx_exact_bits_end(g->x, at + 1U);
        const int yes = g->s.k[g->s.same[c]] != 0ULL;
        *k += yes ? ka : kb;
        if (d_slot < 0) (void)eg_known_sum(g, yes ? at + 1U : b, need, roles, k);
        else (void)eg_sum(g, yes ? at + 1U : b, need, d_slot, roles, k);
        return fx_exact_bits_end(g->x, b);
    }
    if ((g->x->code[at + 1U] & 15U) == 0U && (g->x->code[at + 2U] & 15U) == 0U) {
        const int cc = eg_test(g, c, need);
        const uint64_t lo = ka < kb ? ka : kb, d = ka < kb ? kb - ka : ka - kb;
        *k += lo;
        if (d) {
            a_setcc(a, ka > kb ? cc : cc ^ 1, RAX);
            if (d != 1ULL) { a_op(a, 0, 0, 0, 0, 0x69U, RAX, x_reg(RAX)); a_32(a, (uint32_t)d); }
            if (d_slot < 0) a_op(a, 0, 1, 0, 0, 0x03U, EG_COUNT, x_reg(RAX));
            else a_op(a, 0, 1, 0, 0, 0x01U, RAX, eg_slot((int16_t)d_slot));
        }
        return at + 3U;
    }
    const int16_t sa = eg_new_slot(g), sb = eg_new_slot(g);
    uint64_t k1 = ka, k2 = kb;
    a_op(a, 0, 1, 0, 0, 0xC7U, 0U, eg_slot(sa)); a_32(a, 0U);
    at = eg_sum(g, at + 1U, need, sa, roles, &k1);
    a_op(a, 0, 1, 0, 0, 0xC7U, 0U, eg_slot(sb)); a_32(a, 0U);
    at = eg_sum(g, at, need, sb, roles, &k2);
    const int cc = eg_test(g, c, need);
    a_mov(a, RAX, eg_slot(sb)); a_mov(a, RDX, eg_slot(sa));
    /* lea keeps the flags */
    a_op(a, 0, 1, 0, 0, 0x8DU, RAX, x_mem(RAX, (int32_t)k2)); a_op(a, 0, 1, 0, 0, 0x8DU, RDX, x_mem(RDX, (int32_t)k1));
    a_cmov(a, cc, RAX, x_reg(RDX));
    if (d_slot < 0) a_op(a, 0, 1, 0, 0, 0x03U, EG_COUNT, x_reg(RAX));
    else a_op(a, 0, 1, 0, 0, 0x01U, RAX, eg_slot((int16_t)d_slot));
    return at;
}
/* Adds all of it. For the count (`d_slot` < 0) `need` is worked out here, term by term: the rest of the sum, and the way after it. */
static uint32_t eg_sum(Eg *g, uint32_t at, const EgSet *need, int32_t d_slot, uint32_t roles, uint64_t *k) {
    while ((g->x->code[at] & 15U) != 0U) {
        EgSet rest = { { 0ULL } };
        if (d_slot < 0) (void)eg_want_way(g, &rest, eg_want_sum(g, &rest, at), roles);
        at = eg_term(g, at, d_slot < 0 ? &rest : need, d_slot, roles, k);
    }
    return at + 1U;
}

typedef struct EgEnds { size_t at[EG_ENDS]; uint32_t n; } EgEnds;

static void eg_return(Eg *g, uint64_t k, EgEnds *ends) {
    a_op(&g->a, 0, 1, 0, 0, 0x8DU, RAX, x_mem(EG_COUNT, (int32_t)k));
    if (ends->n < EG_ENDS) ends->at[ends->n++] = a_jmp(&g->a); else g->bad = 1;
}
/* Condition `q` holds from here on. */
static void eg_holds(Eg *g, uint32_t q) {
    const FxExTerm *t = &g->x->t[q];
    if (t->tag != EX_APP || t->fn != EXF_EQZ) return;
    const uint32_t zero = g->s.same[t->a[0]];
    if (g->x->t[zero].tag != EX_VAR || g->x->t[zero].fn >= 6U) return;
    g->s.known[zero] = 1U; g->s.k[zero] = 0ULL;
    eg_fold(g);
}
/* The sum at `at`, and a return after it. Its last term may be a choice of sums: outside a loop that is a question of how long the operands
 * are, which a program answers the same way most of the time, so it is a branch. */
static void eg_tail(Eg *g, uint32_t at, uint64_t k, EgEnds *ends) {
    while (!g->bad && (g->x->code[at] & 15U) != 0U) {
        const uint64_t w = g->x->code[at];
        const uint32_t q = g->s.same[EX_AT(w, 4)], b = fx_exact_bits_end(g->x, at + 1U), end = fx_exact_bits_end(g->x, b);
        const int last = (g->x->code[end] & 15U) == 0U;
        EgSet rest = { { 0ULL } };
        (void)eg_want_sum(g, &rest, at);
        if (last && g->s.known[q]) {
            k += g->s.k[q] ? EX_KA(w) : EX_KB(w);
            at = g->s.k[q] ? at + 1U : b;
        } else if (last && ((g->x->code[at + 1U] & 15U) != 0U || (g->x->code[b] & 15U) != 0U)) {
            const size_t other = a_jcc(&g->a, eg_test(g, q, &rest) ^ 1);
            EgState *keep = (EgState *)malloc(sizeof(EgState));
            if (!keep) { g->bad = 1; return; }
            *keep = g->s;
            eg_holds(g, q);
            eg_tail(g, at + 1U, k + EX_KA(w), ends);
            g->s = *keep; free(keep);
            a_here(&g->a, other);
            k += EX_KB(w);
            at = b;
        } else at = eg_term(g, at, &rest, -1, 0U, &k);
    }
    eg_return(g, k, ends);
}
static uint32_t eg_way(Eg *g, uint32_t at, uint64_t k, uint32_t roles, EgEnds *ends);
/* The sum at `at` and the way after it. */
static uint32_t eg_go(Eg *g, uint32_t at, uint64_t k, uint32_t roles, EgEnds *ends) {
    const uint32_t end = fx_exact_bits_end(g->x, at);
    if (!g->s.looped && (g->x->code[end] & 15U) == 2U) { eg_tail(g, at, k, ends); return end + 1U; }
    at = eg_sum(g, at, NULL, -1, roles, &k);
    return eg_way(g, at, k, roles, ends);
}

static uint32_t eg_way(Eg *g, uint32_t at, uint64_t k, uint32_t roles, EgEnds *ends) {
    FxAsm *a = &g->a;
    const uint64_t w = g->x->code[at];
    if (g->bad) return at;
    switch (w & 15U) {
        case 2U: eg_return(g, k, ends); return at + 1U;
        case 3U: case 5U: {
            const int enter = (w & 15U) == 5U;
            EgSet need = { { 0ULL } };
            uint32_t live = roles;
            if (enter) {
                /* the loop's variables that decide something, as in `eg_want_way` */
                EgSet in = { { 0ULL } };
                live = 0U;
                for (uint32_t before = 32U; before != live;) {
                    before = live;
                    (void)eg_want_way(g, &in, eg_want_sum(g, &in, at + 2U), live);
                    for (uint32_t i = 0U; i < g->x->n_terms; i++) if (es_has(&in, i) && g->x->t[i].tag == EX_VAR && g->x->t[i].fn >= 6U) live |= 1U << (g->x->t[i].fn - 6U);
                }
                g->head_need = in;
            }
            for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) eg_want(g, &need, EX_AT(w, 4U + 12U * i));
            es_or(&need, &g->head_need);
            for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) (void)eg_x(g, EX_AT(w, 4U + 12U * i), &need);
            if (enter) {
                /* what does not change in the loop, once and in memory */
                for (uint32_t i = 0U; i < g->x->n_terms; i++) {
                    if (!es_has(&g->head_need, i) || g->x->t[i].inner || g->s.known[i] || g->s.slot[i] >= 0) continue;
                    if (g->x->t[i].tag == EX_VAR) continue;
                    if (g->x->t[i].tag == EX_APP && (g->x->t[i].fn == EXF_LTU || g->x->t[i].fn == EXF_EQZ)) continue;
                    const uint8_t r = eg_r(g, i, &need, 0U);
                    g->s.slot[i] = eg_new_slot(g);
                    a_store(a, eg_slot(g->s.slot[i]), r);
                }
                for (uint32_t i = 0U; i < 5U; i++) {
                    g->role_term[i] = EG_TERMS;
                    for (uint32_t j = 0U; j < g->x->n_terms; j++) if (g->x->t[j].tag == EX_VAR && g->x->t[j].fn == 6U + i) g->role_term[i] = j;
                }
            }
            /* all of the new values are read before any is stored */
            uint32_t pin = 0U; uint8_t r[5] = { 0U };
            for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) {
                const uint32_t v = EX_AT(w, 4U + 12U * i);
                if (g->s.known[g->s.same[v]]) { r[i] = eg_take(g, &need, pin); a_mov(a, r[i], x_imm(g->s.k[g->s.same[v]])); }
                else r[i] = eg_r(g, v, &need, pin);
                pin |= 1U << r[i];
            }
            if (enter) for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) g->s.slot[g->role_term[i]] = eg_new_slot(g);
            for (uint32_t i = 0U; i < 5U; i++) if (live >> i & 1U) a_store(a, eg_slot(g->s.slot[g->role_term[i]]), r[i]);
            eg_add_k(g, EG_COUNT, k);
            if (!enter) { a_link(a, a_jmp(a), g->head); return at + 1U; }
            for (uint32_t i = 0U; i < 16U; i++) eg_drop(g, (uint8_t)i);
            for (uint32_t i = 0U; i < g->x->n_terms; i++) if (g->x->t[i].inner && g->x->t[i].tag != EX_VAR) g->s.slot[i] = -1;
            for (uint32_t i = 0U; i < g->x->n_terms; i++) if (g->x->t[i].inner) g->s.short_count.w[i >> 6] &= ~(1ULL << (i & 63U));
            g->head = a->n;
            g->s.looped = 1U;
            return eg_go(g, at + 2U, g->x->code[at + 1U], live, ends);
        }
        case 4U: {
            const uint32_t q = g->s.same[EX_AT(w, 4)], b = fx_exact_way_end(g->x, fx_exact_bits_end(g->x, at + 1U)), end = fx_exact_way_end(g->x, fx_exact_bits_end(g->x, b));
            if (g->s.known[q]) { (void)eg_go(g, g->s.k[q] ? at + 1U : b, k + (g->s.k[q] ? EX_KA(w) : EX_KB(w)), roles, ends); return end; }
            EgSet all = { { 0ULL } };
            (void)eg_want_way(g, &all, at, roles);
            const size_t other = a_jcc(a, eg_test(g, q, &all) ^ 1);
            EgState *keep = (EgState *)malloc(sizeof(EgState));
            if (!keep) { g->bad = 1; return at; }
            *keep = g->s;
            eg_holds(g, q);
            (void)eg_go(g, at + 1U, k + EX_KA(w), roles, ends);
            g->s = *keep; free(keep);
            a_here(a, other);
            (void)eg_go(g, b, k + EX_KB(w), roles, ends);
            return end;
        }
        default: g->bad = 1; return at;
    }
}

/* Quotient and remainder of (r2, r3) by (r4, r5) to the output cells `out[0..3]`. The divisor is not zero. */
static void eg_divide(FxAsm *a, const uint8_t out[4]) {
    #define OUT(i) x_mem(RDI, (int32_t)offsetof(FxCallBlk, out) + 8 * (int32_t)out[i])
    #define ARG(i) x_mem(RDI, 8 * (1 + (i)))
    a_mov(a, R8, ARG(2)); a_mov(a, R9, ARG(3)); a_mov(a, R10, ARG(0)); a_mov(a, R11, ARG(1));
    a_test(a, 1, R9, R9);
    const size_t wide = a_jcc(a, CC_NE);
    /* one word: the high half first, unless it is less than the divisor */
    a_op(a, 0, 0, 0, 0, 0x31U, RBX, x_reg(RBX));
    a_mov(a, RDX, x_reg(R11));
    a_alu(a, 1, X_CMP, RDX, x_reg(R8), RAX);
    const size_t less = a_jcc(a, CC_B);
    a_mov(a, RAX, x_reg(RDX));
    a_op(a, 0, 0, 0, 0, 0x31U, RDX, x_reg(RDX));
    a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(R8));
    a_mov(a, RBX, x_reg(RAX));
    a_here(a, less);
    a_mov(a, RAX, x_reg(R10));
    a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(R8));
    a_store(a, OUT(0), RAX); a_store(a, OUT(1), RBX); a_store(a, OUT(2), RDX);
    a_op(a, 0, 1, 0, 0, 0xC7U, 0U, OUT(3)); a_32(a, 0U);
    const size_t done = a_jmp(a);
    a_here(a, wide);
    /* two: the quotient is one word. Half the dividend by the divisor's first 64 bits gives it or one more */
    a_op(a, 0xF3, 1, 0, 1, 0xBDU, RCX, x_reg(R9));
    a_mov(a, RBX, x_reg(R9));
    a_op(a, 0, 1, 0, 1, 0xA5U, R8, x_reg(RBX));                 /* rbx = high word of the divisor << rcx */
    a_mov(a, RDX, x_reg(R11)); a_mov(a, RAX, x_reg(R10));
    a_op(a, 0, 1, 0, 1, 0xACU, RDX, x_reg(RAX)); a_b(a, 1U);    /* shrd rax, rdx, 1 */
    a_shifti(a, 1, 5U, RDX, 1U);
    a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(RBX));
    a_op(a, 0, 1, 0, 0, 0xF7U, 2U, x_reg(RCX));                 /* rax >> (63 - rcx) */
    a_shiftcl(a, 1, 5U, RAX);
    a_alui(a, 1, X_SUB, x_reg(RAX), 1);
    a_alui(a, 1, X_ADC, x_reg(RAX), 0);                         /* one less, but for 0 */
    a_mov(a, RBX, x_reg(RAX)); a_mov(a, RBP, x_reg(RAX));
    a_op(a, 0, 1, 0, 1, 0xAFU, RBP, x_reg(R9));                 /* rbp = q * d1 */
    a_op(a, 0, 1, 0, 0, 0xF7U, 4U, x_reg(R8));                  /* rdx:rax = q * d0 */
    a_alu(a, 1, X_ADD, RDX, x_reg(RBP), RCX);
    a_alu(a, 1, X_SUB, R10, x_reg(RAX), RCX); a_alu(a, 1, X_SBB, R11, x_reg(RDX), RCX);
    a_mov(a, RAX, x_reg(R10)); a_mov(a, RDX, x_reg(R11));
    a_alu(a, 1, X_SUB, RAX, x_reg(R8), RCX); a_alu(a, 1, X_SBB, RDX, x_reg(R9), RCX);
    a_cmov(a, CC_AE, R10, x_reg(RAX)); a_cmov(a, CC_AE, R11, x_reg(RDX));
    a_alui(a, 1, X_SBB, x_reg(RBX), -1);                        /* and one more where that fits */
    a_store(a, OUT(0), RBX);
    a_op(a, 0, 1, 0, 0, 0xC7U, 0U, OUT(1)); a_32(a, 0U);
    a_store(a, OUT(2), R10); a_store(a, OUT(3), R11);
    a_here(a, done);
    #undef ARG
    #undef OUT
}

/* Without LZCNT the instruction would be read as BSR. */
static int eg_lzcnt(void) {
    unsigned a, b, c = 0U, d;
    return __get_cpuid(0x80000001U, &a, &b, &c, &d) && (c >> 5 & 1U);
}

FxCalleeFn fx_jit_exact(FxCode *code, const FxExact *x, const uint8_t out[4]) {
    if (!code || !x || x->n_terms > EG_TERMS || !eg_lzcnt()) return NULL;
    Eg *g = (Eg *)calloc(1U, sizeof(*g));
    if (!g) return NULL;
    FxCalleeFn fn = NULL;
    EgEnds ends = { .n = 0U };
    g->x = x;
    memset(g->s.reg, -1, sizeof(g->s.reg)); memset(g->s.slot, -1, sizeof(g->s.slot)); memset(g->s.holds, -1, sizeof(g->s.holds));
    for (uint32_t i = 0U; i < x->n_terms; i++) { g->s.same[i] = (uint16_t)i; if (x->t[i].tag == EX_K) { g->s.known[i] = 1U; g->s.k[i] = x->t[i].k; } }
    eg_fold(g);
    FxAsm *a = &g->a;
    size_t f0, f1, f2;
    a_enter(a, &f0);
    a_mov(a, RAX, x_mem(RDI, 24));
    a_alu(a, 1, X_OR, RAX, x_mem(RDI, 32), RCX);
    eg_bail_on(g, CC_E);                                        /* a divisor of zero: the callee's own code */
    eg_divide(a, out);
    a_op(a, 0, 0, 0, 0, 0x31U, EG_COUNT, x_reg(EG_COUNT));
    (void)eg_go(g, 1U, x->code[0], 0U, &ends);
    for (uint32_t i = 0U; i < ends.n; i++) a_here(a, ends.at[i]);
    a_leave(a, &f1);
    for (uint32_t i = 0U; i < g->n_bail; i++) a_here(a, g->bail[i]);
    a_mov(a, RAX, x_imm(UINT64_MAX));
    a_leave(a, &f2);
    if (!a->bad && !g->bad) {
        const uint32_t frame = ((g->n_slots * 8U + 15U) & ~15U) + 8U;
        memcpy(a->p + f0 - 4U, &frame, 4U); memcpy(a->p + f1 - 4U, &frame, 4U); memcpy(a->p + f2 - 4U, &frame, 4U);
        void *p = fx_code_publish(code, a->p, a->n);
        memcpy(&fn, &p, sizeof(fn));
    }
    free(a->p); free(g);
    return fn;
}
#else
FxCalleeFn fx_jit_exact(FxCode *code, const FxExact *x, const uint8_t out[4]) { (void)code; (void)x; (void)out; return NULL; }
#endif
