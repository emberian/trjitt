/*
 * pool_fission_memo.c
 * Guards of a kept path that need not be evaluated again.
 *
 * Most guards of a kept path ask the same of the same bytes in every run: that an account is a mint, whose
 * vault it is, that a pool names these addresses. What such a guard finds, and what a derived address comes to,
 * depends only on the words it reads. So whoever runs paths can keep, for each path or tree, the words that such
 * guards read when all of them held (`TrjittPathMemo`), and as long as the words are the same, the guards hold
 * (`memoRun_eq`, `Trjitt/Decompile/GuardMemo.lean`).
 *
 * The words are divided into *units*: what is read of one account and its address, and each word of instruction
 * data. A guard belongs to the set of units it reads. The generator puts the guards of a set together, with all
 * that only they need, as one block that is skipped when none of its units has changed. A unit has not changed
 * when its words are equal to those in the memo, which the code compares, or, without looking, when the
 * caller's stamp says so (`TrjittPathStamp`).
 *
 * Left alone are guards on what the path itself writes, on the clock and the limit of compute units, and on
 * places the path computes.
 *
 * In a tree a guard is evaluated only on the way to its leaf. The operations between two forks are a *segment*, and the
 * memo says of which segments the guards held with the words it has.
 */
#include "pool_fission_internal.h"

#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---- the memo ---------------------------------------------------------------------------------------- */

#define FX_MEMO_ENTRY 8192U
struct TrjittPathMemo {
    uint64_t n_entries;         /* a power of two */
    uint64_t n_run, n_known, n_part, pad[4];
    /* the entries follow */
};
_Static_assert(sizeof(TrjittPathMemo) == 64U, "an entry starts on a cache line");

static FxMemoEntry *entry_at(TrjittPathMemo *m, uint64_t i) { return (FxMemoEntry *)(void *)((uint8_t *)(m + 1) + i * FX_MEMO_ENTRY); }

size_t trjitt_path_memo_footprint(uint32_t entries) { return sizeof(TrjittPathMemo) + (size_t)entries * FX_MEMO_ENTRY; }
TrjittPathMemo *trjitt_path_memo_init(void *mem, size_t size) {
    if (!mem || ((uintptr_t)mem & 63U) || size < trjitt_path_memo_footprint(1U)) return NULL;
    TrjittPathMemo *m = (TrjittPathMemo *)mem;
    uint64_t n = 1ULL;
    while (n < (1ULL << 20) && trjitt_path_memo_footprint((uint32_t)(2ULL * n)) <= size) n *= 2ULL;
    memset(m, 0, sizeof(*m));
    m->n_entries = n;
    for (uint64_t i = 0ULL; i < n; i++) entry_at(m, i)->plan = NULL;
    return m;
}
void trjitt_path_memo_stats(const TrjittPathMemo *m, TrjittPathMemoStats *out) {
    if (m && out) *out = (TrjittPathMemoStats){ m->n_run, m->n_known, m->n_part };
}

/* ---- running ------------------------------------------------------------------------------------------ */

static inline uint64_t piece_get(const uint8_t *at, uint32_t w) { uint64_t x = 0ULL; memcpy(&x, at, w); return x; }
/* Does the stamp of a unit's account say what its words are? */
static inline uint64_t version_of(const FxMemoUnit *u, const TrjittPathStamp *stamps, const uint8_t *from) {
    if (!stamps || u->acct == UINT8_MAX) return 0ULL;
    const TrjittPathStamp *s = &stamps[from ? from[u->acct] : u->acct];
    return (s->dirty & u->words) ? 0ULL : s->version;
}

/* `slots` as for the path itself, `from[a]`: where account `a` of the path stands in `stamps`. */
int fx_memo_run(const FxMemoPlan *p, TrjittPathMemo *m, const FxSlots *slots, TrjittPathStamp *stamps, const uint8_t *from, uint64_t *left) {
    const uint64_t all = p->n_units == 64U ? UINT64_MAX : (1ULL << p->n_units) - 1ULL;
    uint64_t k = ((uint64_t)(uintptr_t)p >> 6) * 0x9E3779B97F4A7C15ULL;
    if (p->anchor != UINT8_MAX) k ^= piece_get(fx_slot_at(slots, FX_SLOT_KEYS, 32U * p->anchor), 8U);
    k *= 0xD6E8FEB86659FD93ULL;
    FxMemoEntry *e = entry_at(m, (k >> 32) & (m->n_entries - 1ULL));
    m->n_run++;
    if (e->plan == p && e->made == p->made) {
        uint64_t known = 0ULL;
        if (stamps) for (uint32_t u = 0U; u < p->n_units; u++) {
            const uint64_t v = version_of(&p->unit[u], stamps, from);
            if (v && v == e->version[u]) known |= 1ULL << u;
        }
        e->unknown = e->compare = all & ~known;
    } else {
        e->unknown = all; e->compare = 0ULL; e->held = 0ULL;
        memset(e->version, 0, (size_t)p->n_units * 8U);
        e->plan = p; e->made = p->made;
    }
    /* `stale`: the units whose words are not those of the memo. What the blocks compute goes into the entry at once,
     * so with one of these it is no entry until the path has held. */
    if (!p->fn((void *)(uintptr_t)slots, (const uint64_t *)(const void *)e, left)) { if (e->stale) e->plan = NULL; return 0; }
    const uint64_t way = p->way[left[1]], stale = e->stale;
    for (uint64_t s = stale; s; s &= s - 1ULL) {
        const FxMemoUnit *u = &p->unit[__builtin_ctzll(s)];
        for (uint32_t i = u->piece, end = u->piece + u->n_pieces; i < end; i++) e->data[i] = piece_get(fx_slot_at(slots, p->piece[i].slot, p->piece[i].off), p->piece[i].w);
        e->version[u - p->unit] = 0ULL;     /* it was of the words before */
    }
    e->held = stale ? way : e->held | way;
    m->n_known += stale == 0ULL; m->n_part += stale != 0ULL && stale != all;
    if (stamps) {
        for (uint32_t u = 0U; u < p->n_units; u++) e->version[u] = version_of(&p->unit[u], stamps, from);
        for (uint32_t i = p->leaf[left[1]].wrote, end = i + p->leaf[left[1]].n_wrote; i < end; i++) stamps[from ? from[p->wrote[i].acct] : p->wrote[i].acct].dirty |= p->wrote[i].words;
    }
    return 1;
}

/* ---- making a plan -------------------------------------------------------------------------------------- */

#define UNIT_BAD UINT64_MAX     /* a value that no memo can speak for */
#define MAX_SETS 512U

typedef struct UnitId { uint8_t slot, acct; uint32_t word; } UnitId;
/* Units that are not worth it: their guards stay where they are. */
typedef struct Drop { UnitId id[FX_MEMO_UNITS * 4U]; uint32_t n; } Drop;
#define MAX_DROP (FX_MEMO_UNITS * 4U)

typedef struct Mk {
    const Drop *drop;
    const FxTapeX *x;
    uint32_t  nc, n;
    uint64_t *foot;             /* per value: the units it depends on, or UNIT_BAD */
    uint8_t  *seg;              /* per operation */
    uint32_t  n_seg;
    int32_t  *saved;            /* per operation: where the memo has its value, or -1 */
    uint8_t  *skip;             /* per operation: a guard or call that a block has */
    uint8_t  *need;             /* ... the rest of the path needs it */
    uint32_t *in_block, block;  /* ... the block does */
    uint16_t *num, *bnum;       /* new numbers: in the rest, in the block */
    /* bytes of the accounts that the path writes, and those that guards read */
    uint8_t  *bytes[256];       /* per slot, 2 bits a byte: 1 written, 2 read */
    uint32_t  len[256];
    uint8_t   moves[256];
    UnitId    unit[64];
    uint32_t  n_units;
    TrjittFissionOp *ops; uint32_t n_out;
    FxTapeCall *calls; uint32_t n_calls;
    uint32_t *masks; uint32_t n_sets;
    uint64_t *set;
    uint32_t *work;             /* per set: operations in its block */
    int       bad;
} Mk;

static int mark(Mk *k, uint32_t slot, uint32_t off, uint32_t w, uint8_t what) {
    if (off + w > k->len[slot]) {
        const uint32_t len = (off + w + 1023U) & ~1023U;
        uint8_t *p = (uint8_t *)realloc(k->bytes[slot], len);
        if (!p) { k->bad = 1; return 0; }
        memset(p + k->len[slot], 0, len - k->len[slot]);
        k->bytes[slot] = p; k->len[slot] = len;
    }
    int was = 0;
    for (uint32_t i = 0U; i < w; i++) { was |= k->bytes[slot][off + i]; k->bytes[slot][off + i] |= what; }
    return was;
}
static uint64_t unit_of(Mk *k, uint32_t slot, uint32_t acct, uint32_t word) {
    for (uint32_t u = 0U; u < k->n_units; u++) if (k->unit[u].slot == slot && k->unit[u].acct == acct && k->unit[u].word == word) return 1ULL << u;
    for (uint32_t i = 0U; i < k->drop->n; i++) if (k->drop->id[i].slot == slot && k->drop->id[i].acct == acct && k->drop->id[i].word == word) return UNIT_BAD;
    if (k->n_units == 63U) return UNIT_BAD;     /* one is left free, so that no set is UNIT_BAD */
    k->unit[k->n_units].slot = (uint8_t)slot; k->unit[k->n_units].acct = (uint8_t)acct; k->unit[k->n_units].word = word;
    return 1ULL << k->n_units++;
}
static inline uint64_t join(uint64_t a, uint64_t b) { return (a == UNIT_BAD || b == UNIT_BAD) ? UNIT_BAD : a | b; }
static uint64_t foot_load(Mk *k, const TrjittFissionOp *o) {
    const uint32_t slot = o->imm >> 24, off = o->imm & 0xFFFFFFU, w = o->aux;
    if (slot == FX_SLOT_CLOCK || k->moves[slot]) return UNIT_BAD;
    if (mark(k, slot, off, w, 0U) & 1) return UNIT_BAD;
    if (slot == FX_SLOT_KEYS) return off / 32U == (off + w - 1U) / 32U ? unit_of(k, off / 32U, off / 32U, 0U) : UNIT_BAD;
    if (slot < FX_SLOT_KEYS) return unit_of(k, slot, slot, 0U);
    return join(unit_of(k, slot, UINT8_MAX, off / 8U), unit_of(k, slot, UINT8_MAX, (off + w - 1U) / 8U));
}
static inline int is_pure(uint8_t op) { return op == TRJITT_FX_LOAD || fx_op_is_unary(op) || fx_op_is_binary(op); }
static uint32_t unit_len(const Mk *k, uint32_t i) {     /* operations that belong together */
    const TrjittFissionOp *o = k->x->ops;
    if (o[i].op == TRJITT_FX_CALLF) return 2U + k->x->calls[o[i].imm].n_out;
    if (o[i].op == TRJITT_FX_UDIVMOD128) return 4U;
    return 1U;
}
static uint32_t refs(const Mk *k, const TrjittFissionOp *o, uint32_t u[5U + FX_CALL_MAX_IN]) {
    uint32_t n = 0U;
    switch (o->op) {
        case TRJITT_FX_GUARD: case TRJITT_FX_STORE: case TRJITT_FX_OUT: case TRJITT_FX_ROLOAD: case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: case FX_OP_FORK: u[0] = o->a; return 1U;
        case TRJITT_FX_STOREX: u[0] = o->a; u[1] = o->b; return 2U;
        case TRJITT_FX_LOADX: u[0] = o->b; return 1U;
        case TRJITT_FX_RANGE: u[0] = o->a; u[1] = o->b; u[2] = o->c; return 3U;
        case TRJITT_FX_UDIVMOD128: u[0] = o->a; u[1] = o->b; u[2] = o->c; u[3] = o->d; return 4U;
        case TRJITT_FX_CALLF: {
            const FxTapeCall *c = &k->x->calls[o->imm];
            for (uint32_t j = 0U; j < 5U; j++) u[n++] = c->reg[j];
            for (uint32_t j = 0U; j < c->n_in; j++) u[n++] = c->in[j];
            return n;
        }
        default: break;
    }
    if (fx_op_is_unary(o->op)) { u[0] = o->a; return 1U; }
    if (fx_op_is_binary(o->op)) { u[0] = o->a; u[1] = o->b; return 2U; }
    return 0U;
}

static uint16_t put(Mk *k, TrjittFissionOp o) {
    if (k->n_out + 2U >= FX_TREE_OPS || k->nc + k->n_out + 2U > 0xFFFFU) { k->bad = 1; return 0U; }
    k->ops[k->n_out] = o;
    return (uint16_t)(k->nc + k->n_out++);
}
/* What value `v` is called, in a block or in the rest. */
static uint16_t name(Mk *k, uint32_t v, int block) {
    if (v < k->nc) return (uint16_t)v;
    if (block && k->in_block[v - k->nc] != k->block) k->bad = 1;
    const uint16_t r = block ? k->bnum[v - k->nc] : k->num[v - k->nc];
    if (r < k->nc) k->bad = 1;      /* it was never given one */
    return r;
}
/* Operation `i`, and those that belong to it, under new names. */
static void copy(Mk *k, uint32_t i, int block) {
    const uint32_t n = unit_len(k, i);
    const uint8_t op = k->x->ops[i].op;
    uint16_t *num = block ? k->bnum : k->num;
    for (uint32_t q = 0U; q < n; q++) {
        TrjittFissionOp o = k->x->ops[i + q];
        if (op == TRJITT_FX_CALLF) {
            if (q == 0U) {
                const FxTapeCall *c = &k->x->calls[o.imm];
                FxTapeCall *d = &k->calls[k->n_calls];
                *d = *c;
                for (uint32_t j = 0U; j < 5U; j++) d->reg[j] = name(k, c->reg[j], block);
                for (uint32_t j = 0U; j < c->n_in; j++) d->in[j] = name(k, c->in[j], block);
            }
            o.imm = k->n_calls;
        } else if (op == TRJITT_FX_UDIVMOD128) {
            if (q == 0U) { o.a = name(k, o.a, block); o.b = name(k, o.b, block); o.c = name(k, o.c, block); o.d = name(k, o.d, block); }
        } else {
            uint32_t u[5U + FX_CALL_MAX_IN];
            const uint32_t r = refs(k, &o, u);
            if (o.op == TRJITT_FX_LOADX) o.b = name(k, o.b, block);
            else { if (r > 0U) o.a = name(k, o.a, block); if (r > 1U) o.b = name(k, o.b, block); if (r > 2U) o.c = name(k, o.c, block); }
        }
        num[i + q] = put(k, o);
    }
    if (op == TRJITT_FX_CALLF) k->n_calls++;
}

/* The block of the guards and calls of segment `seg` that depend on the units `set`. */
static void block(Mk *k, uint32_t seg, uint64_t set, uint32_t lo, uint32_t hi) {
    const uint32_t id = ++k->block;
    uint32_t u[5U + FX_CALL_MAX_IN], top = 0U;
    /* what it needs, from the last to the first */
    for (uint32_t i = hi; i-- > 0U;) {
        const TrjittFissionOp *o = &k->x->ops[i];
        const int own = i >= lo && k->seg[i] == seg && k->skip[i] && (o->op == TRJITT_FX_GUARD ? k->foot[o->a] : k->foot[k->nc + i]) == set;
        if (own) { k->in_block[i] = id; if (!top) top = i + 1U; }
        if (k->in_block[i] != id || (!own && k->saved[i] >= 0)) continue;
        const uint32_t n = refs(k, o, u);
        for (uint32_t j = 0U; j < n; j++) if (u[j] >= k->nc) k->in_block[u[j] - k->nc] = id;
    }
    put(k, (TrjittFissionOp){ .op = FX_OP_SKIP, .imm = k->n_sets });
    k->set[k->n_sets++] = set;
    const uint32_t from = k->n_out;
    for (uint32_t i = 0U; i < top; i++) {
        if (k->in_block[i] != id) continue;
        const TrjittFissionOp *o = &k->x->ops[i];
        if (k->skip[i] && o->op == TRJITT_FX_CALLF && i >= lo && k->seg[i] == seg && k->foot[k->nc + i] == set) {
            const uint32_t n = unit_len(k, i);
            copy(k, i, 1);
            for (uint32_t q = 0U; q < n; q++) if (k->saved[i + q] >= 0) put(k, (TrjittFissionOp){ .op = FX_OP_SAVE, .a = k->bnum[i + q], .imm = (uint32_t)k->saved[i + q] });
        } else if (k->saved[i] >= 0) k->bnum[i] = put(k, (TrjittFissionOp){ .op = FX_OP_SAVED, .imm = (uint32_t)k->saved[i] });
        else copy(k, i, 1);
    }
    k->work[k->n_sets - 1U] = k->n_out - from;
    for (uint32_t i = from; i < k->n_out; i++) if (k->ops[i].op == TRJITT_FX_CALLF) k->work[k->n_sets - 1U] += 100U;       /* a look at a table by some 100 bytes, or more */
    put(k, (TrjittFissionOp){ .op = FX_OP_JOIN });
}

static int by_count(const void *x, const void *y) {
    const uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
    const int c = __builtin_popcountll(a) - __builtin_popcountll(b);
    return c ? c : (a > b) - (a < b);
}

/* The pieces in which unit `u`'s bytes of `slot` are compared: all that a guard reads, and no byte that is not read or lies
 * between two that are, in one word. */
static uint32_t pieces(const Mk *k, FxMemoPiece *out, uint32_t cap, uint32_t slot, uint32_t lo, uint32_t hi, uint64_t *words) {
    uint32_t n = 0U;
    if (hi > k->len[slot]) hi = k->len[slot];
    const uint8_t *b = k->bytes[slot];
    for (uint32_t i = lo; i < hi;) {
        if (!(b[i] & 2U)) { i++; continue; }
        uint32_t end = i + 1U;
        const uint32_t stop = fx_is_lamports(slot, i) ? 8U : i + 8U;     /* they are not next to the data */
        for (uint32_t j = i + 1U; j < hi && j < stop && !(b[j] & 1U); j++) if (b[j] & 2U) end = j + 1U;
        const uint32_t len = end - i, w = len >= 8U ? 8U : len >= 4U ? 4U : len >= 2U ? 2U : 1U;
        if (n < cap) out[n] = (FxMemoPiece){ i, (uint8_t)slot, (uint8_t)w };
        n++;
        if (words) *words |= 1ULL << (i / 8U & 63U) | 1ULL << ((i + w - 1U) / 8U & 63U);
        i += w;
    }
    return n;
}

/* As `fx_memo_plan`, without the units in `drop`; `again`: some more were added to it. */
static const FxMemoPlan *plan(FxCode *code, const FxTapeX *x, uint32_t n_leaf, void *(*take)(void *user, size_t n), void *user, Drop *drop, int *again) {
    *again = 0;
    Mk *k = (Mk *)calloc(1U, sizeof(Mk));
    FxMemoPlan *r = NULL, tmp;
    if (!k) return NULL;
    memset(&tmp, 0, sizeof(tmp));
    const uint32_t n = x->n_ops, nc = x->n_consts;
    k->x = x; k->n = n; k->nc = nc; k->drop = drop;
    k->foot = (uint64_t *)calloc((size_t)nc + n, 8U); k->seg = (uint8_t *)calloc(n, 1U); k->saved = (int32_t *)malloc((size_t)n * 4U);
    k->skip = (uint8_t *)calloc(n, 1U); k->need = (uint8_t *)calloc(n, 1U); k->in_block = (uint32_t *)calloc(n, 4U);
    k->num = (uint16_t *)calloc(n, 2U); k->bnum = (uint16_t *)calloc(n, 2U);
    k->ops = (TrjittFissionOp *)malloc(FX_TREE_OPS * sizeof(TrjittFissionOp)); k->calls = (FxTapeCall *)calloc((size_t)x->n_calls + 1U, sizeof(FxTapeCall));
    k->set = (uint64_t *)malloc(MAX_SETS * 8U); k->work = (uint32_t *)malloc(MAX_SETS * 4U);
    uint64_t *here = (uint64_t *)malloc(MAX_SETS * 8U);
    FxMemoPiece *pc = (FxMemoPiece *)malloc(FX_MEMO_WORDS * sizeof(FxMemoPiece));
    uint32_t u[5U + FX_CALL_MAX_IN], at[FX_TREE_FORKS * 2U + 2U], way_at[FX_TREE_FORKS + 1U];
    if (!k->foot || !k->seg || !k->saved || !k->skip || !k->need || !k->in_block || !k->num || !k->bnum || !k->ops || !k->calls || !k->set || !k->work || !here || !pc) goto done;
    memset(k->saved, 0xFF, (size_t)n * 4U);

    /* what the path writes, on any way */
    for (uint32_t i = 0U; i < n; i++) {
        const TrjittFissionOp *o = &x->ops[i];
        if (o->op == TRJITT_FX_STORE) (void)mark(k, o->imm >> 24, o->imm & 0xFFFFFFU, o->aux, 1U);
        if (o->op == TRJITT_FX_STOREX) k->moves[o->imm >> 24] = 1U;
    }
    /* what each value depends on; segments, and the ways through them */
    uint64_t way = 1ULL, before[FX_TREE_FORKS];
    memset(way_at, 0, sizeof(way_at));
    at[k->n_seg++] = 0U;
    for (uint32_t i = 0U; i < n && !k->bad; i++) {
        const TrjittFissionOp *o = &x->ops[i];
        uint64_t f = UNIT_BAD;
        k->seg[i] = (uint8_t)(k->n_seg - 1U);
        if (o->op == FX_OP_FORK || o->op == FX_OP_ELSE) {
            if (k->n_seg == 64U || o->imm >= FX_TREE_FORKS) goto done;
            if (o->op == FX_OP_FORK) before[o->imm] = way; else way = before[o->imm];
            way |= 1ULL << k->n_seg;
            at[k->n_seg++] = i + 1U;
        } else if (o->op == FX_OP_END) { if (o->imm >= n_leaf) goto done; tmp.way[o->imm] = way; }
        else if (o->op == TRJITT_FX_LOAD) f = foot_load(k, o);
        else if (is_pure(o->op)) { const uint32_t m = refs(k, o, u); f = 0ULL; for (uint32_t j = 0U; j < m; j++) f = join(f, k->foot[u[j]]); }
        else if (o->op == TRJITT_FX_GUARD) k->skip[i] = o->a >= nc && k->foot[o->a] != UNIT_BAD && k->foot[o->a] != 0ULL;
        else if (o->op == TRJITT_FX_CALLF) {
            const uint32_t m = refs(k, o, u), c = unit_len(k, i);
            f = 0ULL;
            for (uint32_t j = 0U; j < m; j++) f = join(f, k->foot[u[j]]);
            if (f == 0ULL) f = UNIT_BAD;
            k->skip[i] = f != UNIT_BAD;
            for (uint32_t q = 0U; q < c && i + q < n; q++) { k->foot[nc + i + q] = f; k->seg[i + q] = k->seg[i]; }
            i += c - 1U;
            continue;
        }
        k->foot[nc + i] = f;
    }
    if (k->bad) goto done;
    const uint32_t x_leaf = n_leaf;
    if (n_leaf == 0U) { n_leaf = 1U; tmp.way[0] = 1ULL; }

    /* what is left to do in every run, from the last operation to the first */
    int acc = 0;
    for (uint32_t i = n; i-- > 0U;) {
        const TrjittFissionOp *o = &x->ops[i];
        switch (o->op) {
            case TRJITT_FX_GUARD: case TRJITT_FX_CALLF: k->need[i] |= !k->skip[i]; break;
            case TRJITT_FX_ACCEQ: acc = k->need[i]; break;
            case TRJITT_FX_ACCZ: case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: k->need[i] = (uint8_t)acc; break;
            case TRJITT_FX_STORE: case TRJITT_FX_STOREX: case TRJITT_FX_OUT: case TRJITT_FX_RANGE: case TRJITT_FX_ROLOAD: case TRJITT_FX_UDIVMOD128:
            case FX_OP_FORK: case FX_OP_ELSE: case FX_OP_END: k->need[i] = 1U; break;
            default: break;
        }
        if (!k->need[i]) continue;
        const uint32_t m = refs(k, o, u);
        for (uint32_t j = 0U; j < m; j++) if (u[j] >= nc) k->need[u[j] - nc] = 1U;
    }
    /* results of calls that somebody uses are kept */
    uint8_t *used = (uint8_t *)calloc(n, 1U);
    if (!used) goto done;
    for (uint32_t i = 0U; i < n; i++) { const uint32_t m = refs(k, &x->ops[i], u); for (uint32_t j = 0U; j < m; j++) if (u[j] >= nc) used[u[j] - nc] = 1U; }
    uint32_t n_saved = 0U, n_guards = 0U, n_skip = 0U;
    for (uint32_t i = 0U; i < n; i++) {
        n_guards += x->ops[i].op == TRJITT_FX_GUARD;
        if (!k->skip[i]) continue;
        n_skip++;
        if (x->ops[i].op == TRJITT_FX_CALLF) for (uint32_t q = 0U, c = unit_len(k, i); q < c; q++) if (used[i + q]) k->saved[i + q] = (int32_t)n_saved++;
    }
    free(used);
    if (!n_skip) goto done;
    /* the bytes that blocks read: the closure of what they have */
    memset(k->in_block, 0, (size_t)n * 4U);
    for (uint32_t i = n; i-- > 0U;) {
        if (k->skip[i]) k->in_block[i] = 1U;
        if (!k->in_block[i]) continue;
        const TrjittFissionOp *o = &x->ops[i];
        if (o->op == TRJITT_FX_LOAD) (void)mark(k, o->imm >> 24, o->imm & 0xFFFFFFU, o->aux, 2U);
        const uint32_t m = refs(k, o, u);
        for (uint32_t j = 0U; j < m; j++) if (u[j] >= nc) k->in_block[u[j] - nc] = 1U;
    }
    if (k->bad) goto done;
    k->block = 1U;

    /* the new order: in every segment first the blocks, then the rest */
    put(k, (TrjittFissionOp){ .op = FX_OP_SAME });
    for (uint32_t s = 0U; s < k->n_seg && !k->bad; s++) {
        const uint32_t lo = at[s], hi = s + 1U < k->n_seg ? at[s + 1U] : n;
        uint32_t m = 0U;
        for (uint32_t i = lo; i < hi; i++) {
            if (!k->skip[i]) continue;
            const uint64_t f = x->ops[i].op == TRJITT_FX_GUARD ? k->foot[x->ops[i].a] : k->foot[nc + i];
            uint32_t j = 0U;
            while (j < m && here[j] != f) j++;
            if (j == m) { if (m == MAX_SETS || k->n_sets + m >= MAX_SETS) goto done; here[m++] = f; }
        }
        /* a call that another one's arguments come from depends on fewer units, or on the same */
        qsort(here, m, 8U, by_count);
        if (m) put(k, (TrjittFissionOp){ .op = FX_OP_SEG, .imm = s });
        for (uint32_t j = 0U; j < m && !k->bad; j++) block(k, s, here[j], lo, hi);
        for (uint32_t i = lo; i < hi && !k->bad; i++) {
            if (!k->need[i] && x->ops[i].op != TRJITT_FX_CALLF) continue;
            if (k->saved[i] >= 0 || (x->ops[i].op == TRJITT_FX_CALLF && k->skip[i])) {
                /* results of a call that a block has */
                const uint32_t c = unit_len(k, i);
                for (uint32_t q = 0U; q < c; q++) if (k->need[i + q]) k->num[i + q] = put(k, (TrjittFissionOp){ .op = FX_OP_SAVED, .imm = (uint32_t)k->saved[i + q] });
                i += c - 1U;
                continue;
            }
            const uint32_t c = unit_len(k, i);
            copy(k, i, 0);
            i += c - 1U;
        }
    }
    if (k->bad) goto done;

    /* units, pieces, what each path writes */
    tmp.n_units = k->n_units; tmp.n_guards = n_guards; tmp.n_skip = n_skip; tmp.anchor = UINT8_MAX;
    uint32_t np = 0U, most = 0U;
    for (uint32_t v = 0U; v < k->n_units; v++) {
        FxMemoUnit *q = &tmp.unit[v];
        q->acct = k->unit[v].acct; q->piece = (uint16_t)np;
        if (q->acct == UINT8_MAX) np += pieces(k, pc + np, FX_MEMO_WORDS - np, k->unit[v].slot, k->unit[v].word * 8U, k->unit[v].word * 8U + 8U, NULL);
        else {
            np += pieces(k, pc + np, FX_MEMO_WORDS - np, k->unit[v].slot, 0U, UINT32_MAX, &q->words);
            if (np < FX_MEMO_WORDS) np += pieces(k, pc + np, FX_MEMO_WORDS - np, FX_SLOT_KEYS, 32U * q->acct, 32U * q->acct + 32U, NULL);
        }
        if (np >= FX_MEMO_WORDS) goto done;
        q->n_pieces = (uint16_t)(np - q->piece);
        /* the account that ties the others together, as a pool does, finds the entry */
        uint32_t ties = 0U;
        for (uint32_t j = 0U; j < k->n_sets; j++) ties += (k->set[j] >> v & 1ULL) && (k->set[j] & (k->set[j] - 1ULL));
        if (q->acct != UINT8_MAX && ties > most) { most = ties; tmp.anchor = q->acct; }
    }
    if (np + n_saved > FX_MEMO_WORDS) goto done;
    /* To compare a word takes about four instructions, and a unit ten besides. A unit has to save that, its share of the blocks it is in; one of
     * instruction data, which changes more often, twice that. Without the ones that do not, others are worth less: again, the worst third of the way first. */
    uint32_t least = 100U;
    for (uint32_t round = 0U; round < 2U && !*again; round++) for (uint32_t v = 0U; v < k->n_units; v++) {
        uint32_t saves = 0U;
        for (uint32_t j = 0U; j < k->n_sets; j++) if (k->set[j] >> v & 1ULL) saves += k->work[j] / (uint32_t)__builtin_popcountll(k->set[j]);
        const uint32_t part = 100U * saves / ((tmp.unit[v].acct == UINT8_MAX ? 2U : 1U) * (4U * tmp.unit[v].n_pieces + 10U));     /* per cent of what it has to */
        if (round == 0U && part < least) least = part;
        if (part >= (round == 0U ? 50U : least + (102U - least) / 3U)) continue;
        if (drop->n == MAX_DROP) goto done;
        drop->id[drop->n++] = k->unit[v]; *again = 1;
    }
    if (*again) goto done;
    FxMemoWrote wr[FX_TREE_PATHS * TRJITT_SIM_MAX_TX_ACCOUNTS / 4U];
    uint32_t nw = 0U;
    for (uint32_t l = 0U; l < n_leaf; l++) {
        tmp.leaf[l].wrote = (uint16_t)nw;
        for (uint32_t i = 0U; i < n; i++) {
            const TrjittFissionOp *o = &x->ops[i];
            if ((o->op != TRJITT_FX_STORE && o->op != TRJITT_FX_STOREX) || !(tmp.way[l] >> k->seg[i] & 1ULL)) continue;
            if (o->imm >> 24 >= FX_SLOT_KEYS) continue;      /* return data is no account's */
            const uint32_t off = o->imm & 0xFFFFFFU;
            const uint64_t words = o->op == TRJITT_FX_STOREX ? UINT64_MAX : 1ULL << (off / 8U & 63U) | 1ULL << ((off + o->aux - 1U) / 8U & 63U);
            uint32_t j = tmp.leaf[l].wrote;
            while (j < nw && wr[j].acct != o->imm >> 24) j++;
            if (j == nw) { if (nw == sizeof(wr) / sizeof(wr[0])) goto done; wr[nw++] = (FxMemoWrote){ 0ULL, (uint8_t)(o->imm >> 24) }; }
            wr[j].words |= words;
        }
        tmp.leaf[l].n_wrote = (uint16_t)(nw - tmp.leaf[l].wrote);
    }
    tmp.n_pieces = np; tmp.n_saved = n_saved; tmp.piece = pc; tmp.set = k->set; tmp.n_sets = k->n_sets;
    FxTapeX y = *x;
    y.ops = k->ops; y.n_ops = k->n_out; y.calls = k->calls; y.n_calls = k->n_calls; y.memo = &tmp; y.fn = NULL;
    tmp.fn = fx_jit_tape(code, &y);
    if (!tmp.fn) goto done;
    tmp.log = fx_log_of(y.ops, y.n_ops, x_leaf, take, user);
    if (!tmp.log) goto done;
    r = (FxMemoPlan *)take(user, sizeof(FxMemoPlan));
    FxMemoPiece *p2 = (FxMemoPiece *)take(user, (size_t)np * sizeof(FxMemoPiece) + 1U);
    FxMemoWrote *w2 = (FxMemoWrote *)take(user, (size_t)nw * sizeof(FxMemoWrote) + 1U);
    if (!r || !p2 || !w2) { r = NULL; goto done; }
    memcpy(p2, pc, (size_t)np * sizeof(FxMemoPiece)); memcpy(w2, wr, (size_t)nw * sizeof(FxMemoWrote));
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    tmp.made = (uint64_t)now.tv_sec * 1000000000ULL + (uint64_t)now.tv_nsec;
    tmp.piece = p2; tmp.wrote = w2; tmp.set = NULL;     /* the sets are in the code */
    *r = tmp;
done:
    for (uint32_t s = 0U; s < 256U; s++) free(k->bytes[s]);
    free(k->foot); free(k->seg); free(k->saved); free(k->skip); free(k->need); free(k->in_block); free(k->num); free(k->bnum); free(k->ops); free(k->calls); free(k->set); free(k->work); free(here); free(pc);
    free(k);
    return r;
}

/* The plan for tape or tree `x` of `n_leaf` paths, with its code; NULL when there is nothing to gain or no code
 * generator. It lies in memory from `take`. */
const FxMemoPlan *fx_memo_plan(FxCode *code, const FxTapeX *x, uint32_t n_leaf, void *(*take)(void *user, size_t n), void *user) {
    if (!code || !x->n_ops || x->n_params || x->kind != FX_TAPE_PATH || n_leaf > FX_TREE_PATHS) return NULL;
    Drop drop = { .n = 0U };
    const FxMemoPlan *r;
    int again;
    do r = plan(code, x, n_leaf, take, user, &drop, &again); while (again);
    return r;
}
