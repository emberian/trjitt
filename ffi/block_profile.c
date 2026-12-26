/* SPDX-License-Identifier: Apache-2.0 */
/* Which blocks of a program run, per kind of instruction, and the order to lay them out in.
 *
 * Nothing here has to be right for the compiled code to be right: the compiler takes the order as a
 * hint and places every block exactly once whatever it holds (`BlockOrder.arrange_spec`).
 *
 * A host notes a block when a jump, a call or a return leads to it, which costs it nothing in straight
 * code. A block that a run falls into from the code in front of it is not noted. Which ones those are
 * follows from the text: from a noted start the run goes on to the next jump, call or exit, past every
 * block start on the way. `trjitt_profile_add_run` adds them, so a run here is all block starts it
 * reached, each once, in the order of first entry. (One that ends with a fault in straight code counts
 * the starts behind the fault, too.) A block is usual for a kind if at least a third of the runs of that kind entered it. The layout is:
 *   1. blocks usual for several kinds that make up half of all runs,
 *   2. the usual blocks of each kind, the most frequent kind first,
 *   3. everything else that ran.
 * Within a part, a block is followed by the block that most often came next. */
#include "../include/trjitt_host.h"

#include <stdlib.h>
#include <string.h>

#define KINDS_MAX   64U
#define KIND_OTHER  (KINDS_MAX - 1U)       /* kinds past the first 63 share a column */
#define PROFILE_MAGIC 0x3250424aU          /* "JBP2"; in "JBP1" the blocks that runs fell into were missing */

typedef struct { uint32_t pc, runs; } Block;
/* A run updates one column. Allocate only columns that have seen a block, up to
 * the highest block they touched. Keep byte counts until a count needs 32 bits.
 * In particular the on-disk counts need not be bounded by the reported runs. */
typedef struct { void *data; uint32_t cap, wide; } Counts;
typedef struct { uint64_t key; uint32_t cnt; } Edge;        /* from<<32 | to, as block indices; cnt==0: empty */

struct TrjittBlockProfile {
    uint32_t kinds, blocks, edges;
    uint32_t block_cap, edge_cap, slot_cap;                 /* edge_cap and slot_cap are powers of two */
    uint32_t kind[KINDS_MAX], kind_runs[KINDS_MAX];
    Block    *block;
    Counts   *cnt;                                          /* allocated with the first block */
    uint32_t *slot;                                         /* hash of pc -> block index + 1 */
    Edge     *edge;
    uint8_t  *at;                                           /* of the program: what each slot is */
    uint32_t slots, run_cap;
    uint32_t *run;                                          /* the run being added */
};
enum { START = 1, END = 2, WIDE = 4, SEEN = 8 };            /* a block starts here; it ends with this; two slots; in this run already */

static uint32_t mix32(uint32_t x) { x *= 0x9e3779b1U; return x ^ (x >> 15); }
static uint64_t mix64(uint64_t x) { x *= 0x9e3779b97f4a7c15ULL; return x ^ (x >> 29); }

TrjittBlockProfile *trjitt_profile_new(void) { return calloc(1, sizeof(TrjittBlockProfile)); }

void trjitt_profile_free(TrjittBlockProfile *p) {
    if (!p) return;
    if (p->cnt) {
        for (uint32_t j = 0; j < p->kinds; j++) free(p->cnt[j].data);
        free(p->cnt);
    }
    free(p->block); free(p->slot); free(p->edge); free(p->at); free(p->run); free(p);
}

static int slots_grow(TrjittBlockProfile *p) {
    uint32_t cap = p->slot_cap ? 2U * p->slot_cap : 1024U;
    uint32_t *s = calloc(cap, sizeof *s);
    if (!s) return 0;
    for (uint32_t i = 0; i < p->blocks; i++) {
        uint32_t h = mix32(p->block[i].pc) & (cap - 1U);
        while (s[h]) h = (h + 1U) & (cap - 1U);
        s[h] = i + 1U;
    }
    free(p->slot); p->slot = s; p->slot_cap = cap;
    return 1;
}

static uint32_t block_insert(TrjittBlockProfile *p, uint32_t pc, uint32_t h) {
    if (p->blocks == p->block_cap) {
        uint32_t cap = p->block_cap ? 2U * p->block_cap : 512U;
        if (!p->cnt && !(p->cnt = calloc(KINDS_MAX, sizeof *p->cnt))) return UINT32_MAX;
        Block *b = realloc(p->block, cap * sizeof *b);
        if (!b) return UINT32_MAX;
        p->block = b;
        p->block_cap = cap;
    }
    uint32_t i = p->blocks++;
    p->block[i] = (Block){ .pc = pc };
    p->slot[h] = i + 1U;
    return i;
}

/* Index of the block that starts at pc, UINT32_MAX if there is no memory for it. */
static inline uint32_t block_at(TrjittBlockProfile *p, uint32_t pc) {
    if (2U * (p->blocks + 1U) > p->slot_cap && !slots_grow(p)) return UINT32_MAX;
    uint32_t h = mix32(pc) & (p->slot_cap - 1U);
    while (p->slot[h]) {
        uint32_t i = p->slot[h] - 1U;
        if (p->block[i].pc == pc) return i;
        h = (h + 1U) & (p->slot_cap - 1U);
    }
    return block_insert(p, pc, h);
}

static uint32_t count_at(const Counts *c, uint32_t b) {
    if (b >= c->cap) return 0;
    return c->wide ? ((uint32_t *)c->data)[b] : ((uint8_t *)c->data)[b];
}

/* The caller has already reserved block b. Both growth and widening leave
 * the old column intact if allocation fails. */
static int count_set(Counts *c, uint32_t b, uint32_t n, uint32_t block_cap) {
    if (b >= c->cap || (!c->wide && n > UINT8_MAX)) {
        uint32_t wide = c->wide || n > UINT8_MAX;
        void *data = calloc(block_cap, wide ? sizeof(uint32_t) : sizeof(uint8_t));
        if (!data) return 0;
        if (wide != c->wide) {
            for (uint32_t i = 0; i < c->cap; i++) ((uint32_t *)data)[i] = ((uint8_t *)c->data)[i];
        } else if (c->cap) memcpy(data, c->data, c->cap * (wide ? sizeof(uint32_t) : sizeof(uint8_t)));
        free(c->data);
        *c = (Counts){ data, block_cap, wide };
    }
    if (c->wide) ((uint32_t *)c->data)[b] = n;
    else ((uint8_t *)c->data)[b] = (uint8_t)n;
    return 1;
}

static Edge *edge_slot(Edge *e, uint32_t cap, uint64_t key) {
    uint32_t h = (uint32_t)mix64(key) & (cap - 1U);
    while (e[h].cnt && e[h].key != key) h = (h + 1U) & (cap - 1U);
    return &e[h];
}

static int edge_add(TrjittBlockProfile *p, uint32_t from, uint32_t to, uint32_t cnt) {
    if (2U * (p->edges + 1U) > p->edge_cap) {
        uint32_t cap = p->edge_cap ? 2U * p->edge_cap : 1024U;
        Edge *e = calloc(cap, sizeof *e);
        if (!e) return 0;
        for (uint32_t i = 0; i < p->edge_cap; i++) if (p->edge[i].cnt) *edge_slot(e, cap, p->edge[i].key) = p->edge[i];
        free(p->edge); p->edge = e; p->edge_cap = cap;
    }
    uint64_t key = (uint64_t)from << 32 | to;
    Edge *e = edge_slot(p->edge, p->edge_cap, key);
    if (!e->cnt) { e->key = key; p->edges++; }
    e->cnt += cnt;
    return 1;
}

static uint32_t kind_column(TrjittBlockProfile *p, uint32_t kind) {
    for (uint32_t j = 0; j < p->kinds; j++) if (p->kind[j] == kind) return j;
    if (p->kinds < KIND_OTHER) { p->kind[p->kinds] = kind; return p->kinds++; }
    p->kinds = KINDS_MAX; p->kind[KIND_OTHER] = UINT32_MAX;
    return KIND_OTHER;
}

/* The block starts are those of the compiler (`verifyRawMarkLeadersStepExact`): where a jump or a call goes, and behind each
 * jump, call and exit. With a registry every function in it is one, called or not. `tests/BlockLeaders.lean` compares them. */
int trjitt_profile_program(TrjittBlockProfile *p, const uint8_t *text, uint64_t text_len, uint32_t sbpf_ver, const uint32_t *func_keys_and_pcs, uint64_t num_funcs) {
    if (!p || (!text && text_len) || text_len / 8U >= UINT32_MAX || (!func_keys_and_pcs && num_funcs)) return -1;
    const uint32_t slots = (uint32_t)(text_len / 8U);
    const int relative = sbpf_ver >= 3U || !num_funcs;      /* a call names its target by distance, not by a key of the registry */
    uint8_t *at = calloc((size_t)slots + 1U, 1U);
    if (!at) return -1;
    for (uint32_t i = 0; i < slots; i++) {
        const uint8_t *w = text + 8U * (size_t)i, op = w[0];
        if (op == 0x18U) { at[i++] |= WIDE; continue; }
        if ((op & 7U) != 5U && ((op & 7U) != 6U || sbpf_ver < 3U)) continue;      /* class 6: 32-bit jumps from v3 on, products in v2 */
        at[i] |= END; at[i + 1U] |= START;
        int64_t to = -1;
        if (op == 0x85U) { int32_t imm; memcpy(&imm, w + 4, 4U); if (w[1] >> 4 == 1U && relative) to = (int64_t)i + 1 + imm; }
        else if (op != 0x8dU && op != 0x95U && op != 0x9dU) { int16_t off; memcpy(&off, w + 2, 2U); to = (int64_t)i + 1 + off; }
        if (to >= 0 && to < (int64_t)slots) at[to] |= START;
    }
    for (uint64_t j = 0; !relative && j < num_funcs; j++) if (func_keys_and_pcs[2U * j + 1U] < slots) at[func_keys_and_pcs[2U * j + 1U]] |= START;
    free(p->at); p->at = at; p->slots = slots;
    return 0;
}

static int run_push(TrjittBlockProfile *p, uint32_t n, uint32_t pc) {
    if (n == p->run_cap) {
        uint32_t cap = p->run_cap ? 2U * p->run_cap : 1024U, *r = realloc(p->run, cap * sizeof *r);
        if (!r) return 0;
        p->run = r; p->run_cap = cap;
    }
    p->run[n] = pc; p->at[pc] |= SEEN;
    return 1;
}

/* Every block start that a run with these noted ones reached, to p->run. Returns their number, UINT32_MAX without memory. */
static uint32_t run_whole(TrjittBlockProfile *p, const uint32_t *starts, uint32_t cnt) {
    uint32_t n = 0; int ok = 1;
    for (uint32_t i = 0; ok && i < cnt; i++) {
        /* The initial hint may be any in-range slot. Only added fall-through
         * starts must be leaders. BlockOrder.arrange resolves each hint to
         * its containing block in the compiler's final partition. */
        uint32_t pc = starts[i];
        if (pc >= p->slots || p->at[pc] & SEEN) continue;   /* seen: its way on is in the run as well */
        for (;;) {
            if (!(ok = run_push(p, n, pc))) break;
            n++;
            do {
                if (p->at[pc] & END) { pc = p->slots; break; }
                pc += p->at[pc] & WIDE ? 2U : 1U;
            } while (pc < p->slots && !(p->at[pc] & START));
            if (pc >= p->slots || p->at[pc] & SEEN) break;
        }
    }
    for (uint32_t i = 0; i < n; i++) p->at[p->run[i]] &= (uint8_t)~SEEN;
    return ok ? n : UINT32_MAX;
}

int trjitt_profile_add_run(TrjittBlockProfile *p, uint32_t kind, const uint32_t *starts, uint32_t cnt) {
    if (!p || !p->at || (!starts && cnt)) return -1;
    cnt = run_whole(p, starts, cnt);
    if (cnt == UINT32_MAX) return -1;
    starts = p->run;
    uint32_t col = kind_column(p, kind), prev = UINT32_MAX;
    p->kind_runs[col]++;
    for (uint32_t i = 0; i < cnt; i++) {
        uint32_t b = block_at(p, starts[i]);
        if (b == UINT32_MAX) return -1;
        Counts *c = &p->cnt[col];
        if (b >= c->cap) {
            if (!count_set(c, b, 1U, p->block_cap)) return -1;
        } else if (c->wide) ((uint32_t *)c->data)[b]++;
        else if (((uint8_t *)c->data)[b] != UINT8_MAX) ((uint8_t *)c->data)[b]++;
        else if (!count_set(c, b, UINT8_MAX + 1U, p->block_cap)) return -1;
        p->block[b].runs++;
        if (prev != UINT32_MAX && !edge_add(p, prev, b, 1U)) return -1;
        prev = b;
    }
    return 0;
}

uint32_t trjitt_profile_runs(const TrjittBlockProfile *p) {
    uint32_t n = 0;
    for (uint32_t j = 0; p && j < p->kinds; j++) n += p->kind_runs[j];
    return n;
}

typedef struct { uint64_t rank; uint32_t i; } Ranked;
static int ranked_up(const void *a, const void *b) {
    const Ranked *x = a, *y = b;
    return x->rank != y->rank ? (x->rank < y->rank ? -1 : 1) : (x->i > y->i) - (x->i < y->i);
}
static int edge_order(const void *a, const void *b) {       /* by source, the heaviest first, then by target */
    const Edge *x = a, *y = b; uint32_t fx = (uint32_t)(x->key >> 32), fy = (uint32_t)(y->key >> 32);
    if (fx != fy) return fx < fy ? -1 : 1;
    if (x->cnt != y->cnt) return x->cnt > y->cnt ? -1 : 1;
    return (x->key > y->key) - (x->key < y->key);
}

int64_t trjitt_profile_order(const TrjittBlockProfile *p, uint32_t *out, uint64_t cap) {
    if (!p) return -1;
    uint32_t n = p->blocks;
    if (!out || cap < n) return n;
    if (!n) return 0;
    uint64_t total = trjitt_profile_runs(p);
    Ranked   kr[KINDS_MAX]; uint32_t place[KINDS_MAX];      /* place: position of a kind by its runs */
    for (uint32_t j = 0; j < p->kinds; j++) kr[j] = (Ranked){ .rank = UINT32_MAX - p->kind_runs[j], .i = j };
    qsort(kr, p->kinds, sizeof *kr, ranked_up);
    for (uint32_t j = 0; j < p->kinds; j++) place[kr[j].i] = j;

    uint32_t *part = malloc(n * sizeof *part), *first = malloc((n + 1U) * sizeof *first);
    uint8_t  *done = calloc(n, 1);
    Ranked   *seed = malloc(n * sizeof *seed);
    Edge     *es   = malloc((p->edges + 1U) * sizeof *es);
    int64_t   rc   = -1;
    if (!part || !first || !done || !seed || !es) goto end;

    for (uint32_t b = 0; b < n; b++) {
        uint32_t usual = 0, best = UINT32_MAX; uint64_t weight = 0;
        for (uint32_t j = 0; j < p->kinds; j++) {
            uint32_t nrun = count_at(&p->cnt[j], b);
            if (!nrun || 3ULL * nrun < p->kind_runs[j]) continue;
            usual++; weight += p->kind_runs[j];
            if (place[j] < best) best = place[j];
        }
        part[b] = usual > 1U && 2U * weight >= total ? 0U : usual ? 1U + best : 1U + KINDS_MAX;
        /* blocks are numbered in the order in which they were first seen, which is about the order in which they run */
        seed[b] = (Ranked){ .rank = part[b], .i = b };
    }
    qsort(seed, n, sizeof *seed, ranked_up);

    uint32_t m = 0;
    for (uint32_t i = 0; i < p->edge_cap; i++) if (p->edge[i].cnt) es[m++] = p->edge[i];
    qsort(es, m, sizeof *es, edge_order);
    for (uint32_t b = 0, i = 0; b <= n; b++) { while (i < m && (uint32_t)(es[i].key >> 32) < b) i++; first[b] = i; }

    uint32_t k = 0;
    for (uint32_t s = 0; s < n; s++) {
        uint32_t b = seed[s].i;
        while (b != UINT32_MAX && !done[b]) {
            done[b] = 1; out[k++] = p->block[b].pc;
            uint32_t next = UINT32_MAX;
            for (uint32_t i = first[b]; i < first[b + 1U]; i++) {
                uint32_t t = (uint32_t)es[i].key;
                if (!done[t] && part[t] == part[b]) { next = t; break; }
            }
            b = next;
        }
    }
    rc = k;
end:
    free(part); free(first); free(done); free(seed); free(es);
    return rc;
}

/* magic, kinds, blocks, edges; kinds x (kind, runs); blocks x (pc, runs, pairs, pairs x (column, count)); edges x (from, to, count) */
uint64_t trjitt_profile_write(const TrjittBlockProfile *p, uint32_t *out, uint64_t cap_words) {
    uint64_t w = 0;
#define PUT(x) do { if (w < cap_words && out) out[w] = (x); w++; } while (0)
    if (!p) return 0;
    PUT(PROFILE_MAGIC); PUT(p->kinds); PUT(p->blocks); PUT(p->edges);
    for (uint32_t j = 0; j < p->kinds; j++) { PUT(p->kind[j]); PUT(p->kind_runs[j]); }
    for (uint32_t b = 0; b < p->blocks; b++) {
        PUT(p->block[b].pc); PUT(p->block[b].runs);
        uint64_t at = w;
        PUT(0);
        uint32_t pairs = 0;
        for (uint32_t j = 0; j < p->kinds; j++) {
            uint32_t nrun = count_at(&p->cnt[j], b);
            if (nrun) { PUT(j); PUT(nrun); pairs++; }
        }
        if (at < cap_words && out) out[at] = pairs;
    }
    for (uint32_t i = 0; i < p->edge_cap; i++) if (p->edge[i].cnt) {
        PUT((uint32_t)(p->edge[i].key >> 32)); PUT((uint32_t)p->edge[i].key); PUT(p->edge[i].cnt);
    }
#undef PUT
    return w;
}

TrjittBlockProfile *trjitt_profile_read(const uint32_t *in, uint64_t words) {
    uint64_t r = 4;
    if (!in || words < 4 || in[0] != PROFILE_MAGIC || in[1] > KINDS_MAX) return NULL;
    uint32_t kinds = in[1], blocks = in[2], edges = in[3];
    TrjittBlockProfile *p = trjitt_profile_new();
    if (!p || words - r < 2ULL * kinds) goto bad;
    for (uint32_t j = 0; j < kinds; j++, r += 2) { p->kind[j] = in[r]; p->kind_runs[j] = in[r + 1]; }
    p->kinds = kinds;
    for (uint32_t b = 0; b < blocks; b++) {
        if (words - r < 3) goto bad;
        uint32_t pairs = in[r + 2], i = block_at(p, in[r]);
        if (i != b || pairs > kinds) goto bad;              /* a start named twice, or no memory */
        p->block[b].runs = in[r + 1]; r += 3;
        if (words - r < 2ULL * pairs) goto bad;
        for (; pairs; pairs--, r += 2)
            if (in[r] >= kinds || !count_set(&p->cnt[in[r]], b, in[r + 1], p->block_cap)) goto bad;
    }
    if (words - r != 3ULL * edges) goto bad;
    for (uint32_t i = 0; i < edges; i++, r += 3)
        if (in[r] >= blocks || in[r + 1] >= blocks || !in[r + 2] || !edge_add(p, in[r], in[r + 1], in[r + 2])) goto bad;
    return p;
bad:
    trjitt_profile_free(p);
    return NULL;
}
