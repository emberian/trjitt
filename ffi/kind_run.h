// SPDX-License-Identifier: Apache-2.0
/* Kinds of runs (`include/trjitt_kind.h`).
 *
 * Trusted here: the image runs on the memory the program would have, with a zeroed stack and heap; a system call sees the program's units, which are in a
 * word of the stack (`metered`, `Trjitt/Decompile/KindCode.lean`); after anything but a hit the journal is taken back on the same memory; the results
 * are read from their words. What the code does is proved, and what a program does that takes its journal back: `kept_kind_sound` (`Trjitt/Decompile/KindKept.lean`).
 * `kind_undo` is that program (`undoText`) written in C; with TRJITT_KIND_UNDO_IMAGE the proved one runs, and the replay compares the two.
 *
 * The code runs on the program's stack and heap, not only on its own words, and after a miss both have to be zero again. What it can have written is computed and proved
 * in Lean (`kept_kind_clean`): the lines that its stores through `r10` name (`dirtyOf`, `Trjitt/Decompile/KindDirty.lean`); what lies below `stack_wlen` and `heap_wlen`,
 * which every other store is checked against, and which are lowered for the code (`Limit`); and what the system calls it made write, which `trjitt_kind_call_effect` says in
 * one word (`Trjitt/Decompile/KindEffect.lean`). Trusted here: machine code stops at those lengths, and `kind_clear` clears all of it.
 *
 * A program that calls others: the code keeps no journal then. Trusted here: all that may change of the accounts is kept before it does and put back after
 * anything but a hit (`KindBefore`). A large region is shown to the code as still to be copied when it is written, so that its first store calls back: what a run
 * does not write is not kept. Host callbacks see the host's own table and lengths (`kind_hide`, `kind_show`); the host finds zeros in the code's own words of the
 * stack while it makes such a call (`veiled`), as it would in the program's; and a call that did more than `innerSpec` allows (`Trjitt/Decompile/KindHost.lean`) ends the run, which is a miss. A called program that
 * changes the length of an account's data does more: the host then writes the new length to the caller's heap or stack, or gives a region another length. */
#include <pthread.h>

#define TRJITT_KIND_STACK_AT 0x200000000ULL
#define TRJITT_KIND_STACK_LEN 262144ULL
#define TRJITT_KIND_UNITS (1LL << 32)   /* more than any run takes, and few enough for the theorem: (2^32 + 2) * fuel < 2^62 */

#define TRJITT_KIND_OWN_MAX 128U
#define TRJITT_KIND_OWN_BYTES 4096U
#define TRJITT_KIND_INPUT_AT 0x400000000ULL
#define TRJITT_KIND_ROOM 10240ULL                       /* what the runtime leaves behind an account's data */
#define TRJITT_KIND_ACCOUNTS_MAX 256U
#define TRJITT_KIND_BEFORE_MAX (64ULL << 20)            /* more than this is not kept: no kind then */
#define TRJITT_KIND_BEFORE_STAYS (4ULL << 20)           /* a thread keeps so much for its next run */
#define TRJITT_KIND_LEND_MIN 512ULL                     /* to keep a smaller region costs less than a callback */
#define TRJITT_KIND_UNDO_IMAGE (1U << 31)               /* for tests: take the journal back with the proved program */
#define TRJITT_KIND_LINES (TRJITT_KIND_STACK_LEN / 64ULL)

/* Compiled from Lean: functions of words, which need no Lean thread and take no memory. What a system call does (`callEffect`, `Trjitt/Decompile/KindEffect.lean`), and
 * where the next account of the input begins, 0: nowhere (`nextAccount`, `Trjitt/Decompile/KindInput.lean`). */
extern uint64_t trjitt_kind_call_effect(uint32_t id);
extern uint64_t trjitt_kind_next_account(uint64_t at, uint64_t mark, uint64_t len);
enum { KIND_KNOWN = 1, KIND_QUIET = 2, KIND_INVOKES = 4 };      /* bits of an effect: what it writes is in the word; nothing is left outside of the guest's memory; it is a call into another program */

struct TrjittKind {
    TrjittHostProgram *code, *undo;
    uint64_t ret, units;                /* offsets on the stack */
    uint64_t jnl, jnl_end;              /* addresses */
    uint64_t fp;                        /* what r10 holds: the code's one frame is the 32 KiB below it */
    int copy;                           /* the program calls others: keep a copy, there is no journal */
    int solid;                          /* the code moves bytes itself where the program asks the runtime: only where no region ends where another starts */
    int forward; /* an export-only cut image has two kinds of success */
    uint64_t n_own, own[2U * TRJITT_KIND_OWN_MAX];   /* the code's own words: offsets on the stack and lengths */
    uint64_t stats[6];
    uint64_t *reach;                    /* so far up the stack and the heap checked stores may go: these two rise when a run needs more */
    uint64_t lines[TRJITT_KIND_LINES / 64ULL];       /* `Dirty.lines`: of the stack, 64 bytes each */
    uint8_t *ro;                        /* the program's read-only data, relocated */
    uint8_t *facts;                     /* what every run has to start with: for each fact its address, its length and its bytes */
    uint64_t n_facts, facts_bytes;
    uint64_t ro_len, ro_at;
};

/* ---- what was there before ---- */

/* Bytes of the input, or of a region, that a miss puts back: from `kept` in the thread's store, or zeros. */
typedef struct { uint32_t region, zero; uint64_t at, len, kept; } KindPart;
/* `done`: kept already, or nobody can change it. `lent`: the host lets the program write it, the code is told that it is still to be copied. */
typedef struct { uint64_t vm_addr, len; uint32_t writable; uint16_t done, lent; } KindRegion;
/* Where the runtime wrote the accounts, before anything has changed. */
typedef struct {
    int looked, walked;                 /* looked for; found */
    uint32_t n_accounts;
    uint64_t end;                       /* the address behind the accounts */
    uint64_t len_at[TRJITT_KIND_ACCOUNTS_MAX], len[TRJITT_KIND_ACCOUNTS_MAX];      /* addresses of the lengths of their data, and the lengths */
} KindWalk;
typedef struct {
    KindWalk *walk;
    uint64_t parts, regions, table;     /* offsets in the store; `table`: the regions as the code sees them */
    uint32_t n_parts, n_regions, n_lent;
    int in_kept, empty;
} KindBefore;
#define KIND_INPUT UINT32_MAX

/* One store for each thread. Runs inside of calls that a run makes have theirs behind it, so all is by offset: it moves when it grows. */
typedef struct { uint8_t *bytes; uint64_t room, used; } KindStore;
static pthread_once_t g_kind_store_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_kind_store_key;
static int g_kind_store_ok;
static _Thread_local KindStore *t_kind_store;
static void kind_store_gone(void *p) { KindStore *s = p; free(s->bytes); free(s); }
static void kind_store_init(void) { g_kind_store_ok = pthread_key_create(&g_kind_store_key, kind_store_gone) == 0; }
static KindStore *kind_store(void) {
    if (t_kind_store) return t_kind_store;
    (void)pthread_once(&g_kind_store_once, kind_store_init);
    KindStore *s = g_kind_store_ok ? calloc(1U, sizeof(*s)) : NULL;
    if (s && pthread_setspecific(g_kind_store_key, s) != 0) { free(s); s = NULL; }
    return t_kind_store = s;
}
/* UINT64_MAX: too much. */
static uint64_t kind_room(KindStore *s, uint64_t n) {
    n = (n + 15ULL) & ~15ULL;
    if (n > TRJITT_KIND_BEFORE_MAX - s->used) return UINT64_MAX;
    if (s->used + n > s->room) {
        uint64_t room = s->room ? s->room : 65536ULL;
        while (room < s->used + n) room *= 2ULL;
        uint8_t *b = realloc(s->bytes, (size_t)room);
        if (!b) return UINT64_MAX;
        s->bytes = b; s->room = room;
    }
    const uint64_t at = s->used;
    s->used += n;
    return at;
}
static void kind_store_back(KindStore *s, uint64_t used) {
    s->used = used;
    if (used == 0ULL && s->room > TRJITT_KIND_BEFORE_STAYS) { free(s->bytes); s->bytes = NULL; s->room = 0ULL; }
}

static int kind_all_zero(const uint8_t *p, uint64_t n) {
    uint64_t i = 0, w[8], any;
    for (; n - i >= 256ULL; i += 256ULL) {
        any = 0ULL;
        for (int q = 0; q < 4; q++) { memcpy(w, p + i + 64 * q, 64U); any |= w[0] | w[1] | w[2] | w[3] | w[4] | w[5] | w[6] | w[7]; }
        if (any) return 0;
    }
    any = 0ULL;
    for (; i < n; i++) any |= p[i];
    return any == 0ULL;
}
/* Keep `len` bytes of the input or of a region. The list has room for every part that there may be. */
static int kind_keep(KindStore *s, KindBefore *b, uint32_t region, const uint8_t *from, uint64_t at, uint64_t len) {
    if (len == 0ULL) return 1;
    const uint64_t k = kind_room(s, len);
    if (k == UINT64_MAX) return 0;
    memcpy(s->bytes + k, from + at, (size_t)len);
    ((KindPart *)(void *)(s->bytes + b->parts))[b->n_parts++] = (KindPart){ .region = region, .at = at, .len = len, .kept = k };
    return 1;
}
/* No region of the accounts ends where another one starts (`Solid`, `Trjitt/Decompile/KindMem.lean`). Regions in another order than by address count as touching. */
static int kind_gaps(const TrjittNativeCtx *c) {
    uint64_t end = c->input_len ? TRJITT_KIND_INPUT_AT + c->input_len : 0ULL;
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if (e->vm_addr < TRJITT_KIND_INPUT_AT || e->len == 0ULL) continue;
        if (e->vm_addr <= end || e->len > UINT64_MAX - e->vm_addr) return 0;
        end = e->vm_addr + e->len;
    }
    return 1;
}
static uint32_t kind_writable(const TrjittExtRegion *e) { return (e->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) != 0U; }
static KindRegion *kind_region(const KindStore *s, const KindBefore *b) { return (KindRegion *)(void *)(s->bytes + b->regions); }
static TrjittExtRegion *kind_table(const KindStore *s, const KindBefore *b) { return (TrjittExtRegion *)(void *)(s->bytes + b->table); }

/* `n` bytes of the accounts. `r`: the region to look at first; addresses are asked for in rising order. */
static const uint8_t *kind_find(const TrjittNativeCtx *c, uint64_t a, uint64_t n, uint64_t *r) {
    const uint64_t o = a - TRJITT_KIND_INPUT_AT;
    if (o <= c->input_len && n <= c->input_len - o) return c->input_ptr + o;
    for (; *r < c->ext_regions_count; ++*r) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[*r];
        if (a >= e->vm_addr && a - e->vm_addr <= e->len && n <= e->len - (a - e->vm_addr)) return e->host_ptr + (a - e->vm_addr);
        if (e->vm_addr > a) break;
    }
    return NULL;
}
/* The walk trusts nothing: on input of another form it ends early, and then no inner call is made. */
static void kind_walk(const TrjittNativeCtx *c, KindWalk *b) {
    uint64_t r = 0ULL, n, len, a = TRJITT_KIND_INPUT_AT;
    if (b->looked) return;
    b->looked = 1; b->n_accounts = 0U; b->walked = 0;
    const uint8_t *p = kind_find(c, a, 8ULL, &r);
    if (!p) return;
    memcpy(&n, p, 8U);
    a += 8ULL;
    if (n > TRJITT_KIND_ACCOUNTS_MAX) return;
    for (uint64_t i = 0; i < n; i++) {
        if (!(p = kind_find(c, a, 8ULL, &r))) return;
        const uint64_t mark = p[0];
        len = 0ULL;
        if (mark == 0xFFU) {
            if (!(p = kind_find(c, a + 80ULL, 8ULL, &r))) return;
            memcpy(&len, p, 8U);
        }
        const uint64_t next = trjitt_kind_next_account(a, mark, len);
        if (next == 0ULL) return;
        if (mark == 0xFFU) { b->len_at[b->n_accounts] = a + 80ULL; b->len[b->n_accounts++] = len; }
        a = next;
    }
    b->end = a;
    b->walked = 1;
}
/* The lengths of the accounts' data as they are now. 0: not all were found. */
static int kind_lens(const TrjittNativeCtx *c, const KindWalk *b, uint64_t *lens) {
    uint64_t r = 0ULL;
    for (uint32_t i = 0; i < b->n_accounts; i++) {
        const uint8_t *p = kind_find(c, b->len_at[i], 8ULL, &r);
        if (!p) return 0;
        memcpy(&lens[i], p, 8U);
    }
    return b->walked;
}
static void kind_keep_zero(const KindStore *s, KindBefore *b, uint32_t region, uint64_t at, uint64_t len) {
    ((KindPart *)(void *)(s->bytes + b->parts))[b->n_parts++] = (KindPart){ .region = region, .zero = 1U, .at = at, .len = len };
}
/* Keep the input, before anything in it changes: the rooms behind the data are nearly all of it, and nearly always zero. `empty`: the host says that they are. */
static int kind_keep_input(const TrjittNativeCtx *c, KindStore *s, KindBefore *b) {
    const uint8_t *in = c->input_ptr;
    const uint64_t n = c->input_len;
    const KindWalk *w = b->walk;
    uint64_t from = 0ULL;
    if (b->in_kept) return 1;
    b->in_kept = 1;
    if (b->n_regions == 0U) b->n_lent = 0U;             /* it was the one thing lent, if it was */
    kind_walk(c, b->walk);
    if (b->n_regions == 0U) for (uint32_t i = 0; i < w->n_accounts; i++) {
        const uint64_t at = w->len_at[i] - TRJITT_KIND_INPUT_AT + 8ULL + w->len[i], end = (at + TRJITT_KIND_ROOM + 7ULL) & ~7ULL;
        if (end > n) break;
        if (!b->empty && !kind_all_zero(in + at, end - at)) continue;
        if (!kind_keep(s, b, KIND_INPUT, in, from, at - from)) return 0;
        kind_keep_zero(s, b, KIND_INPUT, at, end - at);
        from = end;
    }
    return kind_keep(s, b, KIND_INPUT, in, from, n - from);
}
/* Keep a region, once, before anything in it changes: before the store or the system call that does it, or before a call into another program, which may own an account
 * that this program may not write. A region that begins where an account's data ends begins with the room: it is
 * not kept if the host says that it is empty. To find out costs more than to keep it. */
static int kind_keep_region(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, uint32_t i) {
    KindRegion *g = kind_region(s, b) + i;
    if (g->done) return 1;
    g->done = 1U;
    if (g->lent) { g->lent = 0U; b->n_lent--; kind_table(s, b)[i].flags = TRJITT_EXT_REGION_WRITABLE; }
    const TrjittExtRegion *e = &c->ext_regions_ptr[i];
    uint64_t from = 0ULL;
    if (b->empty && e->len > TRJITT_KIND_ROOM) {
        const KindWalk *w = b->walk;
        uint32_t lo = 0U, hi = w->n_accounts;           /* the last account whose length lies before the region */
        while (lo < hi) { const uint32_t m = (lo + hi) / 2U; if (w->len_at[m] < e->vm_addr) lo = m + 1U; else hi = m; }
        if (lo && w->len_at[lo - 1U] + 8ULL + w->len[lo - 1U] == e->vm_addr) {
            kind_keep_zero(s, b, i, 0ULL, TRJITT_KIND_ROOM);
            from = TRJITT_KIND_ROOM;
        }
    }
    return kind_keep(s, b, i, e->host_ptr, from, e->len - from);
}
/* `n` bytes at `a` are about to be written. */
static int kind_keep_at(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, uint64_t a, uint64_t n) {
    if (a < TRJITT_KIND_INPUT_AT) return 1;
    if (a - TRJITT_KIND_INPUT_AT < c->input_len && !kind_keep_input(c, s, b)) return 0;
    for (uint32_t i = 0; i < b->n_regions && i < c->ext_regions_count; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if ((a - e->vm_addr < e->len || e->vm_addr - a < n) && !kind_keep_region(c, s, b, i)) return 0;
    }
    return 1;
}
static int kind_same_regions(const TrjittNativeCtx *c, const KindStore *s, const KindBefore *b) {
    const KindRegion *g = kind_region(s, b);
    if (c->ext_regions_count != b->n_regions) return 0;
    for (uint32_t i = 0; i < b->n_regions; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if (e->vm_addr != g[i].vm_addr || e->len != g[i].len || kind_writable(e) != g[i].writable) return 0;
    }
    return 1;
}
/* Small regions are kept now, large ones when they are written. */
static int kind_before(const TrjittNativeCtx *c, KindStore *s, KindBefore *b) {
    b->n_parts = b->n_regions = b->n_lent = 0U;
    b->in_kept = 0;
    if (c->ext_regions_count > 65536ULL) return 0;
    const uint32_t nr = (uint32_t)c->ext_regions_count;
    b->parts = kind_room(s, (2ULL * TRJITT_KIND_ACCOUNTS_MAX + 1ULL + 2ULL * nr) * sizeof(KindPart));
    if (b->parts == UINT64_MAX) return 0;
    b->regions = kind_room(s, nr * sizeof(KindRegion));
    if (b->regions == UINT64_MAX) return 0;
    b->table = kind_room(s, (nr ? nr : 1ULL) * sizeof(TrjittExtRegion));
    if (b->table == UINT64_MAX) return 0;
    b->n_regions = nr;
    if (nr == 0U && c->input_len > TRJITT_KIND_LEND_MIN) {
        /* the input as one region: it is written only through this entry until it is kept */
        *kind_table(s, b) = (TrjittExtRegion){ .vm_addr = TRJITT_KIND_INPUT_AT, .len = c->input_len, .host_ptr = c->input_wptr, .flags = TRJITT_EXT_REGION_COW };
        b->n_lent = 1U;
        return 1;
    }
    /* the code writes the input and small regions without a word, so the lengths are looked up now */
    if (!kind_keep_input(c, s, b)) return 0;
    const KindWalk *w = b->walk;
    uint64_t r = 0ULL;
    for (uint32_t i = 0, a = 0; i < nr; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        /* the stack and the heap may be listed too: those are cleared, not kept */
        int done = e->vm_addr < TRJITT_KIND_INPUT_AT;
        /* the data of an account that the instruction may not write: no called program may either */
        while (a < w->n_accounts && w->len_at[a] + 8ULL < e->vm_addr) a++;
        if (a < w->n_accounts && w->len_at[a] + 8ULL == e->vm_addr && !kind_writable(e)) {
            const uint8_t *p = kind_find(c, w->len_at[a] - 78ULL, 1ULL, &r);
            done |= p && *p == 0U;
        }
        const int lent = !done && e->flags == TRJITT_EXT_REGION_WRITABLE && e->len > TRJITT_KIND_LEND_MIN;
        kind_region(s, b)[i] = (KindRegion){ .vm_addr = e->vm_addr, .len = e->len, .writable = kind_writable(e), .done = (uint16_t)done, .lent = (uint16_t)lent };
        if (lent) b->n_lent++;
        else if ((e->flags & TRJITT_EXT_REGION_WRITABLE) && !kind_keep_region(c, s, b, i)) return 0;
    }
    return 1;
}
static void kind_put_back(TrjittNativeCtx *c, const KindStore *s, const KindBefore *b) {
    const KindPart *p = (const KindPart *)(const void *)(s->bytes + b->parts);
    const KindRegion *g = kind_region(s, b);
    for (uint32_t i = 0; i < b->n_parts; i++, p++) {
        uint8_t *to = c->input_wptr + p->at;
        if (p->region != KIND_INPUT) {
            const TrjittExtRegion *e = p->region < c->ext_regions_count ? &c->ext_regions_ptr[p->region] : NULL;
            /* an entry that the host has changed is the host's to put back; bytes that nobody has written are not written here, they may be shared */
            if (!e || e->vm_addr != g[p->region].vm_addr || e->len != g[p->region].len) continue;
            to = e->host_ptr + p->at;
            if (p->zero ? kind_all_zero(to, p->len) : !memcmp(to, s->bytes + p->kept, (size_t)p->len)) continue;
        }
        if (p->zero) memset(to, 0, (size_t)p->len); else memcpy(to, s->bytes + p->kept, (size_t)p->len);
    }
}

/* ---- what the code writes of the stack and the heap ---- */

/* Below `reach`, and what system calls wrote: from `lo` to `hi`. */
typedef struct { uint64_t reach, lo, hi; } KindDirty;
static void kind_dirty(KindDirty *d, uint64_t len, uint64_t a, uint64_t n) {
    const uint64_t at = a & 0xFFFFFFFFULL;
    if (at >= len || n == 0ULL || d->reach >= len) return;
    const uint64_t end = n < len - at ? at + n : len;
    if (at < d->lo) d->lo = at;
    if (end > d->hi) d->hi = end;
}
/* What a system call with this effect writes: at most two ranges, addresses and lengths. -1: anything. */
static int kind_writes(const TrjittNativeCtx *c, uint64_t effect, uint64_t w[4]) {
    int n = 0;
    if (!(effect & KIND_KNOWN)) return -1;
    for (uint64_t e = effect >> 4; e & 7ULL; e >>= 12) {
        const uint64_t len = (e >> 4) & 255ULL;
        w[2 * n] = c->regs[e & 7ULL];
        w[2 * n++ + 1] = e & 8ULL ? c->regs[len] : len;
    }
    return n;
}
static void kind_zero(uint8_t *p, uint64_t len, const KindDirty *d) {
    const uint64_t below = d->reach < len ? d->reach : len;
    memset(p, 0, (size_t)below);
    const uint64_t lo = d->lo > below ? d->lo : below, hi = d->hi < len ? d->hi : len;
    if (lo < hi) memset(p + lo, 0, (size_t)(hi - lo));
}

/* ---- running ---- */

/* Bytes of the stack and the heap as they were, where a run begins in the middle of the program's own (`kind_behind.h`). */
#define TRJITT_KIND_OWN_PARTS 512U
typedef struct { uint64_t at, len, kept; int heap; } KindOwnPart;
struct TrjittBehindHost;
/* `host`: who takes back what system calls leave with the host, or NULL; `mark`: what it gave before the first such call, if `told`. */
typedef struct { uint32_t n; int whole[2]; int told; const struct TrjittBehindHost *host; void *mark; KindOwnPart part[TRJITT_KIND_OWN_PARTS]; } KindOwn;
static int kind_own_call(TrjittNativeCtx *c, KindOwn *o, uint64_t effect);

typedef struct {
    trjitt_host_syscall_cb_t host; const TrjittKind *kind; KindBefore *before;
    KindOwn *own;                       /* NULL: the stack and the heap were zero */
    int inner, told;                    /* the host has made calls into other programs; has something that it cannot take back by itself */
    int open;                           /* all is kept and all of the stack and the heap counts as written: the code sees what the host sees */
    KindDirty stack, heap;
    const TrjittExtRegion *regions;     /* the host's, while the code sees others */
    uint64_t n_regions, stack_wlen, heap_wlen, input_wlen;
} TrjittKindRun;
/* Read at every system call of the code. Not `initial-exec`, which saves a call into the loader: one such variable takes all of the library's thread-local memory from the
 * few hundred bytes that glibc has to spare for libraries that come late, and `dlopen` of the library fails. */
static _Thread_local TrjittKindRun *trjitt_kind_now;

/* The context as the code sees it: checked stores to the stack and the heap end at `reach`, and what is lent calls back. `same`: the host has not touched
 * its table since the last time. 0: it is another one now. */
static int kind_show(TrjittNativeCtx *c, TrjittKindRun *run, int same) {
    const KindBefore *b = run->before;
    run->stack_wlen = c->stack_wlen; run->heap_wlen = c->heap_wlen;
    if (run->stack.reach < c->stack_wlen) c->stack_wlen = run->stack.reach;
    if (run->heap.reach < c->heap_wlen) c->heap_wlen = run->heap.reach;
    if (!b) return 1;
#ifdef TRJITT_KIND_CHECK
    if (run->open && (b->n_lent || run->stack.reach != UINT64_MAX || run->heap.reach != UINT64_MAX)) abort();
#endif
    run->regions = c->ext_regions_ptr; run->n_regions = c->ext_regions_count; run->input_wlen = c->input_wlen;
    if (b->n_lent == 0U) return 1;
    TrjittExtRegion *t = kind_table(t_kind_store, b);
    if (c->ext_regions_count != b->n_regions) return 0;
    if (b->n_regions == 0U) { c->input_wlen = 0ULL; c->ext_regions_count = 1ULL; }
    else if (!same) {
        const KindRegion *g = kind_region(t_kind_store, b);
        for (uint32_t i = 0; i < b->n_regions; i++) {
            t[i] = run->regions[i];
            if (!g[i].lent) continue;
            if (t[i].vm_addr != g[i].vm_addr || t[i].len != g[i].len || t[i].flags != TRJITT_EXT_REGION_WRITABLE) return 0;
            t[i].flags = TRJITT_EXT_REGION_COW;     /* with both flags a store is an error */
        }
    }
    c->ext_regions_ptr = t;
    return 1;
}
/* And as the host left it. */
static void kind_hide(TrjittNativeCtx *c, const TrjittKindRun *run) {
    c->stack_wlen = run->stack_wlen; c->heap_wlen = run->heap_wlen;
    if (run->before) { c->ext_regions_ptr = run->regions; c->ext_regions_count = run->n_regions; c->input_wlen = run->input_wlen; }
}

/* A call into another program, with zeros in the code's own words. Whatever it did that `innerSpec` does not allow stops the run. */
static int64_t trjitt_kind_inner(TrjittNativeCtx *c, TrjittKindRun *run) {
    const TrjittKind *k = run->kind;
    KindBefore *b = run->before;
    KindStore *s = t_kind_store;
    uint64_t lens[TRJITT_KIND_ACCOUNTS_MAX], now[TRJITT_KIND_ACCOUNTS_MAX];
    int fits = kind_keep_input(c, s, b) && kind_lens(c, b->walk, lens);
    for (uint32_t i = 0; i < b->n_regions && fits; i++) fits = kind_keep_region(c, s, b, i);
    if (!fits) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    const uint8_t *in = c->input_ptr;
    const uint64_t in_len = c->input_len;
    uint8_t kept[TRJITT_KIND_OWN_BYTES], *q = kept;
    for (uint64_t i = 0; i < k->n_own; i++) { uint8_t *o = c->stack_ptr + k->own[2U * i]; const size_t n = (size_t)k->own[2U * i + 1U]; memcpy(q, o, n); memset(o, 0, n); q += n; }
    run->inner = run->open = 1;
    const int64_t rc = run->host(c);
    q = kept;
    for (uint64_t i = 0; i < k->n_own; i++) { const size_t n = (size_t)k->own[2U * i + 1U]; memcpy(c->stack_ptr + k->own[2U * i], q, n); q += n; }
    fits = c->input_ptr == in && c->input_len == in_len && kind_same_regions(c, s, b) && kind_lens(c, b->walk, now) && !memcmp(lens, now, b->walk->n_accounts * sizeof(lens[0]));
    if (!fits && c->exit_code == TRJITT_HOST_EXIT_OK) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return rc;
}

/* A store that called back. 1: to something lent, which is kept now, and the store may go on; -1: near something lent, where the host's table has nothing; 0: the host's. */
static int kind_lent(TrjittNativeCtx *c, TrjittKindRun *run) {
    KindBefore *b = run->before;
    KindStore *s = t_kind_store;
    const uint64_t a = c->fault_vaddr;
    if (!b || b->n_lent == 0U) return 0;
    if (b->n_regions == 0U) {
        if (a - TRJITT_KIND_INPUT_AT >= c->input_len || c->fault_len > c->input_len - (a - TRJITT_KIND_INPUT_AT) || !kind_keep_input(c, s, b)) return -1;
        return 1;
    }
    const KindRegion *g = kind_region(s, b);
    uint32_t lo = 0U, hi = b->n_regions;                /* the last entry that begins at `a` or below */
    while (lo < hi) { const uint32_t m = (lo + hi) / 2U; if (g[m].vm_addr <= a) lo = m + 1U; else hi = m; }
    if (lo == 0U || !g[lo - 1U].lent) return 0;
    g += lo - 1U;
    return a - g->vm_addr < g->len && c->fault_len <= g->len - (a - g->vm_addr) && kind_keep_region(c, s, b, lo - 1U) ? 1 : -1;
}

/* The host answers with the program's units, which are in their word. */
static int64_t kind_metered(TrjittNativeCtx *c, TrjittKindRun *run, int invokes) {
    uint8_t *word = c->stack_ptr + run->kind->units;
    const int64_t own = c->cu;
    int64_t cu;
    memcpy(&cu, word, 8U);
    if (cu < 0) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    c->cu = cu;
    const int64_t rc = invokes ? trjitt_kind_inner(c, run) : run->host(c);
    cu = c->cu;
    memcpy(word, &cu, 8U);
    c->cu = own;
    return rc;
}

/* A system call of code that keeps a journal: there is no copy to make and no table to change. What `trjitt_kind_syscall` does below, for that case alone. */
static int64_t kind_call_journaled(TrjittNativeCtx *c, TrjittKindRun *run) {
    const uint64_t stack_wlen = c->stack_wlen, heap_wlen = c->heap_wlen;
    c->stack_wlen = run->stack_wlen; c->heap_wlen = run->heap_wlen;
    const uint64_t effect = trjitt_kind_call_effect(c->syscall_id);
    if (run->own && !kind_own_call(c, run->own, effect)) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; c->stack_wlen = stack_wlen; c->heap_wlen = heap_wlen; return 0; }
    if (!(effect & KIND_KNOWN)) run->stack.reach = run->heap.reach = UINT64_MAX;
    else for (uint64_t e = effect >> 4; e & 7ULL; e >>= 12) {
        const uint64_t len = (e >> 4) & 255ULL, a = c->regs[e & 7ULL], n = e & 8ULL ? c->regs[len] : len;
        if (a >> 32 == 2ULL) kind_dirty(&run->stack, c->stack_wlen, a, n);
        else if (a >> 32 == 3ULL) kind_dirty(&run->heap, c->heap_wlen, a, n);
    }
    if (!run->told) run->told = !(effect & KIND_QUIET);
    const int64_t rc = kind_metered(c, run, 0);
    run->stack_wlen = c->stack_wlen; run->heap_wlen = c->heap_wlen;
    if (run->stack.reach < c->stack_wlen) c->stack_wlen = run->stack.reach;
    if (run->heap.reach < c->heap_wlen) c->heap_wlen = run->heap.reach;
    /* unchanged for the host, but not for the code */
    if ((c->stack_wlen != stack_wlen || c->heap_wlen != heap_wlen) && c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) c->fault_kind = TRJITT_FAULT_NONE;
    return rc;
}

static int64_t trjitt_kind_syscall(TrjittNativeCtx *c) {
    TrjittKindRun *run = trjitt_kind_now;           /* a call may run other kinds on this thread */
    if (run->open) return c->fault_kind != TRJITT_FAULT_NONE ? run->host(c) : kind_metered(c, run, (trjitt_kind_call_effect(c->syscall_id) & KIND_INVOKES) != 0U);
    if (!run->before && c->fault_kind == TRJITT_FAULT_NONE) return kind_call_journaled(c, run);
    KindBefore *b = run->before;
    int64_t rc = 0;
    const TrjittExtRegion *const table = c->ext_regions_ptr;
    const uint64_t stack_wlen = c->stack_wlen, heap_wlen = c->heap_wlen;
    kind_hide(c, run);
    if (c->fault_kind != TRJITT_FAULT_NONE) {       /* a store to a region that is lent or still to be copied */
        const int lent = kind_lent(c, run);
        if (lent > 0) c->fault_kind = TRJITT_FAULT_NONE;
        else if (lent < 0 || (b && !kind_keep_at(c, t_kind_store, b, c->fault_vaddr, c->fault_len))) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        else rc = run->host(c);
        if (!kind_show(c, run, lent != 0)) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return rc;
    }
    const uint64_t effect = trjitt_kind_call_effect(c->syscall_id);
    const int invokes = b && (effect & KIND_INVOKES);
    if (run->own && !kind_own_call(c, run->own, effect)) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; (void)kind_show(c, run, 1); return 0; }
    const uint32_t lent = b ? b->n_lent : 0U;
    uint64_t w[4];
    const int n = kind_writes(c, effect, w);
    int ok = 1;
    if (n < 0) {
        /* what it writes of the accounts begins where one of its arguments points; a called program changes lengths on the stack and the heap too */
        run->stack.reach = run->heap.reach = UINT64_MAX;
        if (b && !invokes) for (int i = 1; i <= 5; i++) ok = ok && kind_keep_at(c, t_kind_store, b, c->regs[i], 1ULL);
    } else for (int i = 0; i < n; i++) {
        if (w[2 * i] >> 32 == 2ULL) kind_dirty(&run->stack, c->stack_wlen, w[2 * i], w[2 * i + 1]);
        else if (w[2 * i] >> 32 == 3ULL) kind_dirty(&run->heap, c->heap_wlen, w[2 * i], w[2 * i + 1]);
        if (b && w[2 * i + 1]) ok = ok && kind_keep_at(c, t_kind_store, b, w[2 * i], w[2 * i + 1]);
    }
    if (!ok) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; (void)kind_show(c, run, 1); return 0; }
    if (!run->told) run->told = !(effect & KIND_QUIET);
    rc = kind_metered(c, run, invokes);
    if (!kind_show(c, run, c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED)) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    /* unchanged for the host, but not for the code */
    if ((b && (b->n_lent != lent || c->ext_regions_ptr != table)) || c->stack_wlen != stack_wlen || c->heap_wlen != heap_wlen) if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED)
        c->fault_kind = TRJITT_FAULT_NONE;
    return rc;
}

/* Eight bytes of the accounts, and whether they may be written as they are. */
static uint8_t *kind_word(const TrjittNativeCtx *c, uint64_t a, int *may) {
    const uint64_t o = a - TRJITT_KIND_INPUT_AT;
    if (o < c->input_len && c->input_len - o >= 8ULL) { *may = c->input_wptr == c->input_ptr && c->input_wlen == c->input_len; return c->input_ptr + o; }
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if (a < e->vm_addr || a - e->vm_addr >= e->len || e->len - (a - e->vm_addr) < 8ULL) continue;
        *may = (e->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) == TRJITT_EXT_REGION_WRITABLE;
        return e->host_ptr + (a - e->vm_addr);
    }
    return NULL;
}
/* What `undoText` does (`Trjitt/Decompile/KindUndoText.lean`), the last pair first. 0: a word is not where it can be written; the program itself can go on from here. */
static int kind_undo(const TrjittKind *k, const TrjittNativeCtx *c) {
    const uint8_t *j = c->stack_ptr + (k->jnl - TRJITT_KIND_STACK_AT);
    for (uint64_t at = k->jnl_end - k->jnl; at != 0ULL;) {
        at -= 16ULL;
        uint64_t a;
        int may = 0;
        memcpy(&a, j + at, 8U);
        if (a == 0ULL) continue;
        uint8_t *p = a < TRJITT_KIND_INPUT_AT ? NULL : kind_word(c, a, &may);
        if (!p) return 0;
        if (!memcmp(p, j + at + 8U, 8U)) continue;      /* bytes that nobody has written may be shared */
        if (!may) return 0;
        memcpy(p, j + at + 8U, 8U);
    }
    return 1;
}
static int kind_undo_image(const TrjittKind *k, TrjittNativeCtx *c) {
    c->regs[1] = k->jnl_end;
    c->regs[2] = k->jnl;
    c->regs[10] = TRJITT_KIND_STACK_AT + 4096ULL;
    c->cu = TRJITT_KIND_UNITS;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE;
    return trjitt_host_exec(k->undo, c) == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL;
}
/* A checked store went past `reach`: the next run may go further. */
static int kind_farther(uint64_t *reach, uint64_t base, uint64_t len, const TrjittNativeCtx *c, const KindDirty *d, uint64_t step) {
    const uint64_t at = c->fault_vaddr - base;
    if (at >= len || c->fault_len > len - at || at + c->fault_len <= d->reach) return 0;
    uint64_t to = d->reach > step ? d->reach : step, old = __atomic_load_n(reach, __ATOMIC_RELAXED);
    while (to < at + c->fault_len) to *= 8ULL;
    while (old < to && !__atomic_compare_exchange_n(reach, &old, to, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
    return 1;
}
static void kind_clear(const TrjittKind *k, TrjittNativeCtx *c, const TrjittKindRun *run) {
    kind_zero(c->stack_wptr, c->stack_wlen, &run->stack);
    if (c->heap_wlen) kind_zero(c->heap_wptr, c->heap_wlen, &run->heap);
    if (run->stack.reach < TRJITT_KIND_STACK_LEN) for (uint64_t i = 0; i < TRJITT_KIND_LINES / 64ULL; i++)
        for (uint64_t l = k->lines[i]; l; l &= l - 1ULL) memset(c->stack_wptr + 64ULL * (64ULL * i + (uint64_t)__builtin_ctzll(l)), 0, 64U);
#ifdef TRJITT_KIND_CHECK
    if (!kind_all_zero(c->stack_wptr, c->stack_wlen) || (c->heap_wlen && !kind_all_zero(c->heap_wptr, c->heap_wlen))) abort();
#endif
}

/* Does this run start with the facts that the kind was made for? What `facts_held` asks for (`Trjitt/Decompile/KindSound.lean`), and with it `Starts.facts`. */
static int kind_facts(const TrjittKind *k, const TrjittNativeCtx *c) {
    const uint8_t *p = k->facts;
    uint64_t r = 0ULL, before = 0ULL, h[2];
    for (uint64_t i = 0; i < k->n_facts; i++, p += h[1]) {
        memcpy(h, p, sizeof(h));
        p += sizeof(h);
        if (h[0] < before) r = 0ULL;                    /* addresses rise, as a host names them */
        before = h[0];
        const uint8_t *m = kind_find(c, h[0], h[1], &r);
        if (!m || memcmp(m, p, (size_t)h[1])) return 0;
    }
    return 1;
}

/* `walk`: of the accounts as they are now, or not looked at yet. */
static int kind_exec(const TrjittKind *k, TrjittNativeCtx *c, uint32_t flags, KindWalk *walk) {
    if (!k || !c || c->cu < 0 || c->stack_ptr != c->stack_wptr || c->stack_len < TRJITT_KIND_STACK_LEN || c->stack_wlen < TRJITT_KIND_STACK_LEN ||
        !c->syscall_trampoline || (c->ext_regions_count == 0ULL && c->ext_regions_ptr != NULL)) return 0;
    if (k->solid && !kind_gaps(c)) return 0;
    if (k->n_facts && !(flags & TRJITT_KIND_FACTS_HOLD) && !kind_facts(k, c)) return 0;
    KindBefore before;
    KindStore *store = NULL;
    uint64_t used = 0ULL, regs[11];
    /* a host that lists the stack or the heap answers stores past `stack_wlen` and `heap_wlen` itself */
    int bounded = 1;
    for (uint64_t i = 0; i < c->ext_regions_count && c->ext_regions_ptr[i].vm_addr < TRJITT_KIND_INPUT_AT; i++) bounded &= !c->ext_regions_ptr[i].flags;
    memcpy(regs, c->regs, sizeof(regs));
    const int64_t cu = c->cu;
    const int lend = c->rodata_ptr == NULL;
    const uint64_t ro_len = c->rodata_len, ro_at = c->rodata_vaddr, halt_pc = c->halt_pc;
    const trjitt_host_syscall_cb_t host = c->syscall_trampoline;
    TrjittKindRun *const outer = trjitt_kind_now, run = { .host = host, .kind = k, .before = k->copy ? &before : NULL };
    TrjittKindRun *const now = &run;
    int again;
    do {
        again = 0;
        if (k->copy) {
            if (c->input_ptr != c->input_wptr || c->input_len != c->input_wlen || !(store = kind_store())) return 0;
            used = store->used;
            before.walk = walk; before.empty = (flags & TRJITT_KIND_EMPTY_ROOMS) != 0U;
            if (!kind_before(c, store, &before)) { kind_store_back(store, used); return 0; }
        }
        run.stack = (KindDirty){ .reach = bounded ? __atomic_load_n(&k->reach[0], __ATOMIC_RELAXED) : UINT64_MAX, .lo = UINT64_MAX };
        run.heap = (KindDirty){ .reach = bounded ? __atomic_load_n(&k->reach[1], __ATOMIC_RELAXED) : UINT64_MAX, .lo = UINT64_MAX };
        if (lend) { c->rodata_ptr = k->ro; c->rodata_len = k->ro_len; c->rodata_vaddr = k->ro_at; }
        trjitt_kind_now = now;
        c->syscall_trampoline = trjitt_kind_syscall;
        c->halt_pc = 0ULL;              /* no TRJITT_HOST_ANSWER_MEM: an image that answers a call itself takes the code's units for the program's, and nobody hears what it wrote */
        c->regs[3] = (uint64_t)cu;
        c->regs[10] = k->fp;
        /* the code takes some more instructions than the program where it asks and saves; far more than the program may take is a loop that will not hit */
        c->cu = cu < (TRJITT_KIND_UNITS - 65536LL) / 8 ? cu * 8 + 65536LL : TRJITT_KIND_UNITS;
        (void)kind_show(c, now, 0);
        const int64_t rc = trjitt_host_exec(k->code, c);
        if (!run.open) kind_hide(c, now);
        trjitt_kind_now = outer;
        c->syscall_trampoline = host;
        if (rc == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL) {
            memcpy(&c->regs[0], c->stack_ptr + k->ret, 8U);
            memcpy(&c->cu, c->stack_ptr + k->units, 8U);
            if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
            if (store) kind_store_back(store, used);
            return 1;
        }
        if (bounded && c->exit_code != TRJITT_HOST_EXIT_OK && c->fault_kind == TRJITT_FAULT_STORE_AV)
            again = kind_farther(&k->reach[0], TRJITT_KIND_STACK_AT, c->stack_wlen, c, &run.stack, 32768ULL) | kind_farther(&k->reach[1], 0x300000000ULL, c->heap_wlen, c, &run.heap, UINT64_MAX / 16ULL);
        again &= !run.told;             /* else the host has to know of this run */
        int undone = 1;
        if (store) {
            kind_put_back(c, store, &before);
            kind_store_back(store, used);
        } else undone = (!(flags & TRJITT_KIND_UNDO_IMAGE) && kind_undo(k, c)) || kind_undo_image(k, c);
        kind_clear(k, c, now);
        if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
        memcpy(c->regs, regs, sizeof(regs));
        c->cu = cu;
        c->halt_pc = halt_pc;
        c->exit_code = 0U;
        c->fault_kind = TRJITT_FAULT_NONE;
        c->fault_vaddr = 0ULL;
        c->fault_len = 0U;
        if (!undone) return -1;
    } while (again);
    return run.inner ? 2 : 0;
}
TRJITT_KIND_API int trjitt_kind_exec_with(const TrjittKind *k, TrjittNativeCtx *c, uint32_t flags) {
    if (k && k->forward) return -10;
    KindWalk walk;
    walk.looked = 0;
    return kind_exec(k, c, flags, &walk);
}
TRJITT_KIND_API int trjitt_kind_exec(const TrjittKind *k, TrjittNativeCtx *c) { return trjitt_kind_exec_with(k, c, 0U); }

TRJITT_KIND_API void trjitt_kind_free(TrjittKind *k) {
    if (!k) return;
    trjitt_host_free(k->code);
    trjitt_host_free(k->undo);
    free(k->ro);
    free(k->facts);
    free(k->reach);
    free(k);
}

TRJITT_KIND_API void trjitt_kind_stats(const TrjittKind *k, uint64_t out[6]) { if (k && out) memcpy(out, k->stats, sizeof(k->stats)); }

/* The images, and what of the stack and the heap the code may write: `dirty` is `Dirty.words` (`Trjitt/Decompile/KindKeep.lean`). */
static int64_t kind_code(TrjittKind *k, const uint8_t *text, uint64_t n, uint32_t version, const uint8_t *undo, uint64_t n_undo, const uint8_t *dirty) {
    if (!(k->reach = malloc(2U * sizeof(*k->reach)))) return -10;
    memcpy(k->reach, dirty, 16U);
    memcpy(k->lines, dirty + 16, sizeof(k->lines));
    /* `codeConfig` (`Trjitt/Decompile/KindSynth.lean`) */
    const TrjittHostConfig code_cfg = { .text_vaddr = TRJITT_HOST_DEFAULT_TEXT_VADDR, .max_call_depth = 64U, .stack_frame_size = 32768U };
    const TrjittHostConfig undo_cfg = { .text_vaddr = TRJITT_HOST_DEFAULT_TEXT_VADDR, .max_call_depth = 64U };
    return trjitt_host_compile_with_config(text, n, 0ULL, version, &code_cfg, &k->code) == 0 && trjitt_host_compile_with_config(undo, n_undo, 0ULL, 0U, &undo_cfg, &k->undo) == 0 ? 0 : -10;
}

extern lean_object *trjitt_cabi_keep_kind(lean_obj_arg elf, lean_obj_arg job);
extern lean_object *trjitt_cabi_keep_kind_code(
    lean_obj_arg code, lean_obj_arg ro, uint64_t entry_pc, uint32_t sbpf_ver,
    uint64_t text_vaddr, uint64_t ro_at, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_gaps, lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, lean_obj_arg job);
extern lean_object *trjitt_cabi_keep_forward_code(
    lean_obj_arg code, lean_obj_arg ro, uint64_t entry_pc, uint32_t sbpf_ver,
    uint64_t text_vaddr, uint64_t ro_at, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_gaps, lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, lean_obj_arg job);
extern lean_object *trjitt_cabi_undo_text(lean_obj_arg unit);

/* Takes `r`. `KeptKind.words`, or 0 and why there is none: then `out` is not looked at. */
static int64_t kind_decode_built(lean_object *r, TrjittKind **out, char *why, uint64_t n_why) {
    const uint8_t *p = lean_sarray_cptr(r);
    const uint64_t bytes = (uint64_t)lean_sarray_size(r);
    /* 1; version; the result's word, the units' word; the journal and its pairs; runs, steps, nodes, operations; the size of the text; the address
     * and the size of the read-only data; 1 if there has to be a copy, and 2 for `solid`; what r10 starts with; how many ranges are the code's own;
     * `Dirty.words`; the ranges' addresses and lengths; the text; the data */
    enum { DIRTY = 8U * (2U + TRJITT_KIND_LINES / 64U) };
    uint64_t h[16] = {0};
    memcpy(h, p, (size_t)(bytes < sizeof(h) ? bytes : sizeof(h)));
    if (h[0] != 1ULL) {
        if (why && n_why && bytes > 8ULL) {
            const uint64_t n = bytes - 8ULL < n_why - 1ULL ? bytes - 8ULL : n_why - 1ULL;
            memcpy(why, p + 8, (size_t)n);
            why[n] = '\0';
        }
        lean_dec_ref(r);
        return 1;
    }
    TrjittKind *k = calloc(1U, sizeof(*k));
    lean_object *u = trjitt_cabi_undo_text(lean_box(0));
    int64_t rc = k ? 0 : -10;
    if (k) {
        k->ret = h[2] - TRJITT_KIND_STACK_AT;
        k->units = h[3] - TRJITT_KIND_STACK_AT;
        k->jnl = h[4];
        k->jnl_end = h[4] + 16ULL * h[5];
        memcpy(k->stats, h + 6, 4U * 8U);
        k->stats[4] = h[10] / 8ULL;
        k->ro_at = h[11];
        k->ro_len = h[12];
        k->copy = (h[13] & 1ULL) != 0ULL;
        k->solid = (h[13] & 2ULL) != 0ULL;
        k->fp = h[14];
        k->n_own = h[15];
        uint64_t own = 0ULL;
        const uint8_t *dirty = p + sizeof(h), *ranges = dirty + DIRTY, *text = ranges + 16ULL * h[15];
        if (h[15] > TRJITT_KIND_OWN_MAX) rc = -10;
        else for (uint64_t i = 0; i < h[15]; i++) {
            memcpy(&k->own[2U * i], ranges + 16ULL * i, 16U);
            k->own[2U * i] -= TRJITT_KIND_STACK_AT;
            own += k->own[2U * i + 1U];
            if (own > TRJITT_KIND_OWN_BYTES || k->own[2U * i] + k->own[2U * i + 1U] > TRJITT_KIND_STACK_LEN) { rc = -10; break; }
        }
        if (k->jnl < TRJITT_KIND_STACK_AT || k->jnl_end > TRJITT_KIND_STACK_AT + TRJITT_KIND_STACK_LEN || k->jnl > k->jnl_end) rc = -10;
        k->ro = malloc((size_t)h[12] + 1U);
        if (k->ro) memcpy(k->ro, text + h[10], (size_t)h[12]);
        const uint8_t *facts = text + h[10] + h[12];
        const uint64_t n_facts = (uint64_t)(p + bytes - facts) - 8ULL;
        memcpy(&k->n_facts, facts, 8U);
        k->facts_bytes = n_facts;
        k->facts = malloc((size_t)n_facts + 1U);
        if (k->facts) memcpy(k->facts, facts + 8, (size_t)n_facts); else rc = -10;
        if (rc == 0) rc = k->ro ? kind_code(k, text, h[10], (uint32_t)h[1], lean_sarray_cptr(u), (uint64_t)lean_sarray_size(u), dirty) : -10;
        if (rc == 0) k->stats[5] = trjitt_host_code_len(k->code);
    }
    lean_dec(u);
    lean_dec_ref(r);
    if (rc != 0) { trjitt_kind_free(k); return rc; }
    *out = k;
    return 0;
}

TRJITT_KIND_API int64_t trjitt_kind_build(
    const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, TrjittKind **out, char *why, uint64_t n_why
) {
    if (!elf || !job || !out || n_job > (SIZE_MAX >> 4)) return -1;
    *out = NULL;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *r = trjitt_cabi_keep_kind(
        trjitt_mk_lean_byte_array(elf, (size_t)elf_len),
        trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U));
    return kind_decode_built(r, out, why, n_why);
}

TRJITT_KIND_API int64_t trjitt_kind_build_forward_with_registries(
    const uint8_t *code, uint64_t code_len,
    const uint8_t *rodata, uint64_t rodata_len, uint64_t rodata_vaddr,
    uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    const uint64_t *job, uint64_t n_job,
    TrjittKind **out, char *why, uint64_t n_why, uint64_t cut[2]
) {
    if (!code || !code_len || (code_len & 7ULL) != 0ULL || sbpf_ver > 3U ||
        (rodata_len != 0ULL && !rodata) ||
        (syscall_keys_count != 0ULL && !syscall_keys) ||
        (func_pairs_count != 0ULL && !func_keys_and_pcs) ||
        !job || !out || n_job > (SIZE_MAX >> 4)) {
        if (out) *out = NULL;
        return -1;
    }
    *out = NULL;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    uint64_t text_vaddr = cfg ? cfg->text_vaddr : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = cfg ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg && cfg->stack_frame_size != 0U) ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;
    lean_object *r = (cut ? trjitt_cabi_keep_forward_code : trjitt_cabi_keep_kind_code)(
        trjitt_mk_lean_byte_array(code, (size_t)code_len),
        trjitt_mk_lean_byte_array(rodata, (size_t)rodata_len),
        entry_pc, sbpf_ver, text_vaddr, rodata_vaddr,
        max_call_depth, stack_frame_size, enable_gaps,
        cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count),
        cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL),
        trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U));
    if (cut) {
        cut[0] = cut[1] = 0;
        lean_object *meta = lean_ctor_get(r, 0), *words = lean_ctor_get(r, 1);
        if (lean_sarray_size(meta) == 16U) memcpy(cut, lean_sarray_cptr(meta), 16U);
        lean_inc_ref(words);
        lean_dec_ref(r);
        r = words;
    }
    int64_t rc = kind_decode_built(r, out, why, n_why);
    if (!rc && cut && cut[1]) (*out)->forward = 1;
    return rc;
}

TRJITT_KIND_API int64_t trjitt_kind_build_with_registries(
    const uint8_t *code, uint64_t code_len,
    const uint8_t *rodata, uint64_t rodata_len, uint64_t rodata_vaddr,
    uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    const uint64_t *job, uint64_t n_job,
    TrjittKind **out, char *why, uint64_t n_why
) {
    return trjitt_kind_build_forward_with_registries(code, code_len, rodata, rodata_len, rodata_vaddr, entry_pc, sbpf_ver,
        cfg, syscall_keys, syscall_keys_count, func_keys_and_pcs, func_pairs_count, job, n_job, out, why, n_why, NULL);
}

TRJITT_KIND_API int trjitt_kind_export(const TrjittKind *k, TrjittKindExport *out) {
    if (!k || !out || !k->code || !k->reach) return -1;
    const uint8_t *code_ptr = trjitt_host_code_ptr(k->code);
    const uint64_t code_len = trjitt_host_code_len(k->code);
    if (!code_ptr || !code_len) return -10;
    memset(out, 0, sizeof(*out));
    out->code_ptr      = code_ptr;
    out->code_len      = code_len;
    out->ret_off       = k->ret;
    out->units_off     = k->units;
    out->jnl_vaddr     = k->jnl;
    out->jnl_end_vaddr = k->jnl_end;
    out->fp            = k->fp;
    out->stack_reach   = __atomic_load_n(&k->reach[0], __ATOMIC_RELAXED);
    out->heap_reach    = __atomic_load_n(&k->reach[1], __ATOMIC_RELAXED);
    memcpy(out->lines, k->lines, sizeof(out->lines));
    out->facts_ptr     = k->facts;
    out->facts_bytes   = k->facts_bytes;
    out->n_facts       = k->n_facts;
    out->copy          = k->copy;
    out->solid         = k->solid;
    return 0;
}
