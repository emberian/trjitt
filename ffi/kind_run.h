// SPDX-License-Identifier: Apache-2.0
/* Kinds of runs (`include/trjitt_kind.h`).
 *
 * Trusted here: the image runs on the memory the program would have, with a zeroed stack and heap; a system call sees the program's units, which are in a
 * word of the stack (`metered`, `Trjitt/Decompile/KindCode.lean`); after anything but a hit the undo image runs on the same memory; the results
 * are read from their words. What the two images do is proved: `kept_kind_sound` (`Trjitt/Decompile/KindKept.lean`).
 *
 * A program that calls others: the code keeps no journal then. Trusted here: all that may change of the accounts is kept before it does and put back after
 * anything but a hit (`KindBefore`); the host finds zeros in the code's own words of the stack while it makes such a call (`veiled`), as it would in the
 * program's; and a call that did more than `innerSpec` allows (`Trjitt/Decompile/KindHost.lean`) ends the run, which is a miss. A called program that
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

struct TrjittKind {
    TrjittHostProgram *code, *undo;
    uint64_t ret, units;                /* offsets on the stack */
    uint64_t jnl, jnl_end;              /* addresses */
    uint64_t fp;                        /* what r10 holds: the code's one frame is the 32 KiB below it */
    int copy;                           /* the program calls others: keep a copy, there is no journal */
    uint64_t n_own, own[2U * TRJITT_KIND_OWN_MAX];   /* the code's own words: offsets on the stack and lengths */
    uint64_t stats[6];
    uint8_t *ro;                        /* the program's read-only data, relocated */
    uint64_t ro_len, ro_at;
};

/* ---- what was there before ---- */

/* Bytes of the input, or of a region, that a miss puts back: from `kept` in the thread's store, or zeros. */
typedef struct { uint32_t region, zero; uint64_t at, len, kept; } KindPart;
typedef struct { uint64_t vm_addr, len; uint32_t writable, done; } KindRegion;  /* `done`: kept already, or nobody can change it */
typedef struct {
    uint64_t parts, regions;            /* offsets in the store */
    uint32_t n_parts, n_regions, n_accounts;
    int walked;                         /* the accounts' headers were found */
    uint64_t end;                       /* the address behind the accounts */
    uint64_t len_at[TRJITT_KIND_ACCOUNTS_MAX];      /* addresses of the lengths of their data */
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
static uint32_t kind_writable(const TrjittExtRegion *e) { return (e->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) != 0U; }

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
/* Where the runtime wrote the accounts. The walk trusts nothing: on input of another form it ends early, and then no inner call is made. */
static void kind_walk(const TrjittNativeCtx *c, KindBefore *b) {
    uint64_t r = 0ULL, n, len, a = TRJITT_KIND_INPUT_AT;
    const uint8_t *p = kind_find(c, a, 8ULL, &r);
    b->n_accounts = 0U; b->walked = 0;
    if (!p) return;
    memcpy(&n, p, 8U);
    a += 8ULL;
    if (n > TRJITT_KIND_ACCOUNTS_MAX) return;
    for (uint64_t i = 0; i < n; i++) {
        if (!(p = kind_find(c, a, 8ULL, &r))) return;
        if (p[0] != 0xFFU) { a += 8ULL; continue; }
        if (!(p = kind_find(c, a + 80ULL, 8ULL, &r))) return;
        memcpy(&len, p, 8U);
        if (len > (1ULL << 30)) return;
        b->len_at[b->n_accounts++] = a + 80ULL;
        a = ((a + 88ULL + len + TRJITT_KIND_ROOM + 7ULL) & ~7ULL) + 8ULL;
    }
    b->end = a;
    b->walked = 1;
}
/* The lengths of the accounts' data as they are now. 0: not all were found. */
static int kind_lens(const TrjittNativeCtx *c, const KindBefore *b, uint64_t *lens) {
    uint64_t r = 0ULL;
    for (uint32_t i = 0; i < b->n_accounts; i++) {
        const uint8_t *p = kind_find(c, b->len_at[i], 8ULL, &r);
        if (!p) return 0;
        memcpy(&lens[i], p, 8U);
    }
    return b->walked;
}
/* Keep the input: the rooms behind the data are nearly all of it, and nearly always zero. `empty`: the host says that they are. */
static int kind_keep_input(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, int empty) {
    const uint8_t *in = c->input_ptr;
    const uint64_t n = c->input_len;
    uint64_t from = 0ULL;
    if (c->ext_regions_count == 0ULL) for (uint32_t i = 0; i < b->n_accounts; i++) {
        const uint64_t l = b->len_at[i] - TRJITT_KIND_INPUT_AT;
        uint64_t len;
        memcpy(&len, in + l, 8U);
        const uint64_t at = l + 8ULL + len, end = (at + TRJITT_KIND_ROOM + 7ULL) & ~7ULL;
        if (end > n) break;
        if (!empty && !kind_all_zero(in + at, end - at)) continue;
        if (!kind_keep(s, b, KIND_INPUT, in, from, at - from)) return 0;
        ((KindPart *)(void *)(s->bytes + b->parts))[b->n_parts++] = (KindPart){ .region = KIND_INPUT, .zero = 1U, .at = at, .len = end - at };
        from = end;
    }
    return kind_keep(s, b, KIND_INPUT, in, from, n - from);
}
/* Keep a region, once. One that the program may not write is kept before a call into another program, which may own the account; one that is still to be copied when
 * it is written also before the store or the system call that does it. */
static int kind_keep_region(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, uint32_t i) {
    KindRegion *g = (KindRegion *)(void *)(s->bytes + b->regions) + i;
    if (g->done) return 1;
    g->done = 1U;       /* the store may move below */
    return kind_keep(s, b, i, c->ext_regions_ptr[i].host_ptr, 0ULL, c->ext_regions_ptr[i].len);
}
/* The regions that `a` lies in are about to be written. */
static int kind_keep_at(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, uint64_t a) {
    if (a < TRJITT_KIND_INPUT_AT) return 1;
    for (uint32_t i = 0; i < b->n_regions && i < c->ext_regions_count; i++)
        if (a - c->ext_regions_ptr[i].vm_addr < c->ext_regions_ptr[i].len && !kind_keep_region(c, s, b, i)) return 0;
    return 1;
}
static int kind_same_regions(const TrjittNativeCtx *c, const KindStore *s, const KindBefore *b) {
    const KindRegion *g = (const KindRegion *)(const void *)(s->bytes + b->regions);
    if (c->ext_regions_count != b->n_regions) return 0;
    for (uint32_t i = 0; i < b->n_regions; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if (e->vm_addr != g[i].vm_addr || e->len != g[i].len || kind_writable(e) != g[i].writable) return 0;
    }
    return 1;
}
static int kind_before(const TrjittNativeCtx *c, KindStore *s, KindBefore *b, int empty) {
    b->n_parts = b->n_regions = 0U;
    if (c->ext_regions_count > 65536ULL) return 0;
    const uint32_t nr = (uint32_t)c->ext_regions_count;
    kind_walk(c, b);
    b->parts = kind_room(s, (2ULL * b->n_accounts + 1ULL + nr) * sizeof(KindPart));
    if (b->parts == UINT64_MAX) return 0;
    b->regions = kind_room(s, nr * sizeof(KindRegion));
    if (b->regions == UINT64_MAX || !kind_keep_input(c, s, b, empty)) return 0;
    b->n_regions = nr;
    uint64_t r = 0ULL;
    for (uint32_t i = 0, a = 0; i < nr; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        /* the stack and the heap may be listed too: those are cleared, not kept */
        uint32_t done = e->vm_addr < TRJITT_KIND_INPUT_AT;
        /* the data of an account that the instruction may not write: no called program may either */
        while (a < b->n_accounts && b->len_at[a] + 8ULL < e->vm_addr) a++;
        if (a < b->n_accounts && b->len_at[a] + 8ULL == e->vm_addr && !kind_writable(e)) {
            const uint8_t *p = kind_find(c, b->len_at[a] - 78ULL, 1ULL, &r);
            done |= p && *p == 0U;
        }
        ((KindRegion *)(void *)(s->bytes + b->regions))[i] = (KindRegion){ .vm_addr = e->vm_addr, .len = e->len, .writable = kind_writable(e), .done = done };
        if ((e->flags & TRJITT_EXT_REGION_WRITABLE) && !kind_keep_region(c, s, b, i)) return 0;
    }
    return 1;
}
static void kind_put_back(TrjittNativeCtx *c, const KindStore *s, const KindBefore *b) {
    const KindPart *p = (const KindPart *)(const void *)(s->bytes + b->parts);
    const KindRegion *g = (const KindRegion *)(const void *)(s->bytes + b->regions);
    for (uint32_t i = 0; i < b->n_parts; i++, p++) {
        uint8_t *to = c->input_wptr;
        if (p->region != KIND_INPUT) {
            const TrjittExtRegion *e = p->region < c->ext_regions_count ? &c->ext_regions_ptr[p->region] : NULL;
            /* an entry that the host has changed is the host's to put back; bytes that nobody has written are not written here, they may be shared */
            if (!e || e->vm_addr != g[p->region].vm_addr || e->len != g[p->region].len || !memcmp(e->host_ptr, s->bytes + p->kept, (size_t)p->len)) continue;
            to = e->host_ptr;
        }
        if (p->zero) memset(to + p->at, 0, (size_t)p->len); else memcpy(to + p->at, s->bytes + p->kept, (size_t)p->len);
    }
}

typedef struct { trjitt_host_syscall_cb_t host; const TrjittKind *kind; KindBefore *before; int inner; } TrjittKindRun;
static _Thread_local TrjittKindRun trjitt_kind_now;

/* sol_invoke_signed_c, sol_invoke_signed_rust (`invokes`, `Trjitt/Decompile/KindHost.lean`) */
static int trjitt_kind_invokes(uint32_t id) { return id == 0xa22b9c85U || id == 0xd7449092U; }

/* A call into another program, with zeros in the code's own words. Whatever it did that `innerSpec` does not allow stops the run. */
static int64_t trjitt_kind_inner(TrjittNativeCtx *c, const TrjittKind *k, KindBefore *b, trjitt_host_syscall_cb_t host) {
    KindStore *s = t_kind_store;
    uint64_t lens[TRJITT_KIND_ACCOUNTS_MAX], now[TRJITT_KIND_ACCOUNTS_MAX];
    int fits = kind_lens(c, b, lens);
    for (uint32_t i = 0; i < b->n_regions && fits; i++) fits = kind_keep_region(c, s, b, i);
    if (!fits) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    const uint8_t *in = c->input_ptr;
    const uint64_t in_len = c->input_len;
    uint8_t kept[TRJITT_KIND_OWN_BYTES], *q = kept;
    for (uint64_t i = 0; i < k->n_own; i++) { uint8_t *o = c->stack_ptr + k->own[2U * i]; const size_t n = (size_t)k->own[2U * i + 1U]; memcpy(q, o, n); memset(o, 0, n); q += n; }
    trjitt_kind_now.inner = 1;
    const int64_t rc = host(c);
    q = kept;
    for (uint64_t i = 0; i < k->n_own; i++) { const size_t n = (size_t)k->own[2U * i + 1U]; memcpy(c->stack_ptr + k->own[2U * i], q, n); q += n; }
    fits = c->input_ptr == in && c->input_len == in_len && kind_same_regions(c, s, b) && kind_lens(c, b, now) && !memcmp(lens, now, b->n_accounts * sizeof(lens[0]));
    if (!fits && c->exit_code == TRJITT_HOST_EXIT_OK) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return rc;
}

static int64_t trjitt_kind_syscall(TrjittNativeCtx *c) {
    const TrjittKindRun run = trjitt_kind_now;      /* a call may run other kinds on this thread */
    if (c->fault_kind != TRJITT_FAULT_NONE) {       /* a store to a copy-on-write region */
        if (run.before && !kind_keep_at(c, t_kind_store, run.before, c->fault_vaddr)) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
        return run.host(c);
    }
    /* what a system call writes begins where one of its arguments points */
    if (run.before && run.before->n_regions) for (int i = 1; i <= 5; i++)
        if (!kind_keep_at(c, t_kind_store, run.before, c->regs[i])) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    const TrjittKind *k = run.kind;
    uint8_t *word = c->stack_ptr + k->units;
    const int64_t own = c->cu;
    int64_t cu;
    memcpy(&cu, word, 8U);
    if (cu < 0) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    c->cu = cu;
    const int64_t rc = run.before && trjitt_kind_invokes(c->syscall_id) ? trjitt_kind_inner(c, k, run.before, run.host) : run.host(c);
    cu = c->cu;
    memcpy(word, &cu, 8U);
    c->cu = own;
    return rc;
}

TRJITT_KIND_API int trjitt_kind_exec_with(const TrjittKind *k, TrjittNativeCtx *c, uint32_t flags) {
    if (!k || !c || c->cu < 0 || c->stack_ptr != c->stack_wptr || c->stack_len < TRJITT_KIND_STACK_LEN || c->stack_wlen < TRJITT_KIND_STACK_LEN ||
        !c->syscall_trampoline || (c->ext_regions_count == 0ULL && c->ext_regions_ptr != NULL)) return 0;
    KindBefore before;
    KindStore *store = NULL;
    uint64_t used = 0ULL;
    if (k->copy) {
        if (c->input_ptr != c->input_wptr || c->input_len != c->input_wlen || !(store = kind_store())) return 0;
        used = store->used;
        if (!kind_before(c, store, &before, (flags & TRJITT_KIND_EMPTY_ROOMS) != 0U)) { kind_store_back(store, used); return 0; }
    }
    uint64_t regs[11];
    memcpy(regs, c->regs, sizeof(regs));
    const int64_t cu = c->cu;
    const int lend = c->rodata_ptr == NULL;
    const uint64_t ro_len = c->rodata_len, ro_at = c->rodata_vaddr;
    if (lend) { c->rodata_ptr = k->ro; c->rodata_len = k->ro_len; c->rodata_vaddr = k->ro_at; }
    const TrjittKindRun outer = trjitt_kind_now;
    const trjitt_host_syscall_cb_t host = c->syscall_trampoline;
    trjitt_kind_now = (TrjittKindRun){ .host = host, .kind = k, .before = k->copy ? &before : NULL };
    c->syscall_trampoline = trjitt_kind_syscall;
    c->regs[3] = (uint64_t)cu;
    c->regs[10] = k->fp;
    /* the code takes some more instructions than the program where it asks and saves; far more than the program may take is a loop that will not hit */
    c->cu = cu < (TRJITT_KIND_UNITS - 65536LL) / 8 ? cu * 8 + 65536LL : TRJITT_KIND_UNITS;
    const int64_t rc = trjitt_host_exec(k->code, c);
    const int inner = trjitt_kind_now.inner;
    trjitt_kind_now = outer;
    c->syscall_trampoline = host;
    if (rc == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL) {
        memcpy(&c->regs[0], c->stack_ptr + k->ret, 8U);
        memcpy(&c->cu, c->stack_ptr + k->units, 8U);
        if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
        if (store) kind_store_back(store, used);
        return 1;
    }
    int undone = 1;
    if (store) {
        kind_put_back(c, store, &before);
        kind_store_back(store, used);
    } else {
        c->regs[1] = k->jnl_end;
        c->regs[2] = k->jnl;
        c->regs[10] = TRJITT_KIND_STACK_AT + 4096ULL;
        c->cu = TRJITT_KIND_UNITS;
        c->exit_code = 0U;
        c->fault_kind = TRJITT_FAULT_NONE;
        undone = trjitt_host_exec(k->undo, c) == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL;
    }
    memset(c->stack_wptr, 0, (size_t)c->stack_wlen);
    if (c->heap_wlen) memset(c->heap_wptr, 0, (size_t)c->heap_wlen);
    if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
    memcpy(c->regs, regs, sizeof(regs));
    c->cu = cu;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE;
    c->fault_vaddr = 0ULL;
    c->fault_len = 0U;
    return !undone ? -1 : inner ? 2 : 0;
}
TRJITT_KIND_API int trjitt_kind_exec(const TrjittKind *k, TrjittNativeCtx *c) { return trjitt_kind_exec_with(k, c, 0U); }

TRJITT_KIND_API void trjitt_kind_free(TrjittKind *k) {
    if (!k) return;
    trjitt_host_free(k->code);
    trjitt_host_free(k->undo);
    free(k->ro);
    free(k);
}

TRJITT_KIND_API void trjitt_kind_stats(const TrjittKind *k, uint64_t out[6]) { if (k && out) memcpy(out, k->stats, sizeof(k->stats)); }

extern lean_object *trjitt_cabi_keep_kind(lean_obj_arg elf, lean_obj_arg job);
extern lean_object *trjitt_cabi_undo_text(lean_obj_arg unit);

TRJITT_KIND_API int64_t trjitt_kind_build(
    const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, TrjittKind **out, char *why, uint64_t n_why
) {
    if (!elf || !job || !out || n_job > (SIZE_MAX >> 4)) return -1;
    *out = NULL;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *r = trjitt_cabi_keep_kind(trjitt_mk_lean_byte_array(elf, (size_t)elf_len), trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U));
    const uint8_t *p = lean_sarray_cptr(r);
    const uint64_t bytes = (uint64_t)lean_sarray_size(r);
    /* 1; version; the result's word, the units' word; the journal and its pairs; runs, steps, nodes, operations; the size of the text; the address
     * and the size of the read-only data; 1 if there has to be a copy; what r10 starts with; how many ranges are the code's own, their addresses and lengths; the text; the data */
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
        k->copy = h[13] != 0ULL;
        k->fp = h[14];
        k->n_own = h[15];
        uint64_t own = 0ULL;
        const uint8_t *text = p + sizeof(h) + 16ULL * h[15];
        if (h[15] > TRJITT_KIND_OWN_MAX) rc = -10;
        else for (uint64_t i = 0; i < h[15]; i++) {
            memcpy(&k->own[2U * i], p + sizeof(h) + 16ULL * i, 16U);
            k->own[2U * i] -= TRJITT_KIND_STACK_AT;
            own += k->own[2U * i + 1U];
            if (own > TRJITT_KIND_OWN_BYTES || k->own[2U * i] + k->own[2U * i + 1U] > TRJITT_KIND_STACK_LEN) { rc = -10; break; }
        }
        k->ro = malloc((size_t)h[12] + 1U);
        if (k->ro) memcpy(k->ro, text + h[10], (size_t)h[12]);
        /* the memory layout of the program's version: read-only data at 0 from version 3 on */
        const TrjittHostConfig code_cfg = { .text_vaddr = h[1] == 3ULL ? 0ULL : 0x100000000ULL, .max_call_depth = 64U, .stack_frame_size = 32768U };
        const TrjittHostConfig undo_cfg = { .text_vaddr = 0x100000000ULL, .max_call_depth = 64U };
        if (rc != 0 || !k->ro || trjitt_host_compile_with_config(text, h[10], 0ULL, (uint32_t)h[1], &code_cfg, &k->code) != 0 ||
            trjitt_host_compile_with_config(lean_sarray_cptr(u), (uint64_t)lean_sarray_size(u), 0ULL, 0U, &undo_cfg, &k->undo) != 0) rc = -10;
        else k->stats[5] = trjitt_host_code_len(k->code);
    }
    lean_dec(u);
    lean_dec_ref(r);
    if (rc != 0) { trjitt_kind_free(k); return rc; }
    *out = k;
    return 0;
}
