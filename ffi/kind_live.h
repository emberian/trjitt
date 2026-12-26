// SPDX-License-Identifier: Apache-2.0
/* Kinds that a program makes for itself (`trjitt_host_enable_kinds`, `include/trjitt_kind.h`).
 *
 * A table of keys, one key for each kind of call. A key goes through these states: it LEARNS from its first runs, which are copied before they run; a few
 * threads for all programs BUILD its code; a TRIAL times the code against the program's own image; then it is ON or OFF. The way of a call through
 * the table takes no lock. Whoever has set a key's `busy` flag owns its learning runs, and only the owner changes them; the flag goes with the job to the
 * building thread and back. A kind that a better one replaces stays until the table goes, so a call may still be in it.
 *
 * What is right about a hit is right for any choice made here: this file only decides whether `trjitt_kind_exec` is asked. */

enum { LIVE_LEARN = 0, LIVE_BUILD, LIVE_TRIAL, LIVE_ON, LIVE_OFF };
enum { LIVE_WORKERS = 4 /* so that a kind that takes long does not keep the others */, LIVE_TRIAL_RUNS = 64, LIVE_RUNS_MAX = 8, LIVE_KINDS_MAX = 1024, LIVE_SAMPLED = 16, LIVE_WINDOW = 256 };
#ifndef LIVE_FASTER
#define LIVE_FASTER 97ULL                          /* a kind may take so many hundredths of the image's time; a test takes any */
#endif
#define LIVE_WORKER_STACK ((size_t)512U << 20)   /* the builder recurses along the program's ways; pages are taken when they are touched */

typedef struct { uint8_t *bytes; uint64_t n_bytes; uint64_t r2, units, input_len, heap_len, n_ext; } LiveRun; /* `bytes`: the run's words of the job */

typedef struct {
    uint64_t key;                       /* 0: free */
    TrjittKind *kind;
    uint32_t state, busy;
    uint32_t misses, calls;             /* since the last trial; `calls` in steps of LIVE_SAMPLED */
    uint32_t turn, done, taken[2];
    uint32_t ns[2][LIVE_TRIAL_RUNS];    /* a trial: the program, the kind (with the program's run behind a miss) */
    uint32_t trial_ns[2];               /* what it came to, for one call */
    uint32_t reason, tries, n_runs, fresh, builds, build_ms;
    LiveRun runs[LIVE_RUNS_MAX];
    TrjittKind *old[LIVE_RUNS_MAX];
    char why[96];
} LiveKey;

struct TrjittLive {
    TrjittKindsConfig cfg;
    uint8_t *elf;
    uint64_t elf_len;
    uint8_t *sysvars;                   /* as words of a job */
    uint64_t n_sysvars, sysvar_bytes;
    uint32_t refs, closed, jobs, n_keys, mask;
    uint64_t tried, misses, plain;      /* calls of keys that are on, and of the image alone: in steps of LIVE_SAMPLED */
    LiveKey keys[];
};
typedef struct TrjittLive TrjittLive;

typedef struct LiveJob { struct LiveJob *next; TrjittLive *live; LiveKey *key; } LiveJob;
static struct { pthread_mutex_t lock; pthread_cond_t work, idle; LiveJob *first, *last; int workers, waiting; } g_live = {
    PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, PTHREAD_COND_INITIALIZER, NULL, NULL, 0, 0 };

/* What called programs did in a learning run, as `rdJob` wants it. `open`: the last call still lacks what it returned as data. The library cannot ask the host for that, but
 * it matters only if the program does, and then the answer passes by here (`live_returned`). */
enum { LIVE_RETURN_MOST = 1024, LIVE_SYSVARS = 4, LIVE_SYSVAR_MOST = 1024 };
#define SYS_GET_RETURN_DATA 0x5d2245e4U
#define SYS_GET_CLOCK 0xd56b5fe9U
#define SYS_GET_SYSVAR 0x13c1b505U
typedef struct { uint8_t *bytes; uint64_t n, room; uint64_t calls; int lost, open; uint64_t returned; uint8_t id[32], data[LIVE_RETURN_MOST];
    struct { uint8_t id[32], bytes[LIVE_SYSVAR_MOST]; uint64_t len; } saw[LIVE_SYSVARS]; uint32_t n_saw; } LiveCalls;     /* `saw`: sysvars, from their start on, as the run read them */
static _Thread_local struct { trjitt_host_syscall_cb_t host; uint32_t effects; uint32_t tick; LiveCalls *calls; } t_live;

static uint64_t live_now(void) {
#ifdef __APPLE__
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);     /* CLOCK_MONOTONIC counts microseconds there */
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
#endif
}
#define LIVE_GET(p) __atomic_load_n(&(p), __ATOMIC_ACQUIRE)
#define LIVE_SET(p, v) __atomic_store_n(&(p), (v), __ATOMIC_RELEASE)
#define LIVE_ADD(p, v) __atomic_fetch_add(&(p), (v), __ATOMIC_ACQ_REL)

static void live_drop_runs(LiveKey *k) {
    for (uint32_t i = 0; i < k->n_runs; i++) free(k->runs[i].bytes);
    k->n_runs = k->fresh = 0U;
}

static void live_unref(TrjittLive *v) {
    if (LIVE_ADD(v->refs, (uint32_t)-1) != 1U) return;
    for (uint32_t i = 0; i <= v->mask; i++) {
        LiveKey *k = &v->keys[i];
        live_drop_runs(k);
        trjitt_kind_free(k->kind);
        for (uint32_t j = 0; j < LIVE_RUNS_MAX; j++) trjitt_kind_free(k->old[j]);
    }
    free(v->elf); free(v->sysvars); free(v);
}

/* ---- what kind of call it is ---- */

extern uint64_t trjitt_kind_key(uint64_t tag, uint64_t len, uint64_t accounts);        /* `callKey`, `Trjitt/Decompile/KindInput.lean`; never 0 */
/* The first eight bytes of the instruction, how long it is, roughly, and how many accounts there are: code for one number of accounts misses on another. How long the
 * accounts' data are is left to the kinds: of 3,000 recorded runs a sixth fewer would find a key that has learned already. 0: not found. Nothing here is trusted: a
 * wrong key only makes a kind miss. A runtime that gives the address of the instruction in `r2` saves the walk; else `w` has it for the kind. */
static uint64_t live_key(const TrjittNativeCtx *c, uint32_t tag_bytes, KindWalk *w) {
    uint64_t a = c->regs[2], r = 0ULL, len = 0ULL, tag = 0ULL, n = 0ULL;
    const uint8_t *p = kind_find(c, TRJITT_KIND_INPUT_AT, 8ULL, &r);
    if (!p) return 0ULL;
    memcpy(&n, p, 8U);
    r = 0ULL;
    p = a >= TRJITT_KIND_INPUT_AT + 8ULL ? kind_find(c, a - 8ULL, 8ULL, &r) : NULL;
    if (!p) {
        kind_walk(c, w);
        r = 0ULL;
        if (!w->walked || !(p = kind_find(c, w->end, 8ULL, &r))) return 0ULL;
        a = w->end + 8ULL;
    }
    memcpy(&len, p, 8U);
    if (!(p = kind_find(c, a, len, &r))) return 0ULL;
    memcpy(&tag, p, len < tag_bytes ? (size_t)len : tag_bytes);
    return trjitt_kind_key(tag, len, n);
}

static LiveKey *live_find(TrjittLive *v, uint64_t key) {
    uint32_t i = (uint32_t)(key >> 32) & v->mask;
    for (;; i = (i + 1U) & v->mask) {               /* there are always free places */
        uint64_t have = LIVE_GET(v->keys[i].key);
        if (have == key) return &v->keys[i];
        if (have != 0ULL) continue;
        if (LIVE_GET(v->n_keys) >= v->cfg.max_kinds) return NULL;
        if (LIVE_ADD(v->n_keys, 1U) >= v->cfg.max_kinds) { (void)LIVE_ADD(v->n_keys, (uint32_t)-1); return NULL; }
        if (__atomic_compare_exchange_n(&v->keys[i].key, &have, key, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return &v->keys[i];
        (void)LIVE_ADD(v->n_keys, (uint32_t)-1);
        if (have == key) return &v->keys[i];
    }
}

/* The start that the theorem is about, as far as registers and lengths show it. That the stack and the heap are zero is the host's promise. */
static int live_suits(const TrjittNativeCtx *c) {
    const uint64_t *r = c->regs;
    return (r[0] | r[3] | r[4] | r[5] | r[6] | r[7] | r[8] | r[9]) == 0ULL && r[1] == 0x400000000ULL && r[10] == 0x200001000ULL && c->cu >= 0 &&
        c->input_ptr && c->syscall_trampoline && c->stack_len == TRJITT_KIND_STACK_LEN && c->stack_wlen == TRJITT_KIND_STACK_LEN && c->stack_ptr == c->stack_wptr &&
        c->heap_ptr == c->heap_wptr && c->heap_len == c->heap_wlen && (c->ext_regions_count != 0ULL || c->ext_regions_ptr == NULL);
}

/* ---- learning ---- */

static uint8_t *live_calls_room(LiveCalls *q, uint64_t n) {
    if (q->n + n > q->room) {
        const uint64_t room = (q->n + n) * 2ULL + 256ULL;
        uint8_t *b = realloc(q->bytes, (size_t)room);
        if (!b) { q->lost = 1; return NULL; }
        q->bytes = b; q->room = room;
    }
    uint8_t *p = q->bytes + q->n;
    q->n += n;
    return p;
}
static int live_calls_range(LiveCalls *q, uint64_t at, const uint8_t *was, const uint8_t *is, uint64_t len, uint64_t *ranges) {
    for (uint64_t i = 0; i < len;) {
        const uint64_t w = len - i < 8ULL ? len - i : 8ULL;
        if (!memcmp(was + i, is + i, (size_t)w)) { i += w; continue; }
        uint64_t e = i + w;
        while (e < len) { const uint64_t v = len - e < 8ULL ? len - e : 8ULL; if (!memcmp(was + e, is + e, (size_t)v)) break; e += v; }
        const uint64_t h[2] = { at + i, e - i }, pad = (e - i + 7ULL) & ~7ULL;
        uint8_t *p = live_calls_room(q, 16ULL + pad);
        if (!p) return 0;
        memcpy(p, h, sizeof(h)); memset(p + 16, 0, (size_t)pad); memcpy(p + 16, is + i, (size_t)(e - i));
        ++*ranges; i = e;
    }
    return 1;
}
static void live_calls_close(LiveCalls *q) {
    if (!q->open) return;
    q->open = 0;
    const uint64_t pad = (q->returned + 7ULL) & ~7ULL;
    uint8_t *p = live_calls_room(q, 40ULL + pad);
    if (!p) return;
    memcpy(p, q->id, 32U); memcpy(p + 32, &q->returned, 8U); memset(p + 40, 0, (size_t)pad); memcpy(p + 40, q->data, (size_t)q->returned);
}
static const uint8_t *live_at(const TrjittNativeCtx *c, uint64_t a, uint64_t n) {
    const uint64_t o = a & 0xFFFFFFFFULL;
    uint64_t r = 0ULL;
    if (a >> 32 == 2ULL) return o <= c->stack_len && n <= c->stack_len - o ? c->stack_ptr + o : NULL;
    if (a >> 32 == 3ULL) return o <= c->heap_len && n <= c->heap_len - o ? c->heap_ptr + o : NULL;
    if (a >= TRJITT_KIND_INPUT_AT) return kind_find(c, a, n, &r);
    return c->rodata_ptr && a >= c->rodata_vaddr && a - c->rodata_vaddr <= c->rodata_len && n <= c->rodata_len - (a - c->rodata_vaddr) ? c->rodata_ptr + (a - c->rodata_vaddr) : NULL;
}
/* The program has asked for the return data: `buffer`, `room`, `id` as it gave them, the length in `r0`. A first question with no room is only for the length. */
static void live_returned(LiveCalls *q, const TrjittNativeCtx *c, uint64_t buffer, uint64_t room, uint64_t id) {
    const uint64_t n = c->regs[0];
    if (!q->open || c->exit_code != TRJITT_HOST_EXIT_OK || n == 0ULL) return;
    if (n > LIVE_RETURN_MOST) { q->lost = 1; return; }
    if (room < n) return;
    const uint8_t *b = live_at(c, buffer, n), *p = live_at(c, id, 32ULL);
    if (!b || !p) { q->lost = 1; return; }
    memcpy(q->data, b, (size_t)n); memcpy(q->id, p, 32U); q->returned = n;
}
/* The run has read `n` bytes at `off` of a sysvar, and they are at `to`. The clock is another one in every block, and what a program does with an account depends on whether
 * it was written before "now": with a clock older than the run a kind learns ways that no run goes. */
static void live_saw(LiveCalls *q, const TrjittNativeCtx *c, const uint8_t id[32], uint64_t to, uint64_t off, uint64_t n) {
    uint32_t i = 0U;
    while (i < q->n_saw && memcmp(q->saw[i].id, id, 32U)) i++;
    const uint8_t *b = live_at(c, to, n);
    if (!b || i == LIVE_SYSVARS || off > LIVE_SYSVAR_MOST || n > LIVE_SYSVAR_MOST - off || off > (i < q->n_saw ? q->saw[i].len : 0ULL)) return;
    if (i == q->n_saw) { memcpy(q->saw[i].id, id, 32U); q->saw[i].len = 0ULL; q->n_saw++; }
    memcpy(q->saw[i].bytes + off, b, (size_t)n);
    if (off + n > q->saw[i].len) q->saw[i].len = off + n;
}
static void live_saw_close(LiveCalls *q) {
    uint8_t *p = live_calls_room(q, 8ULL);
    const uint64_t n = q->n_saw;
    if (p) memcpy(p, &n, 8U);
    for (uint32_t i = 0; i < q->n_saw && !q->lost; i++) {
        const uint64_t len = q->saw[i].len, pad = (len + 7ULL) & ~7ULL;
        if (!(p = live_calls_room(q, 40ULL + pad))) return;
        memcpy(p, q->saw[i].id, 32U); memcpy(p + 32, &len, 8U); memset(p + 40, 0, (size_t)pad); memcpy(p + 40, q->saw[i].bytes, (size_t)len);
    }
}
/* The input and the regions before a call into another program, so that what it changed can be told: as a kind keeps them, but in a store of its own. */
typedef struct { KindStore s; KindWalk walk; KindBefore b; uint64_t lens[TRJITT_KIND_ACCOUNTS_MAX]; } LiveBefore;
static void live_before_free(LiveBefore *b) { if (b) { free(b->s.bytes); free(b); } }
static LiveBefore *live_before(const TrjittNativeCtx *c) {
    LiveBefore *b = malloc(sizeof(*b));
    if (!b) return NULL;
    b->s = (KindStore){0}; b->walk.looked = 0; b->b.walk = &b->walk; b->b.empty = 0;
    int ok = kind_before(c, &b->s, &b->b) && kind_keep_input(c, &b->s, &b->b) && kind_lens(c, &b->walk, b->lens);
    for (uint32_t i = 0; i < b->b.n_regions && ok; i++) ok = kind_keep_region(c, &b->s, &b->b, i);
    if (ok) return b;
    live_before_free(b);
    return NULL;
}
/* What the call returned, the units left, and the words of the accounts that are not as they were. A call that changed a length makes every kind miss: nothing to learn. */
static void live_calls_add(LiveCalls *q, const TrjittNativeCtx *c, const LiveBefore *b) {
    static const uint8_t zeros[TRJITT_KIND_ROOM + 8ULL];
    const uint64_t head[3] = { c->regs[0], (uint64_t)c->cu, 0ULL }, at_ = q->n;
    uint64_t ranges = 0ULL, lens[TRJITT_KIND_ACCOUNTS_MAX];
    int ok = kind_same_regions(c, &b->s, &b->b) && kind_lens(c, &b->walk, lens) && !memcmp(lens, b->lens, b->walk.n_accounts * sizeof(lens[0]));
    uint8_t *p = ok ? live_calls_room(q, sizeof(head)) : NULL;
    if (!p) { q->lost = 1; return; }
    memcpy(p, head, sizeof(head));
    const KindPart *part = (const KindPart *)(const void *)(b->s.bytes + b->b.parts);
    for (uint32_t i = 0; i < b->b.n_parts && ok; i++, part++) {
        const TrjittExtRegion *e = part->region == KIND_INPUT ? NULL : &c->ext_regions_ptr[part->region];
        ok = live_calls_range(q, (e ? e->vm_addr : TRJITT_KIND_INPUT_AT) + part->at, part->zero ? zeros : b->s.bytes + part->kept, (e ? e->host_ptr : c->input_ptr) + part->at, part->len, &ranges);
    }
    if (!ok) return;
    memcpy(q->bytes + at_ + 16U, &ranges, 8U);
    q->calls++;
    q->open = 1; q->returned = 0ULL; memset(q->id, 0, sizeof(q->id));
}
static int64_t live_watch(TrjittNativeCtx *c) {
    const trjitt_host_syscall_cb_t host = t_live.host;
    const uint64_t effect = c->fault_kind == TRJITT_FAULT_NONE ? trjitt_kind_call_effect(c->syscall_id) : (uint64_t)KIND_QUIET;
    const uint32_t before = t_live.effects | !(effect & KIND_QUIET);
    LiveCalls *q = t_live.calls;
    LiveBefore *b = NULL;
    static const uint8_t clock_id[32] = { 6,167,213,23,24,199,116,201,40,86,99,152,105,29,94,182,139,94,184,163,155,75,109,92,115,85,91,33 };
    const uint32_t asks = q && c->fault_kind == TRJITT_FAULT_NONE ? c->syscall_id : 0U;
    const uint64_t a1 = c->regs[1], a2 = c->regs[2], a3 = c->regs[3], a4 = c->regs[4];
    if (q && (effect & KIND_INVOKES)) { live_calls_close(q); if (!(b = live_before(c))) q->lost = 1; }
    const int64_t r = host(c);
    if (asks == SYS_GET_RETURN_DATA) live_returned(q, c, a1, a2, a3);
    else if (asks == SYS_GET_CLOCK && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 0ULL) live_saw(q, c, clock_id, a1, 0ULL, 40ULL);
    else if (asks == SYS_GET_SYSVAR && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 0ULL) {
        const uint8_t *id = live_at(c, a1, 32ULL);
        if (id) live_saw(q, c, id, a2, a3, a4);
    }
    if (b) { live_calls_add(q, c, b); live_before_free(b); }
    t_live.host = host;                 /* the call may have run another program */
    t_live.effects = before;
    t_live.calls = q;
    return r;
}

/* The run as `rdJob` wants it. */
static int live_copy(const TrjittLive *v, const TrjittNativeCtx *c, LiveRun *r) {
    uint64_t need = 32ULL + c->input_len + 8ULL, n_ext = 0ULL;
    if (c->input_len > v->cfg.max_run_bytes) return 0;
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        if (c->ext_regions_ptr[i].vm_addr < TRJITT_KIND_INPUT_AT) continue;
        if (c->ext_regions_ptr[i].len > v->cfg.max_run_bytes) return 0;
        need += 32ULL + c->ext_regions_ptr[i].len;
        if (need > v->cfg.max_run_bytes + 64ULL) return 0;
        n_ext++;
    }
    uint8_t *p = calloc(1U, (size_t)need);
    if (!p) return 0;
    *r = (LiveRun){ .bytes = p, .heap_len = c->heap_len };
    const uint64_t head[4] = { c->regs[2], (uint64_t)c->cu, n_ext, c->input_len };
    memcpy(p, head, sizeof(head)); p += sizeof(head);
    if (c->input_len) memcpy(p, c->input_ptr, (size_t)c->input_len);
    p += (c->input_len + 7ULL) & ~7ULL;
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *e = &c->ext_regions_ptr[i];
        if (e->vm_addr < TRJITT_KIND_INPUT_AT) continue;
        const uint64_t h[3] = { e->vm_addr, e->len, kind_writable(e) };
        memcpy(p, h, sizeof(h)); p += sizeof(h);
        if (e->len) memcpy(p, e->host_ptr, (size_t)e->len);
        p += (e->len + 7ULL) & ~7ULL;
    }
    r->n_bytes = (uint64_t)(p - r->bytes);
    return 1;
}

static void live_off(LiveKey *k, uint32_t reason) { LIVE_SET(k->reason, reason); live_drop_runs(k); LIVE_SET(k->state, (uint32_t)LIVE_OFF); }

static void *live_worker(void *unused);

/* The caller has the key's `busy` flag; the job takes it. */
static int live_send(TrjittLive *v, LiveKey *k) {
    LiveJob *j = malloc(sizeof(*j));
    if (!j) return 0;
    *j = (LiveJob){ .live = v, .key = k };
    pthread_mutex_lock(&g_live.lock);
    if (g_live.waiting == 0 && g_live.workers < LIVE_WORKERS) {
        pthread_attr_t a;
        pthread_t t;
        if (pthread_attr_init(&a) == 0) {
            (void)pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
            g_live.workers += pthread_attr_setstacksize(&a, LIVE_WORKER_STACK) == 0 && pthread_create(&t, &a, live_worker, NULL) == 0;
            (void)pthread_attr_destroy(&a);
        }
    }
    const int ok = g_live.workers != 0;
    if (ok) {
        (void)LIVE_ADD(v->refs, 1U);
        v->jobs++;
        if (g_live.last) g_live.last->next = j; else g_live.first = j;
        g_live.last = j;
        pthread_cond_signal(&g_live.work);
    }
    pthread_mutex_unlock(&g_live.lock);
    if (!ok) free(j);
    return ok;
}

/* Run the program's own image, and learn from the run. The caller has the `busy` flag. */
static int64_t live_learn(const TrjittHostProgram *prog, TrjittLive *v, LiveKey *k, TrjittNativeCtx *c, uint64_t *end) {
    LiveRun r;
    const int first = LIVE_GET(k->state) == LIVE_LEARN;
    if (!live_copy(v, c, &r)) {
        if (first) live_off(k, TRJITT_KINDS_LARGE);
        LIVE_SET(k->busy, 0U);
        return LIVE_PLAIN(prog, c, end);
    }
    const trjitt_host_syscall_cb_t host = c->syscall_trampoline, outer = t_live.host;
    const uint32_t outer_effects = t_live.effects;
    LiveCalls *const outer_calls = t_live.calls;
    LiveCalls calls = {0};
    t_live.host = host; t_live.effects = 0U; t_live.calls = &calls;
    c->syscall_trampoline = live_watch;
    const int64_t rc = LIVE_PLAIN(prog, c, end);
    const uint32_t effects = t_live.effects;
    if (c->syscall_trampoline == live_watch) c->syscall_trampoline = host;
    t_live.host = outer; t_live.effects = outer_effects; t_live.calls = outer_calls;
    live_calls_close(&calls);
    live_saw_close(&calls);
    if (!calls.lost) {
        uint8_t *b = realloc(r.bytes, (size_t)(r.n_bytes + 8ULL + calls.n));
        if (b) { memcpy(b + r.n_bytes, &calls.calls, 8U); if (calls.n) memcpy(b + r.n_bytes + 8U, calls.bytes, (size_t)calls.n); r.bytes = b; r.n_bytes += 8ULL + calls.n; } else calls.lost = 1;
    }
    free(calls.bytes);
    const int good = rc == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 0ULL;
    if (effects && !v->cfg.rollback) {
        free(r.bytes);
        if (first) live_off(k, TRJITT_KINDS_EFFECTS);       /* else the kind misses there, and that is that */
    } else if (!good || calls.lost || (k->n_runs && k->runs[0].heap_len != r.heap_len)) {
        free(r.bytes);
        if (first && ++k->tries >= 8U * v->cfg.learn_runs) live_off(k, TRJITT_KINDS_FEW);
    } else {
        k->runs[k->n_runs++] = r;
        k->fresh++;
        if (!first || k->n_runs >= v->cfg.learn_runs) {
            if (first) LIVE_SET(k->state, (uint32_t)LIVE_BUILD);
            if (live_send(v, k)) return rc;                 /* busy until it is built */
            live_off(k, TRJITT_KINDS_REFUSED);
        }
    }
    LIVE_SET(k->busy, 0U);
    return rc;
}

/* ---- building ---- */

static void live_trial_begin(LiveKey *k) {
    LIVE_SET(k->state, (uint32_t)LIVE_OFF);                 /* nobody enters while the counters go back */
    LIVE_SET(k->taken[0], 0U); LIVE_SET(k->taken[1], 0U); LIVE_SET(k->done, 0U); LIVE_SET(k->misses, 0U); LIVE_SET(k->calls, 0U);
    LIVE_SET(k->state, (uint32_t)LIVE_TRIAL);
}

static void live_build(TrjittLive *v, LiveKey *k) {
    /* no facts, and a call into another program may change the input and all behind it */
    const uint64_t tail[4] = { 0ULL, 1ULL, TRJITT_KIND_INPUT_AT, 0ULL - TRJITT_KIND_INPUT_AT };
    uint64_t bytes = 40ULL + v->sysvar_bytes + sizeof(tail);
    for (uint32_t i = 0; i < k->n_runs; i++) bytes += k->runs[i].n_bytes;
    uint8_t *job = malloc((size_t)bytes), *p = job;
    TrjittKind *kind = NULL;
    char why[96] = "no memory";
    const uint64_t t0 = live_now();
    if (job) {
        const uint64_t head[5] = { 3ULL, TRJITT_KIND_STACK_LEN, k->runs[0].heap_len, v->n_sysvars, k->n_runs };
        memcpy(p, head, sizeof(head)); p += sizeof(head);
        if (v->sysvar_bytes) memcpy(p, v->sysvars, (size_t)v->sysvar_bytes);
        p += v->sysvar_bytes;
        for (uint32_t i = 0; i < k->n_runs; i++) { memcpy(p, k->runs[i].bytes, (size_t)k->runs[i].n_bytes); p += k->runs[i].n_bytes; }
        memcpy(p, tail, sizeof(tail));
        if (trjitt_kind_build(v->elf, v->elf_len, (const uint64_t *)(const void *)job, bytes / 8ULL, &kind, why, sizeof(why)) != 0) kind = NULL;
        free(job);
    }
    pthread_mutex_lock(&g_live.lock);
    k->build_ms += (uint32_t)((live_now() - t0) / 1000000ULL);
    if (!kind) memcpy(k->why, why, sizeof(why));
    pthread_mutex_unlock(&g_live.lock);
    k->fresh = 0U;
    if (kind) {
        TrjittKind *before = LIVE_GET(k->kind);
        if (before) k->old[k->builds - 1U] = before;        /* a call may be in it */
        LIVE_SET(k->builds, k->builds + 1U);
        LIVE_SET(k->kind, kind);
        live_trial_begin(k);
        if (k->builds > v->cfg.max_relearn || k->n_runs >= LIVE_RUNS_MAX) live_drop_runs(k);
    } else if (LIVE_GET(k->state) == LIVE_BUILD) live_off(k, TRJITT_KINDS_REFUSED);
    else { LIVE_SET(k->builds, v->cfg.max_relearn + 1U); live_drop_runs(k); }   /* the kind there is stays */
    LIVE_SET(k->busy, 0U);
}

static void *live_worker(void *unused) {
    (void)unused;
    for (;;) {
        pthread_mutex_lock(&g_live.lock);
        g_live.waiting++;
        while (!g_live.first) pthread_cond_wait(&g_live.work, &g_live.lock);
        g_live.waiting--;
        LiveJob *j = g_live.first;
        g_live.first = j->next;
        if (!g_live.first) g_live.last = NULL;
        pthread_mutex_unlock(&g_live.lock);
        if (!LIVE_GET(j->live->closed)) live_build(j->live, j->key);
        pthread_mutex_lock(&g_live.lock);
        j->live->jobs--;
        pthread_cond_broadcast(&g_live.idle);
        pthread_mutex_unlock(&g_live.lock);
        live_unref(j->live);
        free(j);
    }
    return NULL;
}

/* ---- running ---- */

/* 1: a hit. 0: the context is as it was. -1: the accounts are lost. */
static int live_try(TrjittLive *v, LiveKey *k, TrjittNativeCtx *c, KindWalk *w) {
    void *mark = v->cfg.mark ? v->cfg.mark(c) : NULL;
    const int r = kind_exec(LIVE_GET(k->kind), c, v->cfg.empty_rooms ? TRJITT_KIND_EMPTY_ROOMS : 0U, w);
    if (r != 1 && v->cfg.rollback) v->cfg.rollback(c, mark);
    if (r < 0) c->exit_code = UINT32_MAX;
    return r == 2 ? 0 : r;      /* 2 needs a `rollback`: without one no kind makes inner calls */
}

/* The program's own image behind a miss. A few of these runs make a better kind. */
static int64_t live_behind(const TrjittHostProgram *prog, TrjittLive *v, LiveKey *k, TrjittNativeCtx *c, uint64_t *end) {
    const uint32_t m = LIVE_ADD(k->misses, 1U) + 1U;
    (void)__atomic_fetch_add(&v->misses, 1ULL, __ATOMIC_RELAXED);
    if ((m & 3U) == 0U && LIVE_GET(k->builds) <= v->cfg.max_relearn) {
        uint32_t idle = 0U;
        if (__atomic_compare_exchange_n(&k->busy, &idle, 1U, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            if (LIVE_GET(k->builds) <= v->cfg.max_relearn && k->n_runs < LIVE_RUNS_MAX) return live_learn(prog, v, k, c, end);
            LIVE_SET(k->busy, 0U);
        }
    }
    return LIVE_PLAIN(prog, c, end);
}

static int live_u32(const void *a, const void *b) { const uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

/* Both sides have their runs. The slowest quarter of each is noise. */
static void live_decide(LiveKey *k) {
    uint64_t sum[2] = {0};
    for (int s = 0; s < 2; s++) {
        uint32_t t[LIVE_TRIAL_RUNS];
        for (int i = 0; i < LIVE_TRIAL_RUNS; i++) t[i] = LIVE_GET(k->ns[s][i]);
        qsort(t, LIVE_TRIAL_RUNS, sizeof(t[0]), live_u32);
        for (int i = 0; i < LIVE_TRIAL_RUNS * 3 / 4; i++) sum[s] += t[i];
        LIVE_SET(k->trial_ns[s], (uint32_t)(sum[s] / (LIVE_TRIAL_RUNS * 3 / 4)));
    }
    const int faster = sum[1] * 100ULL < sum[0] * LIVE_FASTER;
    if (!faster) LIVE_SET(k->reason, (uint32_t)TRJITT_KINDS_SLOWER);
    LIVE_SET(k->misses, 0U); LIVE_SET(k->calls, 0U);
    uint32_t from = LIVE_TRIAL, idle = 0U;
    if (!__atomic_compare_exchange_n(&k->state, &from, faster ? LIVE_ON : LIVE_OFF, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED) || faster) return;
    /* nothing is learned for it any more */
    if (__atomic_compare_exchange_n(&k->busy, &idle, 1U, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { live_drop_runs(k); LIVE_SET(k->busy, 0U); }
}

/* `end`: NULL, or for `trjitt_host_exec_tracked` how far up the stack the run can have written. A kind keeps its own words anywhere on it. */
static int64_t live_exec(const TrjittHostProgram *prog, TrjittLive *v, TrjittNativeCtx *c, uint64_t *end) {
    if (end) *end = TRJITT_KIND_STACK_LEN;
    LiveKey *k = NULL;
    KindWalk w;
    w.looked = 0;
    const uint32_t sampled = (++t_live.tick % LIVE_SAMPLED) == 0U;
    if (live_suits(c)) { const uint64_t key = live_key(c, v->cfg.tag_bytes, &w); if (key) k = live_find(v, key); }
    const uint32_t state = k ? LIVE_GET(k->state) : LIVE_OFF;
    if (state == LIVE_ON) {
        const int r = live_try(v, k, c, &w);
        if (sampled) {
            (void)__atomic_fetch_add(&v->tried, LIVE_SAMPLED, __ATOMIC_RELAXED);
            const uint32_t calls = LIVE_ADD(k->calls, LIVE_SAMPLED) + LIVE_SAMPLED;
            if (calls >= LIVE_WINDOW) {
                const uint32_t misses = LIVE_GET(k->misses);
                uint32_t idle = 0U;
                if (misses > calls / 4U) {
                    /* other runs than in the trial: time it again */
                    if (__atomic_compare_exchange_n(&k->busy, &idle, 1U, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { live_trial_begin(k); LIVE_SET(k->busy, 0U); }
                } else { LIVE_SET(k->misses, 0U); LIVE_SET(k->calls, 0U); }
            }
        }
        return r == 1 ? 0 : r < 0 ? -10 : live_behind(prog, v, k, c, end);
    }
    if (state == LIVE_TRIAL) {
        const uint32_t side = LIVE_ADD(k->turn, 1U) & 1U;
        const uint64_t t0 = live_now();
        const int r = side ? live_try(v, k, c, &w) : 0;
        const int64_t rc = r == 1 ? 0 : r < 0 ? -10 : side ? live_behind(prog, v, k, c, end) : LIVE_PLAIN(prog, c, end);
        const uint64_t t = live_now() - t0;
        const uint32_t i = LIVE_ADD(k->taken[side], 1U);
        if (i < LIVE_TRIAL_RUNS) {
            LIVE_SET(k->ns[side][i], t > UINT32_MAX ? UINT32_MAX : (uint32_t)t);
            if (LIVE_ADD(k->done, 1U) + 1U == 2U * LIVE_TRIAL_RUNS) live_decide(k);
        }
        return rc;
    }
    if (state == LIVE_LEARN) {
        uint32_t idle = 0U;
        if (__atomic_compare_exchange_n(&k->busy, &idle, 1U, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            if (LIVE_GET(k->state) == LIVE_LEARN) return live_learn(prog, v, k, c, end);
            LIVE_SET(k->busy, 0U);
        }
    }
    if (sampled) (void)__atomic_fetch_add(&v->plain, LIVE_SAMPLED, __ATOMIC_RELAXED);
    return LIVE_PLAIN(prog, c, end);
}

/* ---- the interface ---- */

/* `at`: where a handle keeps its table. */
static int live_enable(TrjittLive **at, const TrjittKindsConfig *cfg) {
    if (!cfg || !cfg->elf || !cfg->elf_len || !cfg->zeroed_stack_and_heap || (cfg->mark && !cfg->rollback) || (cfg->n_sysvars && !cfg->sysvars) || *at) return -1;
    TrjittKindsConfig f = *cfg;
    if (f.max_kinds == 0U) f.max_kinds = 32U;
    if (f.max_kinds > LIVE_KINDS_MAX) f.max_kinds = LIVE_KINDS_MAX;
    if (f.tag_bytes == 0U || f.tag_bytes > 8U) f.tag_bytes = 8U;
    if (f.learn_runs == 0U) f.learn_runs = 3U;
    if (f.learn_runs > LIVE_RUNS_MAX) f.learn_runs = LIVE_RUNS_MAX;
    if (f.max_relearn == 0U) f.max_relearn = 3U;
    if (f.max_relearn == UINT32_MAX) f.max_relearn = 0U;
    if (f.max_relearn >= LIVE_RUNS_MAX) f.max_relearn = LIVE_RUNS_MAX - 1U;
    if (f.max_run_bytes == 0ULL) f.max_run_bytes = 1ULL << 18;
    if (f.max_run_bytes > 1ULL << 26) f.max_run_bytes = 1ULL << 26;
    uint32_t size = 4U;
    while (size < 2U * f.max_kinds) size *= 2U;
    TrjittLive *v = calloc(1U, sizeof(*v) + (size_t)size * sizeof(LiveKey));
    if (!v) return -10;
    v->mask = size - 1U;
    v->refs = 1U;
    for (uint64_t i = 0; i < f.n_sysvars; i++) v->sysvar_bytes += 40ULL + ((f.sysvars[i].len + 7ULL) & ~7ULL);
    v->elf = malloc((size_t)f.elf_len);
    v->sysvars = calloc(1U, (size_t)v->sysvar_bytes + 1U);
    if (!v->elf || !v->sysvars) { live_unref(v); return -10; }
    memcpy(v->elf, f.elf, (size_t)f.elf_len);
    v->elf_len = f.elf_len;
    v->n_sysvars = f.n_sysvars;
    uint8_t *p = v->sysvars;
    for (uint64_t i = 0; i < f.n_sysvars; i++) {
        memcpy(p, f.sysvars[i].key, 32U);
        memcpy(p + 32, &f.sysvars[i].len, 8U);
        if (f.sysvars[i].len) memcpy(p + 40, f.sysvars[i].data, (size_t)f.sysvars[i].len);
        p += 40ULL + ((f.sysvars[i].len + 7ULL) & ~7ULL);
    }
    f.elf = NULL; f.sysvars = NULL;
    v->cfg = f;
    *at = v;
    return 0;
}

static void live_disable(TrjittLive **at) {
    TrjittLive *v = *at;
    if (!v) return;
    *at = NULL;
    LIVE_SET(v->closed, 1U);
    live_unref(v);
}

static void live_wait(TrjittLive *v) {
    if (!v) return;
    pthread_mutex_lock(&g_live.lock);
    while (v->jobs) pthread_cond_wait(&g_live.idle, &g_live.lock);
    pthread_mutex_unlock(&g_live.lock);
}

static uint32_t live_stats(TrjittLive *v, TrjittKindsStats *sum, TrjittKindStats *each, uint32_t n_each) {
    if (sum) memset(sum, 0, sizeof(*sum));
    if (!v) return 0U;
    uint32_t n = 0U;
    pthread_mutex_lock(&g_live.lock);
    for (uint32_t i = 0; i <= v->mask; i++) {
        LiveKey *k = &v->keys[i];
        const uint64_t key = LIVE_GET(k->key);
        if (!key) continue;
        const uint32_t s = LIVE_GET(k->state);
        if (sum) {
            sum->keys++;
            *(s == LIVE_ON ? &sum->on : s == LIVE_OFF ? &sum->off : &sum->undecided) += 1U;
        }
        if (each && n < n_each) {
            TrjittKindStats *e = &each[n];
            *e = (TrjittKindStats){ .key = key, .state = s, .reason = s == LIVE_OFF ? LIVE_GET(k->reason) : 0U, .program_ns = LIVE_GET(k->trial_ns[0]), .kind_ns = LIVE_GET(k->trial_ns[1]),
                .builds = LIVE_GET(k->builds), .build_ms = k->build_ms };
            memcpy(e->why, k->why, sizeof(e->why));
        }
        n++;
    }
    pthread_mutex_unlock(&g_live.lock);
    if (sum) { sum->kind_runs = LIVE_GET(v->tried); sum->misses = LIVE_GET(v->misses); sum->program_runs = LIVE_GET(v->plain); }
    return n;
}

TRJITT_KIND_API int trjitt_host_enable_kinds(TrjittHostProgram *prog, const TrjittKindsConfig *cfg) { return prog ? live_enable(&LIVE_OF(prog), cfg) : -1; }
TRJITT_KIND_API void trjitt_host_disable_kinds(TrjittHostProgram *prog) { if (prog) live_disable(&LIVE_OF(prog)); }
TRJITT_KIND_API void trjitt_host_kinds_wait(const TrjittHostProgram *prog) { if (prog) live_wait(LIVE_OF(prog)); }
TRJITT_KIND_API uint32_t trjitt_host_kinds_stats(const TrjittHostProgram *prog, TrjittKindsStats *sum, TrjittKindStats *each, uint32_t n_each) {
    return live_stats(prog ? LIVE_OF(prog) : NULL, sum, each, n_each);
}
#ifdef LIVE_OF_ELF
TRJITT_KIND_API int trjitt_host_enable_kinds_program(LeanSvmCompiledProgram *prog, const TrjittKindsConfig *cfg) { return prog ? live_enable(&LIVE_OF_ELF(prog), cfg) : -1; }
TRJITT_KIND_API void trjitt_host_disable_kinds_program(LeanSvmCompiledProgram *prog) { if (prog) live_disable(&LIVE_OF_ELF(prog)); }
TRJITT_KIND_API void trjitt_host_kinds_wait_program(const LeanSvmCompiledProgram *prog) { if (prog) live_wait(LIVE_OF_ELF(prog)); }
TRJITT_KIND_API uint32_t trjitt_host_kinds_stats_program(const LeanSvmCompiledProgram *prog, TrjittKindsStats *sum, TrjittKindStats *each, uint32_t n_each) {
    return live_stats(prog ? LIVE_OF_ELF(prog) : NULL, sum, each, n_each);
}
#endif
