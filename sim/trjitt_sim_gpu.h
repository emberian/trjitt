/* Gear 3: quote batches on a Vulkan GPU through libtrjitt_gpu_quote, included by
 * trjitt_sim_engine.c.
 *
 * The library is opened at run time, so the engine neither links nor needs Vulkan. A batch varies
 * one instruction of one transaction. The instructions before it are the same in every quote: a
 * CPU worker runs them once and the accounts they leave become the GPU template. The varied
 * instruction, CPIs included, runs on the GPU, and so do the program instructions after it (closing
 * a wrapped-SOL account after a swap, say). System transfers out of one account may come last, and
 * ComputeBudget instructions anywhere: their outcome follows from that account's balance.
 *
 * A quote is answered here only when the receipt proves the outcome: the program returned (r0
 * zero, or its own error code) and nothing asked for a CPU. Every other quote is left to the
 * worker pool, which therefore decides every fault, callee error, account rule and limit. */
#ifndef TRJITT_SIM_GPU_H
#define TRJITT_SIM_GPU_H

#include "../gpu/aco_jit/trjitt_gpu_quote.h"
#include <dlfcn.h>

#define SIM_GPU_FUNCTIONS(X)                                                                   \
    X(open) X(close) X(error) X(device) X(add_program) X(prepare_template) X(data_offset)      \
    X(account_offset) X(set_probes) X(compile) X(submit) X(new_slot)

typedef struct SimGpuApi {
    void *lib;
#define X(f) __typeof__(&trjitt_gpu_quote_##f) f;
    SIM_GPU_FUNCTIONS(X)
#undef X
} SimGpuApi;

#define SIM_GPU_MAX_PROGRAMS  16U      /* the library's */
#define SIM_GPU_MAX_CALLS     8U       /* program instructions after the varied one */
#define SIM_GPU_MAX_TEMPLATES 1024U
#define SIM_GPU_POOR_AFTER    1024U    /* quotes a template is judged by */

/* Where a value a quote reports comes from: a probe of the receipt, or a constant because the
 * varied instruction cannot change it. */
typedef struct SimGpuValue {
    int      probe;                    /* 0..3, or -1 */
    uint64_t constant;
} SimGpuValue;

typedef struct SimGpuTemplate {
    uint8_t     key[32];
    int         usable;
    uint32_t    id;
    uint32_t    data_offset;
    uint32_t    ix;
    SimGpuValue src, dst, withheld;
    uint64_t    dst_before;            /* in the snapshot, as `amount_out_delta` counts */
    /* The instructions after `ix` the GPU does not run: 150 units each, and transfers out of one
     * account. `returns` when none of them follows the last one it does run. */
    uint32_t    n_tail;
    int         returns;
    SimGpuValue payer;
    uint64_t    payer_needs;           /* lamports the transfers require it to hold */
    uint64_t    ran, fell_back;
} SimGpuTemplate;

typedef struct SimGpu {
    SimGpuApi                   api;
    trjitt_gpu_quote_options_t  opts;
    char                       *paths[3];   /* shader_dir, glsl_compiler, pipeline_cache */
    trjitt_gpu_quote_t         *q;
    char                        info[640];  /* the device, or why there is none */
    uint32_t                    min_auto;
    TrjittSimProgram           *progs[SIM_GPU_MAX_PROGRAMS];    /* one reference each */
    uint8_t                     prog_ids[SIM_GPU_MAX_PROGRAMS][32];
    uint32_t                    n_progs;
    uint64_t                    snap_seq;   /* the snapshot the templates were built from */
    SimGpuTemplate              tmpls[SIM_GPU_MAX_TEMPLATES];
    uint32_t                    n_tmpls;
    trjitt_gpu_quote_req_t     *reqs;
    trjitt_gpu_receipt_t       *rcpts;
    uint32_t                   *index;      /* request -> quote */
    size_t                     *pending;    /* quotes left to the CPU */
    size_t                      cap;
} SimGpu;

static void sim_gpu_drop_context(SimGpu *g) {
    if (g->q) g->api.close(g->q);
    g->q = NULL;
    for (uint32_t i = 0U; i < g->n_progs; i++) trjitt_sim_program_release(g->progs[i]);
    g->n_progs  = 0U;
    g->n_tmpls  = 0U;
    g->snap_seq = 0ULL;
}

static int sim_gpu_open_context(SimGpu *g) {
    int rc = g->api.open(&g->opts, &g->q);
    if (rc != TRJITT_GPU_OK) {
        g->q = NULL;
        snprintf(g->info, sizeof(g->info), "no GPU: %s", g->api.error(NULL));
        return -1;
    }
    snprintf(g->info, sizeof(g->info), "%s", g->api.device(g->q));
    return 0;
}

static void sim_gpu_free(SimGpu *g) {
    if (!g) return;
    if (g->api.lib) sim_gpu_drop_context(g);
    if (g->api.lib) dlclose(g->api.lib);
    for (int i = 0; i < 3; i++) free(g->paths[i]);
    free(g->reqs);
    free(g->rcpts);
    free(g->index);
    free(g->pending);
    free(g);
}

/* Never NULL unless memory ran out: a missing library or device is recorded in `info`. */
static SimGpu *sim_gpu_new(const TrjittSimGpuOptions *o) {
    static const TrjittSimGpuOptions defaults;
    if (!o) o = &defaults;
    SimGpu *g = (SimGpu *)calloc(1, sizeof(*g));
    if (!g) return NULL;
    const char *src[3] = { o->shader_dir, o->glsl_compiler, o->pipeline_cache };
    for (int i = 0; i < 3; i++) {
        if (src[i] && !(g->paths[i] = strdup(src[i]))) { sim_gpu_free(g); return NULL; }
    }
    g->opts.shader_dir     = g->paths[0];
    g->opts.glsl_compiler  = g->paths[1];
    g->opts.pipeline_cache = g->paths[2];
    g->opts.max_lanes      = o->max_lanes;
    g->opts.call_levels    = o->call_levels ? o->call_levels : 3U;
    g->opts.stack_bytes    = o->stack_bytes;
    g->opts.heap_bytes     = o->heap_bytes;
    g->opts.cow_lines      = o->cow_lines;
    g->opts.lane_bytes     = o->lane_bytes ? o->lane_bytes : 7ULL << 30;
    g->min_auto            = o->min_auto_quotes ? o->min_auto_quotes : 2048U;

    const char *path = o->library ? o->library : getenv("TRJITT_GPU_QUOTE_LIB");
    if (!path) path = "libtrjitt_gpu_quote.so";
    g->api.lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!g->api.lib) {
        const char *why = dlerror();
        snprintf(g->info, sizeof(g->info), "no GPU: %s", why ? why : "the quote library cannot be opened");
        return g;
    }
#define X(f)                                                                                   \
    g->api.f = (__typeof__(g->api.f))(uintptr_t)dlsym(g->api.lib, "trjitt_gpu_quote_" #f);     \
    if (!g->api.f) {                                                                           \
        snprintf(g->info, sizeof(g->info), "no GPU: %s lacks trjitt_gpu_quote_" #f, path);     \
        dlclose(g->api.lib);                                                                   \
        g->api.lib = NULL;                                                                     \
        return g;                                                                              \
    }
    SIM_GPU_FUNCTIONS(X)
#undef X
    (void)sim_gpu_open_context(g);
    return g;
}

/* Library index of a snapshot program; -1 when the context has to be reopened to hold it. */
static int sim_gpu_program(SimGpu *g, const SimSnapProg *sp) {
    for (uint32_t i = 0U; i < g->n_progs; i++) {
        if (memcmp(g->prog_ids[i], sp->program_id, 32U) != 0) continue;
        return (memcmp(g->progs[i]->elf_sha256, sp->p->elf_sha256, 32U) == 0) ? (int)i : -1;
    }
    uint32_t at = 0U;
    if (g->n_progs == SIM_GPU_MAX_PROGRAMS ||
        g->api.add_program(g->q, sp->p->elf, (size_t)sp->p->elf_len, sp->program_id, &at) != TRJITT_GPU_OK ||
        at != g->n_progs) {
        return -1;
    }
    memcpy(g->prog_ids[at], sp->program_id, 32U);
    g->progs[at] = sim_program_retain(sp->p);
    g->n_progs++;
    return (int)at;
}

/* What an instruction, the accounts before it and the reported values depend on. */
static void sim_gpu_key(const TrjittSimTx *tx, const SimParsedTx *pt, uint32_t ix,
                        const TrjittSimQuotePatch *want, uint8_t key[32]) {
    SimSha256 h;
    const uint32_t head[8] = {
        pt->n_accts, tx->instructions_len, pt->heap_bytes, pt->cu_limit, ix,
        ((uint32_t)want->probe_src_acct << 8) | want->probe_dst_acct,
        want->balance_offset ? want->balance_offset : 64U, want->withheld_offset
    };
    sim_sha256_init(&h);
    sim_sha256_update(&h, (const uint8_t *)head, sizeof(head));
    sim_sha256_update(&h, (const uint8_t *)pt->keys, (size_t)pt->n_accts * 32U);
    sim_sha256_update(&h, pt->sig, pt->n_accts);
    sim_sha256_update(&h, pt->wr, pt->n_accts);
    for (uint32_t i = 0U; i < tx->instructions_len; i++) {
        const TrjittSimCompiledIx *ci = &tx->instructions[i];
        const uint32_t row[3] = { ci->program_id_index, ci->accounts_len, ci->data_len };
        sim_sha256_update(&h, (const uint8_t *)row, sizeof(row));
        if (ci->accounts_len) sim_sha256_update(&h, ci->accounts, ci->accounts_len);
        if (ci->data_len) sim_sha256_update(&h, ci->data, ci->data_len);
    }
    sim_sha256_final(&h, key);
}

/* Whether a program instruction after `ix` may write account `ti` that instruction `ix` does not
 * have: a receipt cannot report such an account. */
static int sim_gpu_out_of_reach(const TrjittSimWorker *w, const TrjittSimTx *tx, const SimParsedTx *pt,
                                uint32_t ix, uint32_t ti) {
    const TrjittSimCompiledIx *ci = &tx->instructions[ix];
    if (!pt->wr[ti]) return 0;
    for (uint32_t j = 0U; j < ci->accounts_len; j++) {
        if (w->tx_acct_ids[ci->accounts[j]] == w->tx_acct_ids[ti]) return 0;
    }
    for (uint32_t i = ix + 1U; i < tx->instructions_len; i++) {
        const TrjittSimCompiledIx *c = &tx->instructions[i];
        if (memcmp(pt->keys[c->program_id_index], SIM_SYSTEM_PROGRAM_ID, 32U) == 0) continue;
        for (uint32_t j = 0U; j < c->accounts_len; j++) {
            if (w->tx_acct_ids[c->accounts[j]] == w->tx_acct_ids[ti]) return 1;
        }
    }
    return 0;
}

/* A u64 of transaction account `ti` at the end: a probe if the varied instruction has the account
 * writable, else what it holds before. Lengths change on the GPU only when an account is closed,
 * and that reads as zeros on both sides. */
static SimGpuValue sim_gpu_value(const SimGpu *g, const TrjittSimWorker *w, const SimParsedTx *pt,
                                 const TrjittSimCompiledIx *ci, uint32_t tmpl, uint32_t ti,
                                 uint32_t off, uint32_t offsets[4], uint32_t *n) {
    SimGpuValue v = { -1, 0ULL };
    uint64_t len = 0ULL;
    sim_read_acct_meta(w, w->tx_acct_ids[ti], NULL, NULL, NULL, &len, NULL, NULL);
    if ((uint64_t)off + 8ULL > len) return v;
    v.constant = sim_probe_u64(w, w->tx_acct_ids[ti], off);
    for (uint32_t j = 0U; j < ci->accounts_len && pt->wr[ti]; j++) {
        if (w->tx_acct_ids[ci->accounts[j]] != w->tx_acct_ids[ti]) continue;
        v.probe = (int)*n;
        offsets[(*n)++] = g->api.account_offset(g->q, tmpl, j) + off;
        break;
    }
    return v;
}

/* The instructions after the varied one: program calls for the GPU in `calls`, and closed-form ones.
 * 0 when that covers them. */
static int sim_gpu_tail(const TrjittSimEngine *eng, const TrjittSimWorker *w, const TrjittSimTx *tx,
                        const SimParsedTx *pt, SimGpuTemplate *t, uint32_t calls[SIM_GPU_MAX_CALLS],
                        uint32_t *n_calls, uint32_t *out_payer) {
    uint32_t payer = UINT32_MAX;
    uint64_t spent = 0ULL;
    t->payer   = (SimGpuValue){ -1, UINT64_MAX };
    t->returns = 1;
    for (uint32_t i = t->ix + 1U; i < tx->instructions_len; i++) {
        const TrjittSimCompiledIx *ci = &tx->instructions[i];
        const uint8_t *pid = pt->keys[ci->program_id_index];
        if (sim_snap_lookup_prog(eng->snap, pid) >= 0) {
            /* The payer's balance is known at the end, so nothing may move it after a transfer. */
            if (payer != UINT32_MAX || *n_calls == SIM_GPU_MAX_CALLS) return -1;
            calls[(*n_calls)++] = i;
            t->returns = 1;
            continue;
        }
        t->n_tail++;
        t->returns = 0;
        if (memcmp(pid, SIM_COMPUTE_BUDGET_ID, 32U) == 0) continue;
        if (memcmp(pid, SIM_SYSTEM_PROGRAM_ID, 32U) != 0 || ci->accounts_len < 2U || ci->data_len < 12U ||
            sim_rd32_le(ci->data) != 2U) {
            return -1;
        }
        const uint32_t from = ci->accounts[0], to = ci->accounts[1];
        uint8_t  owner[32], exec_from = 0U, exec_to = 0U;
        uint64_t len = 0ULL, amount = sim_rd64_le(ci->data + 4U), need = 0ULL;
        sim_read_acct_meta(w, w->tx_acct_ids[from], NULL, owner, NULL, &len, NULL, &exec_from);
        sim_read_acct_meta(w, w->tx_acct_ids[to], NULL, NULL, NULL, NULL, NULL, &exec_to);
        if ((payer != UINT32_MAX && payer != from) || !pt->sig[from] || !pt->wr[from] || !pt->wr[to] ||
            exec_from || exec_to || len != 0ULL || memcmp(owner, SIM_SYSTEM_PROGRAM_ID, 32U) != 0 ||
            sim_gpu_out_of_reach(w, tx, pt, t->ix, from) || __builtin_add_overflow(spent, amount, &need)) {
            return -1;
        }
        payer = from;
        if (need > t->payer_needs) t->payer_needs = need;
        if (from != to) spent = need;
    }
    *out_payer = payer;
    if (payer == UINT32_MAX) return 0;
    /* No receiver can overflow while all lamports of the transaction fit in 63 bits. */
    uint64_t total = 0ULL, lamports = 0ULL;
    for (uint32_t i = 0U; i < pt->n_accts; i++) {
        sim_read_acct_meta(w, w->tx_acct_ids[i], NULL, NULL, &lamports, NULL, NULL, NULL);
        if (__builtin_add_overflow(total, lamports, &total) || (total >> 63) != 0ULL) return -1;
    }
    sim_read_acct_meta(w, w->tx_acct_ids[payer], NULL, NULL, &t->payer.constant, NULL, NULL, NULL);
    return 0;
}

/* An instruction's accounts as worker `w` holds them, and its program and callees in the context.
 * Returns the program's index, -1 when the GPU cannot take the call, -2 when the context is full.
 * `*out` and the copies in `owned` are the caller's to free, also on failure. */
static int sim_gpu_accounts(SimGpu *g, const TrjittSimEngine *eng, const TrjittSimWorker *w, const SimParsedTx *pt,
                            const TrjittSimCompiledIx *ci, trjitt_gpu_account_t **out, uint8_t **owned) {
    const uint32_t n = ci->accounts_len;
    const int32_t top = sim_snap_lookup_prog(eng->snap, pt->keys[ci->program_id_index]);
    if (top < 0) return -1;
    const int prog = sim_gpu_program(g, &eng->snap->progs[top]);
    if (prog < 0) return -2;
    trjitt_gpu_account_t *a = (trjitt_gpu_account_t *)calloc(n ? n : 1U, sizeof(*a));
    *out = a;
    if (!a) return -1;
    for (uint32_t j = 0U; j < n; j++) {
        const uint32_t ti = ci->accounts[j], id = w->tx_acct_ids[ti];
        uint64_t len = 0ULL, rent_epoch = 0ULL;
        sim_read_acct_meta(w, id, a[j].key, a[j].owner, &a[j].lamports, &len, &rent_epoch, &a[j].executable);
        a[j].is_signer   = pt->sig[ti];
        a[j].is_writable = pt->wr[ti];
        a[j].data_len    = (uint32_t)len;
        if (rent_epoch != UINT64_MAX || (a[j].executable && a[j].is_writable)) return -1;
        const SimAcctRec *rec = (id & 0x80000000U) ? NULL : sim_snap_acct(w->snap, id);
        if (rec && rec->data_len == len && !sim_cow_acct_find((TrjittSimWorker *)(uintptr_t)w, id)) {
            a[j].data = rec->data;
        } else if (len > 0ULL) {
            if (!owned[ti] && !(owned[ti] = (uint8_t *)malloc((size_t)len))) return -1;
            sim_cow_read_acct_bytes(w, id, 0ULL, owned[ti], (size_t)len);
            a[j].data = owned[ti];
        }
        const int32_t callee = a[j].executable ? sim_snap_lookup_prog(eng->snap, a[j].key) : -1;
        if (callee >= 0 && sim_gpu_program(g, &eng->snap->progs[callee]) < 0) return -2;
    }
    return prog;
}

/* 0: `t` is usable. -1: this call stays on the CPU. -2: the context is full or holds another
 * version of a program. */
static int sim_gpu_build(SimGpu *g, TrjittSimEngine *eng, const TrjittSimTx *tx, const SimParsedTx *pt,
                         const TrjittSimQuotePatch *want, SimGpuTemplate *t) {
    TrjittSimWorker *w = eng->workers[0];
    const TrjittSimCompiledIx *ci = &tx->instructions[t->ix];

    /* The instructions before it, once */
    TrjittSimTx     before = *tx;
    TrjittSimResult res;
    before.instructions_len = t->ix;
    sim_result_reset_fast(&res);
    trjitt_sim_worker_reset(w);
    (void)sim_exec_parsed(w, &before, pt, NULL, &SIM_QUOTE_OPTS, 0, &res);
    const int failed = (res.err.kind != TRJITT_SIM_OK);
    trjitt_sim_result_clear(&res);
    if (failed) return -1;

    uint32_t calls[SIM_GPU_MAX_CALLS], n_calls = 0U, payer = UINT32_MAX;
    if (w->tx_cu_remaining <= 0 || sim_gpu_tail(eng, w, tx, pt, t, calls, &n_calls, &payer) != 0) return -1;
    if ((want->probe_src_acct != 0xFFU && sim_gpu_out_of_reach(w, tx, pt, t->ix, want->probe_src_acct)) ||
        (want->probe_dst_acct != 0xFFU && sim_gpu_out_of_reach(w, tx, pt, t->ix, want->probe_dst_acct))) {
        return -1;
    }
    trjitt_gpu_account_t *accounts[1U + SIM_GPU_MAX_CALLS] = { NULL };
    uint8_t              *owned[TRJITT_SIM_MAX_TX_ACCOUNTS] = { NULL };
    trjitt_gpu_call_t     then[SIM_GPU_MAX_CALLS];
    int rc = sim_gpu_accounts(g, eng, w, pt, ci, &accounts[0], owned);
    trjitt_gpu_template_t tt = {
        .program = (uint32_t)rc, .compute_units = (uint64_t)w->tx_cu_remaining, .heap_bytes = pt->heap_bytes,
        .accounts = accounts[0], .n_accounts = ci->accounts_len, .data = ci->data, .data_len = ci->data_len,
        .then = then, .n_then = n_calls
    };
    for (uint32_t c = 0U; c < n_calls && rc >= 0; c++) {
        const TrjittSimCompiledIx *ti = &tx->instructions[calls[c]];
        rc = sim_gpu_accounts(g, eng, w, pt, ti, &accounts[1U + c], owned);
        then[c] = (trjitt_gpu_call_t){ (uint32_t)rc, accounts[1U + c], ti->accounts_len, ti->data, ti->data_len };
    }
    if (rc < 0) goto done;
    rc = -1;
    int gr = g->api.prepare_template(g->q, &tt, &t->id);
    if (gr != TRJITT_GPU_OK) {
        rc = (gr == TRJITT_GPU_ERR_CAPACITY) ? -2 : -1;
        goto done;
    }
    t->data_offset = g->api.data_offset(g->q, t->id);

    uint32_t offsets[4] = { TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE, TRJITT_GPU_NO_PROBE };
    uint32_t np = 0U;
    const uint32_t boff = want->balance_offset ? want->balance_offset : 64U;
    t->src = t->dst = t->withheld = (SimGpuValue){ -1, 0ULL };
    if (want->probe_src_acct != 0xFFU) {
        t->src = sim_gpu_value(g, w, pt, ci, t->id, want->probe_src_acct, boff, offsets, &np);
    }
    if (want->probe_dst_acct != 0xFFU) {
        const uint32_t id = w->tx_acct_ids[want->probe_dst_acct];
        const SimAcctRec *rec = (id & 0x80000000U) ? NULL : sim_snap_acct(w->snap, id);
        if (rec && (uint64_t)boff + 8ULL <= rec->data_len) t->dst_before = sim_rd64_le(rec->data + boff);
        t->dst = sim_gpu_value(g, w, pt, ci, t->id, want->probe_dst_acct, boff, offsets, &np);
        if (want->withheld_offset > 0U) {
            t->withheld = sim_gpu_value(g, w, pt, ci, t->id, want->probe_dst_acct, want->withheld_offset, offsets, &np);
        }
    }
    for (uint32_t j = 0U; payer != UINT32_MAX && j < ci->accounts_len; j++) {
        if (w->tx_acct_ids[ci->accounts[j]] != w->tx_acct_ids[payer]) continue;
        t->payer.probe = (int)np;
        offsets[np++]  = g->api.account_offset(g->q, t->id, j) - 16U; /* lamports, before length and data */
        break;
    }
    if (np > 0U && g->api.set_probes(g->q, t->id, offsets) != TRJITT_GPU_OK) goto done;
    rc = 0;
done:
    for (uint32_t i = 0U; i < TRJITT_SIM_MAX_TX_ACCOUNTS; i++) free(owned[i]);
    for (uint32_t c = 0U; c <= n_calls; c++) free(accounts[c]);
    return rc;
}

/* The template for varying instruction `ix` of `tx` on the engine's snapshot; NULL when the GPU
 * cannot take it. Answers, refusals included, are remembered until the snapshot changes. */
static SimGpuTemplate *sim_gpu_template(SimGpu *g, TrjittSimEngine *eng, const TrjittSimTx *tx,
                                        const SimParsedTx *pt, uint32_t ix, const TrjittSimQuotePatch *want) {
    uint8_t key[32];
    sim_gpu_key(tx, pt, ix, want, key);
    if (g->snap_seq == eng->snap_seq) {
        for (uint32_t i = 0U; i < g->n_tmpls; i++) {
            if (memcmp(g->tmpls[i].key, key, 32U) == 0) return g->tmpls[i].usable ? &g->tmpls[i] : NULL;
        }
    }
    for (int attempt = 0; attempt < 2; attempt++) {
        if (g->snap_seq != eng->snap_seq || g->n_tmpls == SIM_GPU_MAX_TEMPLATES) {
            if (g->api.new_slot(g->q, eng->snap->sysvar_clock_raw, eng->snap->sysvar_rent_padded) != TRJITT_GPU_OK) return NULL;
            g->n_tmpls  = 0U;
            g->snap_seq = eng->snap_seq;
        }
        SimGpuTemplate *t = &g->tmpls[g->n_tmpls];
        memset(t, 0, sizeof(*t));
        memcpy(t->key, key, 32U);
        t->ix = ix;
        int rc = sim_gpu_build(g, eng, tx, pt, want, t);
        if (rc != -2 || attempt == 1) {
            t->usable = (rc == 0);
            g->n_tmpls++;
            return t->usable ? t : NULL;
        }
        /* Full, or an upgraded program: start over with an empty context */
        sim_gpu_drop_context(g);
        if (sim_gpu_open_context(g) != 0) return NULL;
    }
    return NULL;
}

static int sim_gpu_reserve(SimGpu *g, size_t n) {
    if (g->cap >= n) return 0;
    void *r = realloc(g->reqs, n * sizeof(*g->reqs));
    if (r) g->reqs = (trjitt_gpu_quote_req_t *)r;
    void *c = realloc(g->rcpts, n * sizeof(*g->rcpts));
    if (c) g->rcpts = (trjitt_gpu_receipt_t *)c;
    void *x = realloc(g->index, n * sizeof(*g->index));
    if (x) g->index = (uint32_t *)x;
    void *p = realloc(g->pending, n * sizeof(*g->pending));
    if (p) g->pending = (size_t *)p;
    if (!r || !c || !x || !p) return -1;
    g->cap = n;
    return 0;
}

/* The instruction a batch varies: the first patch's. When none changes anything, the one the first
 * quote names if that is a program's, else the last program instruction. */
static uint32_t sim_gpu_varied_ix(const TrjittSimEngine *eng, const TrjittSimTx *tx, const SimParsedTx *pt,
                                  const TrjittSimQuotePatch *patches, size_t count) {
    for (size_t i = 0U; i < count; i++) {
        if (patches[i].data_len != 0U) return patches[i].ix_index;
    }
    if (patches[0].ix_index < tx->instructions_len &&
        sim_snap_lookup_prog(eng->snap, pt->keys[tx->instructions[patches[0].ix_index].program_id_index]) >= 0) {
        return patches[0].ix_index;
    }
    for (uint32_t i = tx->instructions_len; i-- > 0U;) {
        if (sim_snap_lookup_prog(eng->snap, pt->keys[tx->instructions[i].program_id_index]) >= 0) return i;
    }
    return UINT32_MAX;
}

static int sim_gpu_request(const SimGpuTemplate *t, const TrjittSimTx *tx, const TrjittSimQuotePatch *p,
                           trjitt_gpu_quote_req_t *out) {
    const uint32_t len = tx->instructions[t->ix].data_len;
    if (p->data_len != 0U && (p->ix_index != t->ix || p->data_len > sizeof(p->bytes) ||
                              p->data_offset > len || p->data_len > len - p->data_offset)) {
        return -1;
    }
    memset(out, 0, sizeof(*out));
    out->tmpl         = t->id;
    out->patch_offset = t->data_offset + (p->data_len ? p->data_offset : 0U);
    out->patch_len    = p->data_len;
    memcpy(out->patch, p->bytes, p->data_len);
    return 0;
}

/* The quote a receipt proves; -1 when the CPU has to decide. */
static int sim_gpu_answer(const SimGpuTemplate *t, const SimParsedTx *pt, const trjitt_gpu_receipt_t *r,
                          TrjittSimQuoteOut *out) {
    if (r->status != TRJITT_GPU_STATUS_OK || r->units_left < 0) return -1;
#define SIM_GPU_READ(v) ((v).probe >= 0 ? r->probe[(v).probe] : (v).constant)
    uint64_t left = (uint64_t)r->units_left;
    memset(out, 0, sizeof(*out));
    if (r->r0 != 0ULL) {
        /* Its changes are undone and nothing after it runs. */
        out->err = sim_program_error(r->r0);
        out->err.ix_index = t->ix;
    } else {
        if (left < 150ULL * t->n_tail || SIM_GPU_READ(t->payer) < t->payer_needs) return -1;
        left -= 150ULL * t->n_tail;
        out->post_src_balance = SIM_GPU_READ(t->src);
        out->post_dst_balance = SIM_GPU_READ(t->dst);
        out->withheld_fee     = SIM_GPU_READ(t->withheld);
        if (out->post_dst_balance >= t->dst_before) out->amount_out_delta = out->post_dst_balance - t->dst_before;
    }
#undef SIM_GPU_READ
    out->units_consumed = (uint64_t)pt->cu_limit - left;
    /* Every instruction starts by clearing the return data. */
    if ((r->r0 != 0ULL || t->returns) && r->return_data_len >= 8U) out->return_data_u64 = r->return_data;
    return 0;
}

/* Answer what the GPU can of a batch. Returns how many quotes are left; `g->pending` lists them
 * when some but not all are. */
static size_t sim_gpu_quotes(SimGpu *g, TrjittSimEngine *eng, const TrjittSimTx *tx, const SimParsedTx *pt,
                             const TrjittSimQuotePatch *patches, size_t count, TrjittSimQuoteOut *outs,
                             uint64_t *units) {
    if (!g || !g->q || count > UINT32_MAX) return count;
    const uint32_t ix = sim_gpu_varied_ix(eng, tx, pt, patches, count);
    const TrjittSimQuotePatch *want = &patches[0];
    if (ix >= tx->instructions_len ||
        (want->probe_src_acct != 0xFFU && want->probe_src_acct >= pt->n_accts) ||
        (want->probe_dst_acct != 0xFFU && want->probe_dst_acct >= pt->n_accts) ||
        sim_gpu_reserve(g, count) != 0) {
        return count;
    }
    SimGpuTemplate *t = sim_gpu_template(g, eng, tx, pt, ix, want);
    if (!t) return count;

    uint32_t n = 0U;
    size_t left = 0U;
    for (size_t i = 0U; i < count; i++) {
        const TrjittSimQuotePatch *p = &patches[i];
        if (p->probe_src_acct == want->probe_src_acct && p->probe_dst_acct == want->probe_dst_acct &&
            p->balance_offset == want->balance_offset && p->withheld_offset == want->withheld_offset &&
            sim_gpu_request(t, tx, p, &g->reqs[n]) == 0) {
            g->index[n++] = (uint32_t)i;
        } else {
            g->pending[left++] = i;
        }
    }
    if (n == 0U) return count;
    if (g->api.submit(g->q, g->reqs, n, g->rcpts, NULL) != TRJITT_GPU_OK) {
        /* A lost device stays lost: the CPU takes this batch and those that follow. */
        char why[512];
        snprintf(why, sizeof(why), "%s", g->api.error(g->q));
        sim_gpu_drop_context(g);
        snprintf(g->info, sizeof(g->info), "no GPU: %s", why);
        return count;
    }
    const size_t others = left;
    for (uint32_t k = 0U; k < n; k++) {
        TrjittSimQuoteOut *out = &outs[g->index[k]];
        if (sim_gpu_answer(t, pt, &g->rcpts[k], out) == 0) *units += out->units_consumed;
        else g->pending[left++] = g->index[k];
    }
    t->ran       += n;
    t->fell_back += left - others;
    return left;
}

/* Whether the automatic choice should send a batch here. A call that keeps coming back to the CPU
 * is not worth the trip. */
static int sim_gpu_wants(SimGpu *g, TrjittSimEngine *eng, const TrjittSimTx *tx, const SimParsedTx *pt,
                         const TrjittSimQuotePatch *patches, size_t count) {
    if (!g || !g->q || count < g->min_auto) return 0;
    const uint32_t ix = sim_gpu_varied_ix(eng, tx, pt, patches, count);
    if (ix >= tx->instructions_len || g->snap_seq != eng->snap_seq) return ix < tx->instructions_len;
    uint8_t key[32];
    sim_gpu_key(tx, pt, ix, &patches[0], key);
    for (uint32_t i = 0U; i < g->n_tmpls; i++) {
        const SimGpuTemplate *t = &g->tmpls[i];
        if (memcmp(t->key, key, 32U) != 0) continue;
        return t->usable && !(t->ran >= SIM_GPU_POOR_AFTER && t->fell_back > t->ran / 4U);
    }
    return 1;
}

#endif
