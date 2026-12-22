/*
 * tests/sim_program_store.c
 * The shared program store and snapshots derived from a parent: each derived snapshot must be
 * the snapshot a full rebuild would give, whatever order parents, children, workers and the
 * store go away in, with threads simulating meanwhile. `--bench <elf>` then times a new tip,
 * from the slot's account changes to the first quote on it, against rebuilding.
 */
#include "sim_test_util.h"
#include <pthread.h>

#define SOL 1000000000ULL
static uint8_t *g_elf;
static size_t   g_elf_len;
static Key PAYER;

/* ELFs that differ only in a constant after the last instruction. */
static uint8_t *variant_elf(uint32_t v, size_t *len) {
    uint8_t *code = (uint8_t *)malloc(sizeof(SCRIPT_CODE) + 16U);
    memcpy(code, SCRIPT_CODE, sizeof(SCRIPT_CODE));
    static const uint8_t tail[16] = { I(0xb7, 0, 0, 0, 0), I(0x95, 0, 0, 0, 0) };
    memcpy(code + sizeof(SCRIPT_CODE), tail, 16U);
    wr32(code + sizeof(SCRIPT_CODE) + 4U, v);
    uint8_t *e = build_v3_elf(code, sizeof(SCRIPT_CODE) + 16U, len);
    free(code);
    return e;
}

/* ---- store ---- */
typedef struct GetArg { TrjittSimProgramStore *st; TrjittSimProgram *got[4]; } GetArg;
static void *get_thread(void *p) {
    GetArg *a = (GetArg *)p;
    for (uint32_t v = 0U; v < 4U; v++) {
        size_t n = 0U;
        uint8_t *e = variant_elf(v, &n);
        assert(trjitt_sim_program_store_get(a->st, e, n, LEAN_SVM_MODE_QUICK, &a->got[v]) == 0);
        free(e);
    }
    return NULL;
}

static void test_store(void) {
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    GetArg    a[8];
    pthread_t th[8];
    for (uint32_t i = 0U; i < 8U; i++) { a[i].st = st; assert(pthread_create(&th[i], NULL, get_thread, &a[i]) == 0); }
    for (uint32_t i = 0U; i < 8U; i++) pthread_join(th[i], NULL);
    TrjittSimProgramStoreStats s;
    trjitt_sim_program_store_stats(st, &s);
    assert(s.programs == 4U && s.compiles == 4U && s.hits == 28U);
    for (uint32_t i = 1U; i < 8U; i++) for (uint32_t v = 0U; v < 4U; v++) assert(a[i].got[v] == a[0].got[v]);

    TrjittSimProgram *full = NULL, *bad = NULL;
    size_t n = 0U;
    uint8_t *e = variant_elf(0U, &n);
    assert(trjitt_sim_program_store_get(st, e, n, LEAN_SVM_MODE_FULL, &full) == 0 && full != a[0].got[0]);
    memset(e + 120, 0xFF, 8U);          /* not an instruction */
    assert(trjitt_sim_program_store_get(st, e, n, LEAN_SVM_MODE_QUICK, &bad) == -2 && bad == NULL);
    assert(trjitt_sim_program_store_get(st, e, n, LEAN_SVM_MODE_QUICK, &bad) == -2);
    free(e);
    trjitt_sim_program_store_stats(st, &s);
    assert(s.programs == 5U);

    assert(trjitt_sim_program_store_trim(st) == 0U);
    for (uint32_t i = 0U; i < 8U; i++) for (uint32_t v = 0U; v < 4U; v++) trjitt_sim_program_release(a[i].got[v]);
    assert(trjitt_sim_program_store_trim(st) == 4U);
    trjitt_sim_program_store_free(st);      /* before the last reference */
    trjitt_sim_program_release(full);
    printf("  [OK] store: 32 requests from 8 threads compiled 4 programs; rejects are not kept\n");
}

/* ---- derived snapshots against a model ---- */
typedef struct Model { uint64_t lamports, len, seed; Key owner; } Model;
enum { MODEL_N = 700 };

static void model_data(const Model *m, uint8_t *buf) {
    for (uint64_t i = 0U; i < m->len; i++) buf[i] = (uint8_t)(m->seed * 31U + i * 7U);
}
static uint64_t rnd(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }

static void check_model(const TrjittSimSnapshot *s, const Model *m) {
    uint8_t want[4096];
    for (uint32_t i = 0U; i < MODEL_N; i++) {
        TrjittSimAccountView v;
        int rc = trjitt_sim_snapshot_get_account(s, key_num(0x60, i).b, &v);
        if (m[i].lamports == 0U) { assert(rc != 0 || v.lamports == 0U); continue; }
        assert(rc == 0 && v.lamports == m[i].lamports && v.data_len == m[i].len);
        assert(memcmp(v.owner, m[i].owner.b, 32U) == 0);
        model_data(&m[i], want);
        assert(m[i].len == 0U || memcmp(v.data, want, m[i].len) == 0);
    }
}

static void random_update(uint64_t *rs, Model *m, TrjittSimAccountUpdate *u, Key *keys, uint8_t (*data)[4096]) {
    uint32_t i = (uint32_t)(rnd(rs) % MODEL_N);
    m[i].lamports = (rnd(rs) % 5U == 0U) ? 0U : rnd(rs) % SOL + 1U;
    m[i].len   = rnd(rs) % 4096U;
    m[i].seed  = rnd(rs);
    m[i].owner = key_fill((uint8_t)(rnd(rs) % 3U + 1U));
    *keys = key_num(0x60, i);
    model_data(&m[i], *data);
    *u = (TrjittSimAccountUpdate){ .pubkey = keys->b, .owner = m[i].owner.b, .lamports = m[i].lamports,
                                   .data = *data, .data_len = m[i].len, .rent_epoch = UINT64_MAX };
}

static void test_derive(void) {
    enum { LIVE = 12, STEPS = 400, MAX_U = 40 };
    static Model model[LIVE][MODEL_N];
    static Key keys[MAX_U];
    static uint8_t data[MAX_U][4096];
    TrjittSimSnapshot *snap[LIVE] = { NULL };
    TrjittSimAccountUpdate u[MAX_U];
    uint64_t rs = 0x9E3779B97F4A7C15ULL;
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();

    memset(model, 0, sizeof(model));
    snap[0] = trjitt_sim_snapshot_new_in_store(st, 1U, 151U);
    for (uint32_t p = 0U; p < 3U; p++) {
        assert(trjitt_sim_snapshot_add_program(snap[0], key_num(0x61, p).b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
    }
    uint8_t alt[2][32];
    memset(alt, 0xAB, sizeof(alt));
    assert(trjitt_sim_snapshot_add_alt(snap[0], key_fill(0x62).b, (const uint8_t (*)[32])alt, 1U) == 0);
    assert(trjitt_sim_snapshot_derive_delta(snap[0], NULL, 0U) == NULL);   /* unsealed parent */
    assert(trjitt_sim_snapshot_seal(snap[0]) == 0);
    trjitt_sim_program_store_free(st);      /* the snapshots keep it */

    for (uint32_t step = 0U; step < STEPS; step++) {
        /* Derive slot `to` from a random live snapshot: chains and forks. */
        uint32_t from = 0U, to;
        do { from = (uint32_t)(rnd(&rs) % LIVE); } while (!snap[from]);
        do { to = (uint32_t)(rnd(&rs) % LIVE); } while (to == from);
        memcpy(model[to], model[from], sizeof(model[to]));
        uint32_t n = (uint32_t)(rnd(&rs) % MAX_U);
        for (uint32_t k = 0U; k < n; k++) random_update(&rs, model[to], &u[k], &keys[k], &data[k]);
        TrjittSimSnapshot *child = trjitt_sim_snapshot_derive_delta(snap[from], u, n);
        assert(child != NULL);
        memset(data, 0xDD, sizeof(data));   /* the snapshot has its own copy */
        if (step % 7U == 0U) {
            assert(trjitt_sim_snapshot_add_alt(child, key_fill(0x62).b, (const uint8_t (*)[32])alt, 2U) == 0);
            assert(trjitt_sim_snapshot_add_program(child, key_num(0x61, step).b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
        }
        assert(trjitt_sim_snapshot_seal(child) == 0);
        assert(trjitt_sim_snapshot_add_account(child, PAYER.b, PAYER.b, 1U, NULL, 0U, 0U, 0U) == -1);
        trjitt_sim_snapshot_free(snap[to]);     /* any generation, in any order */
        snap[to] = child;
        check_model(snap[to], model[to]);
        check_model(snap[from], model[from]);
    }
    for (uint32_t i = 0U; i < LIVE; i++) if (snap[i]) check_model(snap[i], model[i]);
    for (uint32_t i = 0U; i < LIVE; i++) trjitt_sim_snapshot_free(snap[(i * 5U) % LIVE]);

    /* Closed accounts do not pile up for ever. */
    TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1U, 151U);
    assert(trjitt_sim_snapshot_seal(s) == 0);
    for (uint32_t round = 0U; round < 40U; round++) {
        static TrjittSimAccountUpdate big[1000];
        static Key bk[1000];
        for (uint32_t k = 0U; k < 1000U; k++) {
            bk[k] = key_num(0x63, (uint64_t)(round / 2U) * 1000U + k);
            big[k] = (TrjittSimAccountUpdate){ .pubkey = bk[k].b, .owner = SYSTEM_ID.b, .lamports = (round & 1U) ? 0U : 5U };
        }
        TrjittSimSnapshot *c = trjitt_sim_snapshot_derive_delta(s, big, 1000U);
        assert(c && trjitt_sim_snapshot_seal(c) == 0);
        trjitt_sim_snapshot_free(s);
        s = c;
        assert(trjitt_sim_snapshot_account_count(s) <= 7000U);
    }
    trjitt_sim_snapshot_free(s);
    printf("  [OK] derive: %u derivations over chains and forks equal the model, parents freed in any order\n", (unsigned)STEPS);
}

/* ---- tips advancing under load ---- */
static Key COUNTER, PROG;
static void counter_tx(TTx *t) {
    static const uint64_t lens[1] = { 8U };
    TIx *ix = (TIx *)calloc(1, sizeof(*ix));
    Script sc = { .len = 0U };
    s_add(&sc, acct_va(lens, 0U) + A_DATA, 1U);
    s_return(&sc, acct_va(lens, 0U) + A_DATA);
    s_end(&sc);
    ix->prog = PROG;
    ix_acct(ix, COUNTER, KF_W);
    ix_script(ix, &sc);
    compile_tx(t, PAYER, ix, 1U);
    /* `compile_tx` points into `ix`; keep the bytes with the transaction. */
    uint8_t *d = (uint8_t *)malloc(ix->data_len);
    memcpy(d, ix->data, ix->data_len);
    t->ixs[0].data = d;
    free(ix);
}

typedef struct SimArg { TrjittSimSnapshot *const *snaps; uint32_t *tip; int *stop; uint64_t runs; } SimArg;
static void *sim_thread(void *p) {
    SimArg *a = (SimArg *)p;
    TTx t;
    counter_tx(&t);
    TrjittSimResult *r = (TrjittSimResult *)malloc(sizeof(*r));
    TrjittSimWorker *w = NULL;
    while (!__atomic_load_n(a->stop, __ATOMIC_ACQUIRE)) {
        uint32_t tip = __atomic_load_n(a->tip, __ATOMIC_ACQUIRE);
        const TrjittSimSnapshot *s = __atomic_load_n(&a->snaps[tip], __ATOMIC_ACQUIRE);
        if (!w) w = trjitt_sim_worker_new(s);
        assert(trjitt_sim_worker_bind_snapshot(w, s) == 0);
        assert(trjitt_sim_transaction(w, &t.tx, NULL, r) == 0);
        assert(r->err.kind == TRJITT_SIM_OK && rd64(r->return_data.data) == (uint64_t)tip + 1U);
        trjitt_sim_result_clear(r);
        a->runs++;
    }
    trjitt_sim_worker_free(w);
    free((void *)(uintptr_t)t.ixs[0].data);
    free(r);
    return NULL;
}

static void test_concurrent_tips(void) {
    enum { TIPS = 300 };
    static TrjittSimSnapshot *snaps[TIPS];
    static uint32_t tip;
    static int stop;
    uint8_t v[8];
    snaps[0] = trjitt_sim_snapshot_new(1U, 151U);
    assert(trjitt_sim_snapshot_add_program(snaps[0], PROG.b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
    add_acct(snaps[0], PAYER, SYSTEM_ID, SOL, NULL, 0U);
    wr64(v, 0U);
    add_acct(snaps[0], COUNTER, PROG, SOL, v, 8U);
    assert(trjitt_sim_snapshot_seal(snaps[0]) == 0);
    SimArg a[4];
    pthread_t th[4];
    for (uint32_t i = 0U; i < 4U; i++) {
        a[i] = (SimArg){ snaps, &tip, &stop, 0U };
        assert(pthread_create(&th[i], NULL, sim_thread, &a[i]) == 0);
    }
    for (uint32_t k = 1U; k < TIPS; k++) {
        wr64(v, k);
        TrjittSimAccountUpdate u = { .pubkey = COUNTER.b, .owner = PROG.b, .lamports = SOL, .data = v, .data_len = 8U,
                                     .rent_epoch = UINT64_MAX };
        TrjittSimSnapshot *c = trjitt_sim_snapshot_derive_delta(snaps[k - 1U], &u, 1U);
        assert(c && trjitt_sim_snapshot_seal(c) == 0);
        __atomic_store_n(&snaps[k], c, __ATOMIC_RELEASE);
        __atomic_store_n(&tip, k, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&stop, 1, __ATOMIC_RELEASE);
    uint64_t runs = 0U;
    for (uint32_t i = 0U; i < 4U; i++) { pthread_join(th[i], NULL); runs += a[i].runs; }
    for (uint32_t k = 0U; k < TIPS; k++) trjitt_sim_snapshot_free(snaps[k]);
    printf("  [OK] %u tips derived while 4 threads ran %" PRIu64 " simulations, each on the tip it bound\n", (unsigned)TIPS, runs);
}

/* ---- tip-to-first-quote ---- */
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void bench_tip(const char *elf_path, uint32_t n_progs, uint32_t n_accts, uint32_t n_changed, int rebuilds) {
    FILE *f = fopen(elf_path, "rb");
    assert(f != NULL);
    fseek(f, 0, SEEK_END);
    size_t len = (size_t)ftell(f);
    rewind(f);
    uint8_t *elf = (uint8_t *)malloc(len + 8U);
    assert(fread(elf, 1U, len, f) == len);
    fclose(f);

    TTx t;
    counter_tx(&t);
    TrjittSimQuotePatch q = { .probe_src_acct = 0xFFU, .probe_dst_acct = 0xFFU };
    TrjittSimQuoteOut   o;
    uint8_t *data = (uint8_t *)malloc(1024U);
    memset(data, 7, 1024U);

    TrjittSimSnapshot *s = NULL;
    /* A rebuild as the engine did it before: every program compiled, every account copied. A new
     * default store each time (nothing keeps the programs once the snapshot is gone). */
    for (int r = 0; r < rebuilds; r++) {
        trjitt_sim_snapshot_free(s);
        uint64_t t0 = now_ns();
        s = trjitt_sim_snapshot_new(1U, 151U);
        for (uint32_t p = 0U; p < n_progs; p++) {
            memcpy(elf + len, &p, 4U);      /* trailing bytes: same code, another ELF */
            memset(elf + len + 4U, 0, 4U);
            assert(trjitt_sim_snapshot_add_program(s, key_num(0x65, p).b, elf, len + 8U, LEAN_SVM_MODE_QUICK) == 0);
        }
        assert(trjitt_sim_snapshot_add_program(s, PROG.b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
        add_acct(s, PAYER, SYSTEM_ID, SOL, NULL, 0U);
        add_acct(s, COUNTER, PROG, SOL, data, 8U);
        for (uint32_t i = 0U; i < n_accts; i++) add_acct(s, key_num(0x64, i), PROG, SOL, data, 165U + (i % 8U) * 64U);
        assert(trjitt_sim_snapshot_seal(s) == 0);
        printf("TIP_REBUILD programs=%u accounts=%u ms=%.2f\n", n_progs, n_accts, (double)(now_ns() - t0) / 1e6);
    }
    TrjittSimEngine *eng = trjitt_sim_engine_new(s, 1U);
    assert(trjitt_sim_quote_batch(eng, &t.tx, &q, 1U, TRJITT_SIM_GEAR_2_MULTICORE_COW, &o, NULL) == 0 && o.err.kind == 0U);

    enum { REPS = 101 };
    static uint64_t total[REPS], derive[REPS], freed[REPS];
    TrjittSimAccountUpdate *u = (TrjittSimAccountUpdate *)calloc(n_changed, sizeof(*u));
    Key *k = (Key *)calloc(n_changed, sizeof(*k));
    uint64_t rs = 88172645463325252ULL;
    for (uint32_t r = 0U; r < REPS; r++) {
        for (uint32_t i = 0U; i < n_changed; i++) {
            /* 1% of the updates are accounts the snapshot has not seen. */
            uint64_t id = (i % 100U == 0U) ? (uint64_t)n_accts + r * 1000U + i : rnd(&rs) % n_accts;
            k[i] = key_num(0x64, id);
            u[i] = (TrjittSimAccountUpdate){ .pubkey = k[i].b, .owner = PROG.b, .lamports = SOL + r, .data = data,
                                             .data_len = 165U + (id % 8U) * 64U, .rent_epoch = UINT64_MAX };
        }
        uint8_t bh[32];
        memset(bh, (int)r, 32U);
        TrjittSimClock clk = { .slot = r + 2U };
        uint64_t t0 = now_ns();
        TrjittSimSnapshot *c = trjitt_sim_snapshot_derive_delta(s, u, n_changed);
        uint64_t t1 = now_ns();
        assert(c != NULL);
        (void)trjitt_sim_snapshot_set_clock(c, &clk);
        (void)trjitt_sim_snapshot_add_blockhash(c, bh);
        (void)trjitt_sim_snapshot_set_last_valid_block_height(c, r + 152U);
        (void)trjitt_sim_snapshot_seal(c);
        assert(trjitt_sim_engine_update_snapshot(eng, c) == 0);
        assert(trjitt_sim_quote_batch(eng, &t.tx, &q, 1U, TRJITT_SIM_GEAR_2_MULTICORE_COW, &o, NULL) == 0);
        uint64_t t2 = now_ns();
        assert(o.err.kind == TRJITT_SIM_OK);
        trjitt_sim_snapshot_free(s);
        freed[r]  = now_ns() - t2;
        derive[r] = t1 - t0;
        total[r]  = t2 - t0;
        s = c;
    }
    qsort(total, REPS, 8U, cmp_u64); qsort(derive, REPS, 8U, cmp_u64); qsort(freed, REPS, 8U, cmp_u64);
    printf("TIP_DERIVE programs=%u accounts=%u changed=%u tip_to_first_quote_ms p50=%.3f p99=%.3f max=%.3f"
           " derive_p50=%.3f free_parent_p50=%.3f\n", n_progs, n_accts, n_changed,
           (double)total[REPS / 2] / 1e6, (double)total[REPS - 2] / 1e6, (double)total[REPS - 1] / 1e6,
           (double)derive[REPS / 2] / 1e6, (double)freed[REPS / 2] / 1e6);
    trjitt_sim_engine_free(eng);
    trjitt_sim_snapshot_free(s);
    free((void *)(uintptr_t)t.ixs[0].data);
    free(u); free(k); free(data); free(elf);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    PAYER = key_fill(0x11); COUNTER = key_fill(0x12); PROG = key_fill(0x13);
    g_elf = build_script_elf(&g_elf_len);
    if (argc > 2 && strcmp(argv[1], "--bench") == 0) {
        bench_tip(argv[2], 100U, 100000U, 2000U, 2);
        bench_tip(argv[2], 1U, 1000000U, 2000U, 1);
        free(g_elf);
        return 0;
    }
    test_store();
    test_derive();
    test_concurrent_tips();
    free(g_elf);
    printf("ALL program store checks PASSED\n");
    return 0;
}
