/*
 * sim/bench_provider_sim.c
 * Head-to-Head Provider RPC Simulation, Jito 5-Tx Bundle Simulation, and
 * Counterfactual DEX Quote Sweep Benchmark Suite (`1T` & `8T`):
 *
 *   1. `O(1)` `sim_epoch++` Reset Latency (`ns/reset`),
 *   2. Helius RPC `simulateTransaction` (`p50`, `p95`, `p99` `us`, `1T` & `8T` QPS)
 *      on Real Mainnet Slot `482,653,434` Multi-Contract Mix (`tx40`, `tx49`, `tx285`,
 *      `tx356`, `route296`, `route302`),
 *   3. Ordered Jito 5-Tx `simulateBundle` (`p50`, `p99` `us`, `1T` & `8T` bundles/s),
 *   4. Homogeneous Counterfactual Quote Sweeps (`N = 8, 64, 512, 4096, 16384`) on:
 *      - `spl_token_2022.so` (`182 B` `TransferFeeConfig` `__multi3`),
 *      - Real Mainnet Orca Whirlpool (`285.bin`, `45,838` CU/swap),
 *      - Real Mainnet Orca Whirlpool + Token-2022 `TransferFeeConfig` (`fee.bin`, `56,675` CU/swap),
 *      comparing `AVX-512 SIMD-8` (`1T` & `8T`) vs Zero-Clone `64 B`-CoW `trjitt` (`1T` & `8T`).
 */
#define _GNU_SOURCE
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_simd_batch.h"
#include "trjitt_sim_engine.h"

/* Every check here is an `assert`, several with side effects: keep them in release builds. */
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline void wr16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static inline void wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static double pct_us(uint64_t *sorted_ns, size_t n, double p) {
    if (n == 0U) return 0.0;
    size_t idx = (size_t)((double)(n - 1U) * p);
    if (idx >= n) idx = n - 1U;
    return (double)sorted_ns[idx] / 1000.0;
}

static uint8_t *load_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    uint8_t *b = (uint8_t *)malloc((size_t)sz);
    assert(b != NULL);
    assert(fread(b, 1U, (size_t)sz, f) == (size_t)sz);
    fclose(f);
    *out_len = (size_t)sz;
    return b;
}

/* `BENCH_ONLY=token,mix,bundle,whirl,clob,reset` runs a subset; `BENCH_NO_SIMD=1` skips the
 * lockstep gear; `BENCH_REPS=<n>` repeats each large sweep (profiling). */
static int bench_wants(const char *section) {
    const char *only = getenv("BENCH_ONLY");
    if (!only || !*only) return 1;
    size_t n = strlen(section);
    for (const char *p = only; *p; ) {
        const char *e = strchr(p, ',');
        size_t len = e ? (size_t)(e - p) : strlen(p);
        if (len == n && memcmp(p, section, n) == 0) return 1;
        if (!e) break;
        p = e + 1;
    }
    return 0;
}

static uint32_t bench_env_u32(const char *name, uint32_t dflt) {
    const char *v = getenv(name);
    return (v && *v) ? (uint32_t)strtoul(v, NULL, 10) : dflt;
}

/* `BENCH_PIN_CPUS=1,2,3`: thread `t` of every multi-threaded section runs on the `t`-th listed
 * CPU (needed on boxes that boot with `isolcpus=domain`, where unpinned threads never spread). */
static uint32_t g_pin_cpus[64];
static uint32_t g_pin_count;

static void bench_parse_pin_cpus(void) {
    const char *v = getenv("BENCH_PIN_CPUS");
    while (v && *v && g_pin_count < 64U) {
        char *end = NULL;
        g_pin_cpus[g_pin_count++] = (uint32_t)strtoul(v, &end, 10);
        if (!end || *end != ',') break;
        v = end + 1;
    }
}

static void bench_pin_self(uint32_t thread_index) {
#if defined(__linux__)
    if (g_pin_count == 0U) return;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(g_pin_cpus[thread_index % g_pin_count], &set);
    (void)pthread_setaffinity_np(pthread_self(), sizeof(set), &set);
#else
    (void)thread_index;
#endif
}

static TrjittSimEngine *bench_engine_new(const TrjittSimSnapshot *snap, uint32_t threads) {
    TrjittSimEngine *eng = trjitt_sim_engine_new(snap, threads);
    assert(eng != NULL);
    if (g_pin_count > 0U) (void)trjitt_sim_engine_set_affinity(eng, g_pin_cpus, g_pin_count);
    return eng;
}

static const uint8_t SPL_TOKEN_2022_ID[32] = {
    6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
    188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
    13,  39,  254, 189, 249, 40,  216, 161, 139, 252
};

/* ============================================================================
 * 1. Mainnet Slot `482,653,434` Multi-Contract `simulateTransaction` Mix
 *    (`tx40`, `tx49`, `tx285`, `tx356`, `route296`, `route302`)
 * ============================================================================ */

typedef struct MixThreadCtx {
    const TrjittSimLoadedFixture *fixs;
    size_t                        n_fix;
    size_t                        total_ops;
    size_t                       *shared_cursor;
    uint64_t                      cu_sum;
    uint32_t                      thread_index;
} MixThreadCtx;

static void *mix_worker_fn(void *arg) {
    MixThreadCtx *mc = (MixThreadCtx *)arg;
    bench_pin_self(mc->thread_index);
    /* Pre-bind one dedicated `TrjittSimWorker` per distinct snapshot fixture on this thread */
    TrjittSimWorker *ws[8] = {0};
    for (size_t i = 0U; i < mc->n_fix; i++) {
        ws[i] = trjitt_sim_worker_new(mc->fixs[i].snapshot);
        assert(ws[i] != NULL);
    }

    uint64_t local_cu = 0ULL;
    for (;;) {
        size_t base = __atomic_fetch_add(mc->shared_cursor, 8U, __ATOMIC_RELAXED);
        if (base >= mc->total_ops) break;
        size_t lim = (base + 8U < mc->total_ops) ? (base + 8U) : mc->total_ops;
        for (size_t k = base; k < lim; k++) {
            size_t fi = k % mc->n_fix;
            TrjittSimOptions opts;
            memset(&opts, 0, sizeof(opts));
            opts.replace_recent_blockhash = 1U;
            opts.collect_logs             = 1U;
            opts.collect_inner_ixs        = 1U;
            opts.collect_return_data      = 1U;
            opts.default_cu_limit         = mc->fixs[fi].default_cu_limit;
            opts.lamports_per_signature   = UINT64_MAX;

            TrjittSimResult res;
            int rc = trjitt_sim_transaction(ws[fi], &mc->fixs[fi].tx, &opts, &res);
            assert(rc == 0 && res.err.kind == TRJITT_SIM_OK);
            local_cu += res.units_consumed;
            trjitt_sim_result_clear(&res);
        }
    }
    for (size_t i = 0U; i < mc->n_fix; i++) trjitt_sim_worker_free(ws[i]);
    mc->cu_sum = local_cu;
    return NULL;
}

static void bench_mainnet_rpc_mix(const char *fix_dir, const char *elf_dir, uint32_t max_threads) {
    const char *names[6] = {
        "tx40.bin", "tx49.bin", "tx285.bin", "tx356.bin", "route296.bin", "route302.bin"
    };
    TrjittSimLoadedFixture fixs[6];
    size_t n_loaded = 0U;

    for (size_t i = 0U; i < 6U; i++) {
        char path[1024];
        snprintf(path, sizeof(path), "%s/%s", fix_dir, names[i]);
        if (trjitt_sim_load_live_fixture(path, elf_dir, LEAN_SVM_MODE_FULL, &fixs[n_loaded]) == 0) {
            names[n_loaded] = names[i];
            n_loaded++;
        }
    }
    if (n_loaded == 0U) {
        fprintf(stderr, "[SKIP] Mainnet 482653434 mix fixtures missing in %s\n", fix_dir);
        return;
    }

    /* 1T Per-Simulation Latency Distribution (`p50`, `p95`, `p99` in `us`) */
    TrjittSimWorker *ws[6];
    for (size_t i = 0U; i < n_loaded; i++) {
        ws[i] = trjitt_sim_worker_new(fixs[i].snapshot);
        /* Warmup */
        TrjittSimOptions opts = { .replace_recent_blockhash = 1, .collect_logs = 1,
                                  .collect_inner_ixs = 1, .collect_return_data = 1,
                                  .default_cu_limit = fixs[i].default_cu_limit,
                                  .lamports_per_signature = UINT64_MAX };
        TrjittSimResult r;
        assert(trjitt_sim_transaction(ws[i], &fixs[i].tx, &opts, &r) == 0 && r.err.kind == 0);
        trjitt_sim_result_clear(&r);
    }

    /* Per-fixture latency: the mix below blends transactions that differ 3x in size. */
    for (size_t i = 0U; i < n_loaded; i++) {
        enum { PER_FIX = 400 };
        uint64_t fl[PER_FIX];
        uint64_t cu = 0ULL;
        TrjittSimOptions opts = { .replace_recent_blockhash = 1, .collect_logs = 1,
                                  .collect_inner_ixs = 1, .collect_return_data = 1,
                                  .default_cu_limit = fixs[i].default_cu_limit,
                                  .lamports_per_signature = UINT64_MAX };
        for (int k = 0; k < PER_FIX; k++) {
            TrjittSimResult r;
            uint64_t s0 = now_ns();
            (void)trjitt_sim_transaction(ws[i], &fixs[i].tx, &opts, &r);
            fl[k] = now_ns() - s0;
            cu = r.units_consumed;
            trjitt_sim_result_clear(&r);
        }
        qsort(fl, PER_FIX, sizeof(uint64_t), cmp_u64);
        printf("RPC_FIXTURE name=%s cu=%" PRIu64 " p50_us=%.2f p99_us=%.2f min_us=%.2f\n",
               names[i], cu, pct_us(fl, PER_FIX, 0.50), pct_us(fl, PER_FIX, 0.99), (double)fl[0] / 1e3);
    }

    const size_t samples = 1200U;
    uint64_t *lats = (uint64_t *)malloc(samples * sizeof(uint64_t));
    uint64_t total_cu_1t = 0ULL;
    uint64_t t_start = now_ns();
    for (size_t k = 0U; k < samples; k++) {
        size_t fi = k % n_loaded;
        TrjittSimOptions opts = { .replace_recent_blockhash = 1, .collect_logs = 1,
                                  .collect_inner_ixs = 1, .collect_return_data = 1,
                                  .default_cu_limit = fixs[fi].default_cu_limit,
                                  .lamports_per_signature = UINT64_MAX };
        TrjittSimResult r;
        uint64_t s0 = now_ns();
        (void)trjitt_sim_transaction(ws[fi], &fixs[fi].tx, &opts, &r);
        lats[k] = now_ns() - s0;
        total_cu_1t += r.units_consumed;
        trjitt_sim_result_clear(&r);
    }
    uint64_t dt_1t = now_ns() - t_start;
    qsort(lats, samples, sizeof(uint64_t), cmp_u64);
    double qps_1t = (double)samples * 1e9 / (double)dt_1t;
    double gcu_1t = (double)total_cu_1t / (double)dt_1t;

    printf("RPC_MIX_1T count=%zu p50_us=%.2f p95_us=%.2f p99_us=%.2f qps=%.1f gcu_s=%.4f\n",
           samples, pct_us(lats, samples, 0.50), pct_us(lats, samples, 0.95),
           pct_us(lats, samples, 0.99), qps_1t, gcu_1t);
    free(lats);
    for (size_t i = 0U; i < n_loaded; i++) trjitt_sim_worker_free(ws[i]);

    /* Multi-Thread (`max_threads`, e.g. 8T) Sustained QPS */
    if (max_threads > 1U) {
        const size_t mt_ops = 4800U;
        size_t cursor = 0U;
        pthread_t *ths = (pthread_t *)calloc(max_threads, sizeof(pthread_t));
        MixThreadCtx *ctxs = (MixThreadCtx *)calloc(max_threads, sizeof(MixThreadCtx));

        uint64_t mt_t0 = now_ns();
        for (uint32_t t = 0U; t < max_threads; t++) {
            ctxs[t] = (MixThreadCtx){ fixs, n_loaded, mt_ops, &cursor, 0ULL, t };
            if (t > 0U) pthread_create(&ths[t], NULL, mix_worker_fn, &ctxs[t]);
        }
        mix_worker_fn(&ctxs[0]);
        for (uint32_t t = 1U; t < max_threads; t++) pthread_join(ths[t], NULL);
        uint64_t dt_mt = now_ns() - mt_t0;

        uint64_t mt_cu = 0ULL;
        for (uint32_t t = 0U; t < max_threads; t++) mt_cu += ctxs[t].cu_sum;
        printf("RPC_MIX_%uT count=%zu wall_ms=%.3f qps=%.1f gcu_s=%.4f\n",
               max_threads, mt_ops, (double)dt_mt / 1e6,
               (double)mt_ops * 1e9 / (double)dt_mt, (double)mt_cu / (double)dt_mt);
        free(ths);
        free(ctxs);
    }

    for (size_t i = 0U; i < n_loaded; i++) trjitt_sim_loaded_fixture_free(&fixs[i]);
}

/* ============================================================================
 * 2. Ordered Jito 5-Tx `simulateBundle` (`1T` & `8T` Sustained Bundles/s)
 *    5-Tx Whirlpool + Token-2022 `TransferFeeConfig` Bundle!
 * ============================================================================ */

typedef struct BundleThreadCtx {
    const TrjittSimSnapshot *snap;
    const TrjittSimTx       *bundle_txs;
    const TrjittSimOptions  *bundle_opts;
    size_t                   total_bundles;
    size_t                  *shared_cursor;
    uint64_t                 cu_sum;
    uint32_t                 thread_index;
} BundleThreadCtx;

static void *bundle_worker_fn(void *arg) {
    BundleThreadCtx *bc = (BundleThreadCtx *)arg;
    bench_pin_self(bc->thread_index);
    TrjittSimWorker *w = trjitt_sim_worker_new(bc->snap);
    uint64_t cu = 0ULL;
    for (;;) {
        size_t idx = __atomic_fetch_add(bc->shared_cursor, 4U, __ATOMIC_RELAXED);
        if (idx >= bc->total_bundles) break;
        size_t lim = (idx + 4U < bc->total_bundles) ? (idx + 4U) : bc->total_bundles;
        for (size_t b = idx; b < lim; b++) {
            TrjittSimResult tx_res[5];
            TrjittSimBundleResult bres;
            int rc = trjitt_sim_bundle(w, bc->bundle_txs, 5U, bc->bundle_opts, tx_res, &bres);
            assert(rc == 0 && bres.succeeded == 1U && bres.executed_count == 5U);
            cu += bres.total_units_consumed;
            for (int k = 0; k < 5; k++) trjitt_sim_result_clear(&tx_res[k]);
        }
    }
    trjitt_sim_worker_free(w);
    bc->cu_sum = cu;
    return NULL;
}

static void bench_jito_5tx_bundles(const char *fix_dir, const char *elf_dir, uint32_t max_threads) {
    char p285[1024];
    snprintf(p285, sizeof(p285), "%s/285.bin", fix_dir);
    TrjittSimLoadedFixture fix;
    if (trjitt_sim_load_live_fixture(p285, elf_dir, LEAN_SVM_MODE_FULL, &fix) != 0) return;

    /* Construct a 5-transaction ordered Jito bundle (`tx_0 .. tx_4`) executing 5 sequential
     * swaps against the shared Whirlpool pool (each swap mutates pool liquidity/sqrt_price/tick
     * so `tx_{k+1}` genuinely depends on `tx_k`'s dirty `64 B` CoW lines!). */
    TrjittSimTx      b_txs[5];
    TrjittSimCompiledIx b_ixs[5];
    uint8_t          b_data[5][64];
    TrjittSimOptions b_opts[5];

    uint64_t base_amt = rd64(fix.tx.instructions[0].data + 8U) / 16ULL;
    for (int i = 0; i < 5; i++) {
        b_txs[i] = fix.tx;
        b_ixs[i] = fix.tx.instructions[0];
        memcpy(b_data[i], b_ixs[i].data, b_ixs[i].data_len);
        wr64(b_data[i] + 8U, base_amt + (uint64_t)i * 1000ULL);
        /* Zero minimum out threshold (`other_amount_threshold` @ offset 16) for sequential 5-swap bundle */
        wr64(b_data[i] + 16U, 0ULL);
        b_ixs[i].data = b_data[i];
        b_txs[i].instructions = &b_ixs[i];

        memset(&b_opts[i], 0, sizeof(TrjittSimOptions));
        b_opts[i].replace_recent_blockhash = 1U;
        b_opts[i].collect_logs             = 1U;
        b_opts[i].collect_inner_ixs        = 1U;
        b_opts[i].default_cu_limit         = fix.default_cu_limit;
    }

    TrjittSimWorker *w = trjitt_sim_worker_new(fix.snapshot);
    /* Warmup + verify all 5 sequential Whirlpool swaps succeed! */
    {
        TrjittSimResult tr[5];
        TrjittSimBundleResult br;
        assert(trjitt_sim_bundle(w, b_txs, 5U, b_opts, tr, &br) == 0);
        assert(br.succeeded == 1U && br.executed_count == 5U);
        for (int k = 0; k < 5; k++) trjitt_sim_result_clear(&tr[k]);
    }

    const size_t n_b1 = 400U;
    uint64_t *lats = (uint64_t *)malloc(n_b1 * sizeof(uint64_t));
    uint64_t cu_1t = 0ULL;
    uint64_t t0 = now_ns();
    for (size_t b = 0U; b < n_b1; b++) {
        TrjittSimResult tr[5];
        TrjittSimBundleResult br;
        uint64_t s0 = now_ns();
        (void)trjitt_sim_bundle(w, b_txs, 5U, b_opts, tr, &br);
        lats[b] = now_ns() - s0;
        cu_1t += br.total_units_consumed;
        for (int k = 0; k < 5; k++) trjitt_sim_result_clear(&tr[k]);
    }
    uint64_t dt_1t = now_ns() - t0;
    qsort(lats, n_b1, sizeof(uint64_t), cmp_u64);
    printf("JITO_BUNDLE5_1T bundles=%zu p50_us=%.2f p99_us=%.2f bundles_s=%.1f txs_s=%.1f gcu_s=%.4f\n",
           n_b1, pct_us(lats, n_b1, 0.50), pct_us(lats, n_b1, 0.99),
           (double)n_b1 * 1e9 / (double)dt_1t, (double)(n_b1 * 5U) * 1e9 / (double)dt_1t,
           (double)cu_1t / (double)dt_1t);
    free(lats);
    trjitt_sim_worker_free(w);

    if (max_threads > 1U) {
        const size_t n_bmt = 1600U;
        size_t cursor = 0U;
        pthread_t *ths = (pthread_t *)calloc(max_threads, sizeof(pthread_t));
        BundleThreadCtx *ctxs = (BundleThreadCtx *)calloc(max_threads, sizeof(BundleThreadCtx));
        uint64_t mt0 = now_ns();
        for (uint32_t t = 0U; t < max_threads; t++) {
            ctxs[t] = (BundleThreadCtx){ fix.snapshot, b_txs, b_opts, n_bmt, &cursor, 0ULL, t };
            if (t > 0U) pthread_create(&ths[t], NULL, bundle_worker_fn, &ctxs[t]);
        }
        bundle_worker_fn(&ctxs[0]);
        for (uint32_t t = 1U; t < max_threads; t++) pthread_join(ths[t], NULL);
        uint64_t dmt = now_ns() - mt0;
        uint64_t mt_cu = 0ULL;
        for (uint32_t t = 0U; t < max_threads; t++) mt_cu += ctxs[t].cu_sum;
        printf("JITO_BUNDLE5_%uT bundles=%zu wall_ms=%.3f bundles_s=%.1f txs_s=%.1f gcu_s=%.4f\n",
               max_threads, n_bmt, (double)dmt / 1e6,
               (double)n_bmt * 1e9 / (double)dmt, (double)(n_bmt * 5U) * 1e9 / (double)dmt,
               (double)mt_cu / (double)dmt);
        free(ths);
        free(ctxs);
    }

    trjitt_sim_loaded_fixture_free(&fix);
}

/* ============================================================================
 * 3. Homogeneous Counterfactual Quote Sweeps (`N = 8, 64, 512, 4096, 16384`)
 * ============================================================================ */

static void run_quote_sweep_matrix(const char *label,
                                   const TrjittSimSnapshot *snap,
                                   const TrjittSimTx *base_tx,
                                   uint64_t base_amount,
                                   uint32_t patch_offset,
                                   uint8_t dst_tidx,
                                   uint16_t withheld_off,
                                   uint32_t max_threads) {
    const size_t sizes[5] = { 8U, 64U, 512U, 4096U, 16384U };
    const size_t max_n = 16384U;

    TrjittSimQuotePatch *patches = (TrjittSimQuotePatch *)calloc(max_n, sizeof(TrjittSimQuotePatch));
    TrjittSimQuoteOut   *out_ref = (TrjittSimQuoteOut *)calloc(max_n, sizeof(TrjittSimQuoteOut));
    TrjittSimQuoteOut   *out_cmp = (TrjittSimQuoteOut *)calloc(max_n, sizeof(TrjittSimQuoteOut));
    for (size_t i = 0U; i < max_n; i++) {
        patches[i].ix_index        = 0U;
        patches[i].data_offset     = patch_offset;
        patches[i].data_len        = 8U;
        wr64(patches[i].bytes, base_amount + (uint64_t)i);
        patches[i].probe_src_acct  = 0xFFU;
        patches[i].probe_dst_acct  = dst_tidx;
        patches[i].balance_offset  = 64U;
        patches[i].withheld_offset = withheld_off;
    }

    uint32_t t_list[2] = { 1U, max_threads };
    size_t n_t = (max_threads > 1U) ? 2U : 1U;

    for (size_t ti = 0U; ti < n_t; ti++) {
        uint32_t nt = t_list[ti];
        TrjittSimEngine *eng = bench_engine_new(snap, nt);
        /* Warmup */
        TrjittSimBatchStats wst;
        if (!bench_env_u32("BENCH_NO_SIMD", 0U)) {
            (void)trjitt_sim_quote_batch(eng, base_tx, patches, 8U, TRJITT_SIM_GEAR_1_SIMD, out_cmp, &wst);
            (void)trjitt_sim_quote_batch(eng, base_tx, patches, 8U, TRJITT_SIM_GEAR_1_LOCKSTEP, out_cmp, &wst);
        }
        (void)trjitt_sim_quote_batch(eng, base_tx, patches, 8U, TRJITT_SIM_GEAR_2_MULTICORE_COW, out_ref, &wst);

        for (size_t si = 0U; si < 5U; si++) {
            size_t n = sizes[si];
            uint32_t reps = (n <= 64U) ? 41U : ((n <= 512U) ? 11U : 5U);
            reps = bench_env_u32("BENCH_REPS", reps);
            if (reps > 64U) reps = 64U;
            uint64_t ns[64];

            /* Gear 2: native `trjitt` on the worker pool */
            TrjittSimBatchStats st_cow;
            for (uint32_t r = 0U; r < reps; r++) {
                (void)trjitt_sim_quote_batch(eng, base_tx, patches, n,
                                             TRJITT_SIM_GEAR_2_MULTICORE_COW, out_ref, &st_cow);
                ns[r] = st_cow.elapsed_ns;
            }
            qsort(ns, reps, sizeof(uint64_t), cmp_u64);
            printf("SWEEP label=%s engine=trjitt-jit threads=%u used=%u n=%zu best_us=%.2f median_us=%.2f "
                   "quotes_s=%.1f us_per_quote=%.3f gcu_s=%.4f cow_lines=%" PRIu64 "\n",
                   label, nt, st_cow.worker_threads_used, n, (double)ns[0] / 1e3, (double)ns[reps / 2U] / 1e3,
                   (double)n * 1e9 / (double)ns[reps / 2U], (double)ns[reps / 2U] / 1e3 / (double)n,
                   (double)st_cow.total_units_consumed / (double)ns[reps / 2U],
                   st_cow.total_cow_lines_dirtied);

            /* Gear 1, checked quote by quote against Gear 2: the native 8-lane image when the
             * program has one, then the lockstep interpreter. */
            const uint32_t hints[2] = { TRJITT_SIM_GEAR_1_SIMD, TRJITT_SIM_GEAR_1_LOCKSTEP };
            for (int hi = 0; hi < 2 && !bench_env_u32("BENCH_NO_SIMD", 0U); hi++) {
                TrjittSimBatchStats st_simd;
                uint32_t reps_simd = (reps > 5U) ? (reps / 2U) : reps;
                if (hi == 1 && n > 4096U) reps_simd = 1U;
                for (uint32_t r = 0U; r < reps_simd; r++) {
                    (void)trjitt_sim_quote_batch(eng, base_tx, patches, n, hints[hi], out_cmp, &st_simd);
                    ns[r] = st_simd.elapsed_ns;
                }
                for (size_t q = 0U; q < n; q++) {
                    assert(out_cmp[q].err.kind         == out_ref[q].err.kind);
                    assert(out_cmp[q].units_consumed   == out_ref[q].units_consumed);
                    assert(out_cmp[q].post_dst_balance == out_ref[q].post_dst_balance);
                    assert(out_cmp[q].withheld_fee     == out_ref[q].withheld_fee);
                }
                qsort(ns, reps_simd, sizeof(uint64_t), cmp_u64);
                printf("SWEEP label=%s engine=%s-%u threads=%u used=%u n=%zu best_us=%.2f median_us=%.2f "
                       "quotes_s=%.1f us_per_quote=%.3f gcu_s=%.4f\n",
                       label, st_simd.gear1_native ? "simd8-jit" : "lockstep", st_simd.simd_vector_width,
                       nt, st_simd.worker_threads_used, n,
                       (double)ns[0] / 1e3, (double)ns[reps_simd / 2U] / 1e3,
                       (double)n * 1e9 / (double)ns[reps_simd / 2U],
                       (double)ns[reps_simd / 2U] / 1e3 / (double)n,
                       (double)st_simd.total_units_consumed / (double)ns[reps_simd / 2U]);
                if (hi == 0 && !st_simd.gear1_native) break;
            }
        }
        trjitt_sim_engine_free(eng);
    }

    free(patches);
    free(out_ref);
    free(out_cmp);
}

static void bench_token2022_fee_sweeps(uint32_t max_threads) {
    size_t t22_len = 0U;
    uint8_t *t22_elf = load_file("corpus/mainnet/spl_token_2022.so", &t22_len);
    if (!t22_elf) return;

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(trjitt_sim_snapshot_add_program(snap, SPL_TOKEN_2022_ID, t22_elf,
                                           (uint64_t)t22_len, LEAN_SVM_MODE_FULL) == 0);
    uint8_t payer[32], mint[32], src_a[32], dst_a[32], sys_id[32] = {0};
    memset(payer, 0x11, 32U); memset(mint, 0x33, 32U);
    memset(src_a, 0x44, 32U); memset(dst_a, 0x55, 32U);

    uint8_t mdat[278], sdat[182], ddat[182];
    memset(mdat, 0, sizeof(mdat));
    wr32(mdat + 0, 1U); memcpy(mdat + 4, payer, 32U);
    wr64(mdat + 36, 1000000000000ULL); mdat[44] = 6U; mdat[45] = 1U;
    mdat[165] = 1U; wr16(mdat + 166, 1U); wr16(mdat + 168, 108U);
    memcpy(mdat + 170, payer, 32U); memcpy(mdat + 202, payer, 32U);
    wr64(mdat + 250, 5000ULL); wr16(mdat + 258, 100U);
    wr64(mdat + 268, 5000ULL); wr16(mdat + 276, 100U);

    memset(sdat, 0, sizeof(sdat));
    memcpy(sdat, mint, 32U); memcpy(sdat + 32, payer, 32U);
    wr64(sdat + 64, 1000000000ULL); sdat[108] = 1U;
    sdat[165] = 2U; wr16(sdat + 166, 7U); wr16(sdat + 170, 2U); wr16(sdat + 172, 8U);
    memcpy(ddat, sdat, sizeof(sdat));
    wr64(ddat + 64, 500000ULL);

    (void)trjitt_sim_snapshot_add_account(snap, payer, sys_id, 1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX);
    (void)trjitt_sim_snapshot_add_account(snap, mint,  SPL_TOKEN_2022_ID, 10000000ULL, mdat, sizeof(mdat), 0U, UINT64_MAX);
    (void)trjitt_sim_snapshot_add_account(snap, src_a, SPL_TOKEN_2022_ID, 10000000ULL, sdat, sizeof(sdat), 0U, UINT64_MAX);
    (void)trjitt_sim_snapshot_add_account(snap, dst_a, SPL_TOKEN_2022_ID, 10000000ULL, ddat, sizeof(ddat), 0U, UINT64_MAX);
    (void)trjitt_sim_snapshot_seal(snap);

    uint8_t st_keys[5][32];
    memcpy(st_keys[0], payer, 32U);
    memcpy(st_keys[1], src_a, 32U);
    memcpy(st_keys[2], dst_a, 32U);
    memcpy(st_keys[3], mint,  32U);
    memcpy(st_keys[4], SPL_TOKEN_2022_ID, 32U);

    uint8_t ix_accts[4] = { 1U, 3U, 2U, 0U };
    uint8_t ix_data[10] = { 12U, 0,0,0,0,0,0,0,0, 6U };
    wr64(ix_data + 1U, 50000ULL);
    TrjittSimCompiledIx ix = { 4U, ix_accts, 4U, ix_data, 10U };
    TrjittSimTx tx;
    memset(&tx, 0, sizeof(tx));
    tx.num_required_signatures = 1U;
    tx.num_readonly_unsigned   = 2U;
    tx.static_accounts_len     = 5U;
    tx.static_accounts         = (const uint8_t (*)[32])st_keys;
    tx.instructions            = &ix;
    tx.instructions_len        = 1U;

    run_quote_sweep_matrix("token2022_fee", snap, &tx, 50000ULL, 1U, 2U, 174U, max_threads);

    trjitt_sim_snapshot_free(snap);
    free(t22_elf);
}

static void bench_whirlpool_sweeps(const char *fix_dir, const char *elf_dir, uint32_t max_threads) {
    const char *files[2]  = { "285.bin", "fee.bin" };
    const char *labels[2] = { "whirlpool_captured", "whirlpool_token2022_fee" };

    for (int f = 0; f < 2; f++) {
        char path[1024];
        snprintf(path, sizeof(path), "%s/%s", fix_dir, files[f]);
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(path, elf_dir, LEAN_SVM_MODE_FULL, &fix) != 0) continue;

        size_t blen = 0U;
        uint8_t *raw = load_file(path, &blen);
        uint32_t n_progs = rd32(raw + 0);
        const uint8_t *bank = raw + 164U + (size_t)n_progs * 32U;
        const uint8_t *dst_pk = bank + 7U * 96U;
        uint8_t dst_tidx = 0xFFU;
        for (uint8_t k = 0U; k < fix.tx.static_accounts_len; k++) {
            if (memcmp(fix.tx.static_accounts[k], dst_pk, 32U) == 0) { dst_tidx = k; break; }
        }
        uint64_t base_amt = rd64(fix.tx.instructions[0].data + 8U);
        run_quote_sweep_matrix(labels[f], fix.snapshot, &fix.tx, base_amt, 8U,
                               dst_tidx, (f == 1) ? 183U : 0U, max_threads);
        free(raw);
        trjitt_sim_loaded_fixture_free(&fix);
    }
}

/* ============================================================================
 * 4. Large Writable Market State (1 MiB and 4 MiB accounts)
 *
 * Two programs over one large program-owned account, both also run by `litesvm_bench.rs`:
 *   - `bump`:    one 8-byte update at offset 64;
 *   - `scatter`: the same, plus 32 read-modify-write updates at pseudo-random 8-byte slots
 *                spread over the first half of the account (an order-book style touch set).
 * The account is far past the staging limit, so it stays mapped onto the snapshot and each
 * touched 64 B line is copied on write.
 * ============================================================================ */
static const uint8_t CLOB_BUMP_CODE[] = {
    /* 0: ldxdw r4, [r1+0xa0]   */ 0x79, 0x14, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 1: add64 r4, 1           */ 0x07, 0x04, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    /* 2: stxdw [r1+0xa0], r4   */ 0x7b, 0x41, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 3: mov64 r0, 0           */ 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 4: exit                  */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
};
static const uint8_t CLOB_SCATTER_CODE[] = {
    /*  0: ldxdw r6, [r1+0xa0]   seq = data[64..72)        */ 0x79, 0x16, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00,
    /*  1: ldxdw r7, [r1+0x58]   data_len                  */ 0x79, 0x17, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00,
    /*  2: rsh64 r7, 1                                     */ 0x77, 0x07, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    /*  3: add64 r7, -1                                    */ 0x07, 0x07, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
    /*  4: and64 r7, -8          mask over half the account*/ 0x57, 0x07, 0x00, 0x00, 0xf8, 0xff, 0xff, 0xff,
    /*  5: mov64 r8, 0           k                         */ 0xb7, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /*  6: mov64 r3, r6                                    */ 0xbf, 0x63, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /*  7: add64 r3, r8                                    */ 0x0f, 0x83, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /*  8: add64 r3, 0x1234567                             */ 0x07, 0x03, 0x00, 0x00, 0x67, 0x45, 0x23, 0x01,
    /*  9: mov64 r4, r3                                    */ 0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 10: lsh64 r4, 13                                    */ 0x67, 0x04, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00,
    /* 11: xor64 r3, r4                                    */ 0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 12: mov64 r4, r3                                    */ 0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 13: rsh64 r4, 7                                     */ 0x77, 0x04, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00,
    /* 14: xor64 r3, r4                                    */ 0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 15: mov64 r4, r3                                    */ 0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 16: lsh64 r4, 17                                    */ 0x67, 0x04, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00,
    /* 17: xor64 r3, r4                                    */ 0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 18: and64 r3, r7          slot offset               */ 0x5f, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 19: mov64 r4, r1                                    */ 0xbf, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 20: add64 r4, r3                                    */ 0x0f, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 21: ldxdw r5, [r4+0x1060] data[4096 + slot]         */ 0x79, 0x45, 0x60, 0x10, 0x00, 0x00, 0x00, 0x00,
    /* 22: add64 r5, r6                                    */ 0x0f, 0x65, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 23: add64 r5, 1                                     */ 0x07, 0x05, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    /* 24: stxdw [r4+0x1060], r5                           */ 0x7b, 0x54, 0x60, 0x10, 0x00, 0x00, 0x00, 0x00,
    /* 25: add64 r8, 1                                     */ 0x07, 0x08, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    /* 26: jlt   r8, 32, -21 (-> 6)                        */ 0xa5, 0x08, 0xeb, 0xff, 0x20, 0x00, 0x00, 0x00,
    /* 27: add64 r6, 1                                     */ 0x07, 0x06, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    /* 28: stxdw [r1+0xa0], r6   seq += 1                  */ 0x7b, 0x61, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 29: mov64 r0, 0                                     */ 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    /* 30: exit                                            */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
};

static uint8_t *build_text_elf(const uint8_t *code, size_t code_len, size_t *out_len) {
    size_t hdr_len = 64U + 56U;
    size_t elf_len = hdr_len + code_len;
    uint8_t *e = (uint8_t *)calloc(1, elf_len);
    assert(e != NULL);
    e[0] = 0x7f; e[1] = 'E'; e[2] = 'L'; e[3] = 'F';
    e[4] = 2; e[5] = 1; e[6] = 1;
    wr16(e + 16, 3U); wr16(e + 18, 263U); wr32(e + 20, 1U);
    wr64(e + 24, 0x100000000ULL); wr64(e + 32, 64ULL); wr32(e + 48, 3U);
    wr16(e + 52, 64U); wr16(e + 54, 56U); wr16(e + 56, 1U);
    wr32(e + 64 + 0, 1U); wr32(e + 64 + 4, 5U);
    wr64(e + 64 + 8, hdr_len); wr64(e + 64 + 16, 0x100000000ULL);
    wr64(e + 64 + 32, code_len); wr64(e + 64 + 40, code_len);
    wr64(e + 64 + 48, 8ULL);
    memcpy(e + hdr_len, code, code_len);
    *out_len = elf_len;
    return e;
}

static void bench_large_account_writes(uint32_t max_threads) {
    const struct { const char *name; const uint8_t *code; size_t len; } progs[2] = {
        { "bump",    CLOB_BUMP_CODE,    sizeof(CLOB_BUMP_CODE) },
        { "scatter", CLOB_SCATTER_CODE, sizeof(CLOB_SCATTER_CODE) },
    };
    const size_t mb_sizes[2] = { 1U << 20, 4U << 20 };
    uint32_t t_list[2] = { 1U, max_threads };
    size_t n_t = (max_threads > 1U) ? 2U : 1U;

    for (int pi = 0; pi < 2; pi++) {
        size_t elf_len = 0U;
        uint8_t *elf = build_text_elf(progs[pi].code, progs[pi].len, &elf_len);
        for (int mi = 0; mi < 2; mi++) {
            size_t msz = mb_sizes[mi];
            uint8_t *mbuf = (uint8_t *)calloc(1, msz);
            for (size_t k = 0U; k < msz; k += 4096U) mbuf[k] = 0x5AU;
            mbuf[64] = 0x5AU;

            uint8_t clob_pid[32], payer[32], clob_a[32], sys_id[32] = {0};
            memset(clob_pid, 0xC1, 32U); memset(payer, 0x11, 32U); memset(clob_a, 0x77, 32U);

            TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
            assert(trjitt_sim_snapshot_add_program(snap, clob_pid, elf, elf_len, LEAN_SVM_MODE_FULL) == 0);
            (void)trjitt_sim_snapshot_add_account(snap, payer,  sys_id,   1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX);
            (void)trjitt_sim_snapshot_add_account(snap, clob_a, clob_pid, 50000000ULL,   mbuf, msz,  0U, UINT64_MAX);
            (void)trjitt_sim_snapshot_seal(snap);
            free(mbuf);

            uint8_t st_keys[3][32];
            memcpy(st_keys[0], payer,    32U);
            memcpy(st_keys[1], clob_a,   32U);
            memcpy(st_keys[2], clob_pid, 32U);
            uint8_t ix_accts[1] = { 1U };
            uint8_t ix_data[8]  = { 1,0,0,0,0,0,0,0 };
            TrjittSimCompiledIx ix = { 2U, ix_accts, 1U, ix_data, 8U };
            TrjittSimTx tx;
            memset(&tx, 0, sizeof(tx));
            tx.num_required_signatures = 1U;
            tx.num_readonly_unsigned   = 1U;
            tx.static_accounts_len     = 3U;
            tx.static_accounts         = (const uint8_t (*)[32])st_keys;
            tx.instructions            = &ix;
            tx.instructions_len        = 1U;

            /* Post-state fingerprint of one simulation (sum of every 8-byte word), printed so
             * it can be set against the same line from `litesvm_bench`. */
            {
                TrjittSimWorker *w = trjitt_sim_worker_new(snap);
                TrjittSimOptions o;
                memset(&o, 0, sizeof(o));
                o.replace_recent_blockhash = 1U;
                o.requested_accounts       = (const uint8_t (*)[32])&st_keys[1];
                o.requested_accounts_len   = 1U;
                static TrjittSimResult r;
                assert(trjitt_sim_transaction(w, &tx, &o, &r) == 0 && r.err.kind == TRJITT_SIM_OK);
                assert(r.post_account_count == 1U && r.post_accounts[0].data_len == msz);
                uint64_t sum = 0ULL;
                for (size_t k = 0U; k < msz; k += 8U) sum += rd64(r.post_accounts[0].data + k);
                printf("CLOB_STATE program=%s state_mb=%zu cu=%" PRIu64 " word_sum=%" PRIu64 " dirty_lines=%u\n",
                       progs[pi].name, msz >> 20, r.units_consumed, sum, r.cow_lines_dirtied);
                trjitt_sim_result_clear(&r);
                trjitt_sim_worker_free(w);
            }

            const size_t n_ops = 512U;
            TrjittSimQuotePatch *ps = (TrjittSimQuotePatch *)calloc(n_ops, sizeof(TrjittSimQuotePatch));
            TrjittSimQuoteOut   *qs = (TrjittSimQuoteOut *)calloc(n_ops, sizeof(TrjittSimQuoteOut));
            for (size_t q = 0U; q < n_ops; q++) {
                ps[q].ix_index = 0U; ps[q].data_offset = 0U; ps[q].data_len = 8U;
                wr64(ps[q].bytes, 1ULL + (uint64_t)q);
                ps[q].probe_src_acct = 0xFFU; ps[q].probe_dst_acct = 1U;
                ps[q].balance_offset = 64U;   ps[q].withheld_offset = 0U;
            }
            for (size_t ti = 0U; ti < n_t; ti++) {
                TrjittSimEngine *eng = bench_engine_new(snap, t_list[ti]);
                TrjittSimBatchStats st;
                uint64_t ns[9];
                for (int r = 0; r < 11; r++) {
                    (void)trjitt_sim_quote_batch(eng, &tx, ps, n_ops, TRJITT_SIM_GEAR_2_MULTICORE_COW, qs, &st);
                    if (r >= 2) ns[r - 2] = st.elapsed_ns;
                }
                assert(qs[0].err.kind == TRJITT_SIM_OK && qs[0].post_dst_balance == (0x5AULL + 1ULL));
                qsort(ns, 9U, sizeof(uint64_t), cmp_u64);
                printf("CLOB_WRITE_SIM program=%s state_mb=%zu engine=trjitt-jit threads=%u used=%u n=%zu best_us=%.2f "
                       "median_us=%.2f sims_s=%.1f us_per_sim=%.3f cow_bytes_per_sim=%.1f\n",
                       progs[pi].name, msz >> 20, t_list[ti], st.worker_threads_used, n_ops,
                       (double)ns[0] / 1e3, (double)ns[4] / 1e3, (double)n_ops * 1e9 / (double)ns[4],
                       (double)ns[4] / 1e3 / (double)n_ops,
                       (double)(st.total_cow_lines_dirtied * 64ULL) / (double)n_ops);
                trjitt_sim_engine_free(eng);
            }
            free(ps); free(qs);
            trjitt_sim_snapshot_free(snap);
        }
        free(elf);
    }
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    uint32_t max_threads = (argc > 1) ? (uint32_t)atoi(argv[1]) : 8U;
    if (max_threads < 1U) max_threads = 1U;

    bench_parse_pin_cpus();
    bench_pin_self(0U);
    printf("# bench_provider_sim: avx512=%d avx2=%d best_width=%u max_threads=%u pinned_cpus=%u\n",
           trjitt_simd_has_avx512(), trjitt_simd_has_avx2(),
           trjitt_simd_best_width(), max_threads, g_pin_count);
    fflush(stdout);

    /* 0. Pure Epoch Reset Latency */
    if (bench_wants("reset")) {
        TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1ULL, 100ULL);
        (void)trjitt_sim_snapshot_seal(s);
        TrjittSimWorker *w = trjitt_sim_worker_new(s);
        const uint32_t iters = 5000000U;
        uint64_t t0 = now_ns();
        for (uint32_t i = 0U; i < iters; i++) trjitt_sim_worker_reset(w);
        uint64_t dt = now_ns() - t0;
        printf("EPOCH_RESET iters=%u ns_per_reset=%.3f\n", iters, (double)dt / (double)iters);
        trjitt_sim_worker_free(w);
        trjitt_sim_snapshot_free(s);
    }

    if (bench_wants("token")) {
        bench_token2022_fee_sweeps(max_threads);
    }

    if (bench_wants("clob")) bench_large_account_writes(max_threads);

    const char *fix_dir = getenv("LIVE_FIXTURE_DIR");
    const char *elf_dir = getenv("LIVE_ELF_DIR");
    if (fix_dir && elf_dir) {
        if (bench_wants("mix"))    bench_mainnet_rpc_mix(fix_dir, elf_dir, max_threads);
        if (bench_wants("bundle")) bench_jito_5tx_bundles(fix_dir, elf_dir, max_threads);
        if (bench_wants("whirl"))  bench_whirlpool_sweeps(fix_dir, elf_dir, max_threads);
    }

    return 0;
}
