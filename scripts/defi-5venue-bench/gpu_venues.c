/* Gear 3 on the venue fixtures: every quote of the GPU gear against the CPU gear, and both timed.
 *
 *     gpu_venues ELF_DIR THREADS QUOTES REPS COMPILE FIXTURE.bin...
 *
 * For each fixture up to three batches of QUOTES quotes vary the last instruction that runs a venue or
 * router program (not a token, memo or address-derivation helper): "same" repeats the captured
 * instruction, "sweep" gives every quote its own u64 at data offset 8, the captured value scaled
 * down in equal steps, and "open" is the sweep with the u64 at offset 16 zeroed as well: in the swap
 * layouts of these venues that is the least the trader accepts, which a smaller amount cannot meet. Where a System transfer (a tip) follows, "payer" repeats the sweep, 64
 * quotes at a time, on snapshots whose payer holds less and less, so that the transfer comes to
 * fail; its row counts the quotes that failed there in place of the mean units. Each quote's whole result is compared with Gear 2's. With COMPILE = 1 the
 * GPU pipelines for the fixture are built first, from the captured instruction and 31 quotes spread
 * over the sweep. TRJITT_GPU_QUOTE_LIB and the GPU_SHADERS and
 * GPU_CACHE environment variables locate the library, its shaders and the pipeline cache;
 * GPU_LANES caps the quotes per dispatch [QUOTES]; GPU_LEVELS sets the call levels (1 + the deepest CPI, at least 2 when instructions follow) and
 * GPU_LANE_GIB the memory for running quotes. CPU_ONLY=1 times Gear 2 alone, and its GPU columns repeat it.
 *
 * A second row per batch, `hybrid`, has the GPU and THREADS - 1 CPU threads share it
 * (TRJITT_SIM_GEAR_HYBRID), every batch checked the same way.
 *
 *     gear3,<fixture>,<batch>,<quotes>,<answered on the GPU>,<succeeded>,<mismatches>,<mean units>,<cpu ms>,<gpu ms>,<cpu k/s>,<gpu k/s>
 */
#define _POSIX_C_SOURCE 200809L
#include "trjitt_sim_engine.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static int by_value(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static const char *const k_batch[3] = { "same", "sweep", "open" };

static int is_helper(const uint8_t key[32]) {
    static const char *const ids[] = {
        "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
        "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL", "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr",
        "Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo", "ComputeBudget111111111111111111111111111111",
        "11111111111111111111111111111111"
    };
    char b58[45];
    trjitt_sim_base58_encode32(key, b58);
    for (size_t i = 0; i < sizeof(ids) / sizeof(ids[0]); i++) if (strcmp(b58, ids[i]) == 0) return 1;
    return 0;
}

static uint32_t compare(const char *name, const TrjittSimQuoteOut *cpu, const TrjittSimQuoteOut *gpu, uint32_t n,
                        uint32_t *good, uint64_t *units) {
    uint32_t bad = 0U;
    for (uint32_t i = 0U; i < n; i++) {
        const TrjittSimQuoteOut *x = &cpu[i], *y = &gpu[i];
        const int same = x->err.kind == y->err.kind && x->err.ix_index == y->err.ix_index &&
            x->err.custom_code == y->err.custom_code && x->units_consumed == y->units_consumed &&
            x->post_src_balance == y->post_src_balance && x->post_dst_balance == y->post_dst_balance &&
            x->amount_out_delta == y->amount_out_delta && x->withheld_fee == y->withheld_fee &&
            x->return_data_u64 == y->return_data_u64;
        if (!same && bad++ < 3U) {
            fprintf(stderr, "%s quote %u: cpu err %u/%u at %u units %" PRIu64 " balances %" PRIu64 " %" PRIu64 " return %" PRIu64
                    " | gpu err %u/%u at %u units %" PRIu64 " balances %" PRIu64 " %" PRIu64 " return %" PRIu64 "\n", name, i,
                    x->err.kind, x->err.custom_code, x->err.ix_index, x->units_consumed, x->post_src_balance, x->post_dst_balance, x->return_data_u64,
                    y->err.kind, y->err.custom_code, y->err.ix_index, y->units_consumed, y->post_src_balance, y->post_dst_balance, y->return_data_u64);
        }
        *good  += x->err.kind == TRJITT_SIM_OK;
        *units += x->units_consumed;
    }
    return bad;
}

/* The varied batch on snapshots whose tip payer is poorer and poorer */
static uint32_t poor_payer(TrjittSimEngine *eng, const TrjittSimLoadedFixture *fix, const char *name, uint32_t ix,
                           const TrjittSimQuotePatch *p, uint32_t n, TrjittSimQuoteOut *cpu, TrjittSimQuoteOut *gpu) {
    const TrjittSimCompiledIx *tip = NULL;
    for (uint32_t i = ix + 1U; i < fix->tx.instructions_len; i++) {
        const TrjittSimCompiledIx *ci = &fix->tx.instructions[i];
        static const uint8_t system_id[32];
        if (memcmp(fix->tx.static_accounts[ci->program_id_index], system_id, 32U) == 0 && ci->data_len >= 12U && ci->data[0] == 2U) tip = ci;
    }
    if (!tip) return 0U;
    TrjittSimAccountView payer;
    uint64_t amount = 0ULL, units = 0ULL;
    memcpy(&amount, tip->data + 4, 8U);
    if (trjitt_sim_snapshot_get_account(fix->snapshot, fix->tx.static_accounts[tip->accounts[0]], &payer) != 0) return 0U;
    if (n > 64U) n = 64U;
    uint32_t bad = 0U, good = 0U, at_tip = 0U, total = 0U;
    uint64_t on_gpu = 0ULL;
    for (uint32_t k = 0U; k < 24U; k++) {
        const uint64_t rest = payer.lamports > amount ? payer.lamports - amount : 0ULL;
        const uint64_t lamports = (k < 12U) ? amount / 12ULL * k + 1ULL : amount + (rest >> (k - 12U));
        const TrjittSimAccountUpdate u = { .pubkey = payer.pubkey, .owner = payer.owner, .lamports = lamports, .rent_epoch = payer.rent_epoch };
        TrjittSimSnapshot *s = trjitt_sim_snapshot_derive_delta(fix->snapshot, &u, 1U);
        if (!s || trjitt_sim_snapshot_seal(s) != 0 || trjitt_sim_engine_update_snapshot(eng, s) != 0) return 1U;
        TrjittSimBatchStats sg;
        (void)trjitt_sim_quote_batch(eng, &fix->tx, p, n, TRJITT_SIM_GEAR_2_MULTICORE_COW, cpu, NULL);
        (void)trjitt_sim_quote_batch(eng, &fix->tx, p, n, TRJITT_SIM_GEAR_3_GPU, gpu, &sg);
        bad += compare(name, cpu, gpu, n, &good, &units);
        for (uint32_t i = 0U; i < n; i++) at_tip += cpu[i].err.kind != TRJITT_SIM_OK && cpu[i].err.ix_index > ix;
        on_gpu += sg.gpu_quotes;
        total  += n;
        (void)trjitt_sim_engine_update_snapshot(eng, fix->snapshot);
        trjitt_sim_snapshot_free(s);
    }
    printf("gear3,%s,payer,%u,%" PRIu64 ",%u,%u,%u,0,0,0,0\n", name, total, on_gpu, good, bad, at_tip);
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: gpu_venues ELF_DIR THREADS QUOTES REPS COMPILE FIXTURE.bin...\n");
        return 2;
    }
    const uint32_t threads = (uint32_t)atoi(argv[2]), n = (uint32_t)atoi(argv[3]), compile = (uint32_t)atoi(argv[5]);
    uint32_t reps = (uint32_t)atoi(argv[4]);
    if (reps < 1U) reps = 1U;
    if (reps > 32U) reps = 32U;
    TrjittSimQuotePatch *p   = calloc(n, sizeof(*p));
    TrjittSimQuoteOut   *cpu = calloc(n, sizeof(*cpu)), *gpu = calloc(n, sizeof(*gpu)), *both = calloc(n, sizeof(*both));
    TrjittSimEngine     *eng = NULL;
    TrjittSimLoadedFixture prev;
    memset(&prev, 0, sizeof(prev));
    if (!p || !cpu || !gpu || !both) return 2;
    setvbuf(stdout, NULL, _IOLBF, 0);
    uint64_t wrong = 0;

    for (int a = 6; a < argc; a++) {
        const char *base = strrchr(argv[a], '/');
        base = base ? base + 1 : argv[a];
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[a], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) {
            printf("gear3,%s,load,0,0,0,0,0,0,0,0,0\n", base);
            wrong++;
            continue;
        }
        /* One engine for all fixtures, as a host keeps one across slots */
        if (!eng) {
            const TrjittSimGpuOptions o = {
                .shader_dir = getenv("GPU_SHADERS"), .pipeline_cache = getenv("GPU_CACHE"), .max_lanes = getenv("GPU_LANES") ? (uint32_t)atoi(getenv("GPU_LANES")) : n,
                .call_levels = getenv("GPU_LEVELS") ? (uint32_t)atoi(getenv("GPU_LEVELS")) : 0U,
                .lane_bytes = getenv("GPU_LANE_GIB") ? (uint64_t)atoi(getenv("GPU_LANE_GIB")) << 30 : 0ULL
            };
            eng = trjitt_sim_engine_new(fix.snapshot, threads);
            int rc = getenv("CPU_ONLY") ? -1 : trjitt_sim_engine_enable_gpu(eng, &o);
            fprintf(stderr, "%s\n", trjitt_sim_engine_gpu_info(eng));
            if (rc != 0 && !getenv("CPU_ONLY")) return 2;
        } else {
            (void)trjitt_sim_engine_update_snapshot(eng, fix.snapshot);
            trjitt_sim_loaded_fixture_free(&prev);
        }
        prev = fix;

        uint32_t ix = 0U;
        for (uint32_t i = 0U; i < fix.tx.instructions_len; i++) {
            if (!is_helper(fix.tx.static_accounts[fix.tx.instructions[i].program_id_index])) ix = i;
        }
        const TrjittSimCompiledIx *ci = &fix.tx.instructions[ix];
        /* A token account closed afterwards is the one to watch: it has to read as empty. */
        uint8_t closed = 0xFFU;
        for (uint32_t i = ix + 1U; i < fix.tx.instructions_len; i++) {
            const TrjittSimCompiledIx *c = &fix.tx.instructions[i];
            for (uint32_t j = 0U; c->data_len == 1U && c->data[0] == 9U && c->accounts_len >= 3U && j < ci->accounts_len; j++) {
                if (ci->accounts[j] == c->accounts[0]) closed = c->accounts[0];
            }
        }
        for (int sweep = 0; sweep < 3; sweep++) {
            uint64_t amount = 0ULL;
            if (sweep && ci->data_len < (sweep == 2 ? 24U : 16U)) continue;
            if (sweep) memcpy(&amount, ci->data + 8, 8U);
            for (uint32_t i = 0U; i < n; i++) {
                p[i] = (TrjittSimQuotePatch){ .ix_index = ix, .probe_src_acct = 0xFF, .probe_dst_acct = 0xFF };
                if (ci->accounts_len > 2U) {
                    p[i].probe_src_acct = ci->accounts[ci->accounts_len / 3U];
                    p[i].probe_dst_acct = ci->accounts[ci->accounts_len / 2U];
                }
                if (closed != 0xFFU) p[i].probe_dst_acct = closed;
                if (!sweep) continue;
                const uint64_t v = amount - (amount / (2ULL * n)) * i - (amount < 2ULL * n ? i % 7U : 0U);
                p[i].data_offset = 8U;
                p[i].data_len    = sweep == 2 ? 16U : 8U;
                memcpy(p[i].bytes, &v, 8U);
            }
            const TrjittSimTx *tx = &fix.tx;
            if (compile && !sweep && !getenv("CPU_ONLY")) {
                const TrjittSimTx  *txs[32];
                TrjittSimQuotePatch samples[32];
                for (uint32_t i = 0U; i < 32U; i++) {
                    txs[i]     = tx;
                    samples[i] = p[0];
                    if (i == 0U || ci->data_len < 16U) continue;
                    uint64_t v = 0ULL;
                    memcpy(&v, ci->data + 8, 8U);
                    v -= v / 64ULL * i;
                    samples[i].data_offset = 8U;
                    samples[i].data_len    = (i & 1U) && ci->data_len >= 24U ? 16U : 8U;
                    memcpy(samples[i].bytes, &v, 8U);
                }
                if (trjitt_sim_engine_compile_gpu(eng, txs, samples, 32U) != 0) fprintf(stderr, "%s: not compiled\n", base);
            }
            double tc[32], tg[32], th[32];
            TrjittSimBatchStats sc, sg, sh;
            uint32_t bad_both = 0U, good_both = 0U;
            uint64_t units_both = 0ULL;
            for (uint32_t r = 0U; r < reps; r++) {
                memset(cpu, 0xAA, n * sizeof(*cpu));
                memset(gpu, 0x55, n * sizeof(*gpu));
                double t0 = now_ms();
                (void)trjitt_sim_quote_batch(eng, tx, p, n, TRJITT_SIM_GEAR_2_MULTICORE_COW, cpu, &sc);
                double t1 = now_ms();
                (void)trjitt_sim_quote_batch(eng, tx, p, n, TRJITT_SIM_GEAR_3_GPU, gpu, &sg);
                tc[r] = t1 - t0;
                tg[r] = now_ms() - t1;
                if (getenv("CPU_ONLY")) continue;
                memset(both, 0x33, n * sizeof(*both));
                t0 = now_ms();
                (void)trjitt_sim_quote_batch(eng, tx, p, n, TRJITT_SIM_GEAR_HYBRID, both, &sh);
                th[r] = now_ms() - t0;
                bad_both += compare(base, cpu, both, n, &good_both, &units_both);
                bad_both += sc.total_units_consumed != sh.total_units_consumed;
            }
            qsort(tc, reps, sizeof(double), by_value);
            qsort(tg, reps, sizeof(double), by_value);
            uint32_t good = 0U;
            uint64_t units = 0ULL;
            uint32_t bad = compare(base, cpu, gpu, n, &good, &units);
            if (sc.total_units_consumed != sg.total_units_consumed) bad++;
            wrong += bad;
            const double c = tc[reps / 2U], g = tg[reps / 2U];
            printf("gear3,%s,%s,%u,%" PRIu64 ",%u,%u,%" PRIu64 ",%.3f,%.3f,%.1f,%.1f\n", base, k_batch[sweep], n,
                   sg.gpu_quotes, good, bad, units / n, c, g, n / c, n / g);
            if (getenv("CPU_ONLY")) continue;
            qsort(th, reps, sizeof(double), by_value);
            wrong += bad_both;
            const double h = th[reps / 2U];
            printf("hybrid,%s,%s,%u,%" PRIu64 ",%u,%u,%" PRIu64 ",%.3f,%.3f,%.1f,%.1f\n", base, k_batch[sweep], n,
                   sh.gpu_quotes, good_both / reps, bad_both, units_both / reps / n, c, h, n / c, n / h);
        }
        if (!getenv("CPU_ONLY")) wrong += poor_payer(eng, &fix, base, ix, p, n, cpu, gpu);
    }
    trjitt_sim_engine_free(eng);
    trjitt_sim_loaded_fixture_free(&prev);
    return wrong != 0U;
}
