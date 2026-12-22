/* The simulation engine on the venue fixtures of the 5-venue benchmark.
 *
 *     sim_venues ELF_DIR REPS FIXTURE.bin...
 *
 * Each fixture (written by gpu/elf_megakernel/capture.py --transaction) holds the accounts a
 * captured mainnet transaction read, its sysvars and its instructions; FIXTURE.post holds the
 * accounts after the transaction executed on chain. One simulation is checked against the
 * capture: success, compute units, and owner, lamports and data of every account. REPS
 * further simulations are timed on one worker and one thread, with logs, inner instructions,
 * return data and every account's postimage collected as an RPC simulation returns them.
 * Output, one line per fixture:
 *
 *     sim,<fixture>,<ok|reason>,<units>,<expected units>,<accounts compared>,<ns per simulation>,<pda memo hits per simulation>
 */
#define _POSIX_C_SOURCE 200809L
#include "trjitt_sim_engine.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint8_t *load_file(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = malloc((size_t)n + 1U);
    if (buf && fread(buf, 1, (size_t)n, f) != (size_t)n) { free(buf); buf = NULL; }
    fclose(f);
    *len = (size_t)n;
    return buf;
}

/* Number of accounts compared, or -1 with `why` set. */
static int check_post(const uint8_t *bank, uint32_t n_accts, const uint8_t *post, size_t post_len,
                      const TrjittSimResult *res, const char **why) {
    size_t pos = 0U;
    int compared = 0;
    for (uint32_t a = 0U; a < n_accts; a++) {
        if (pos + 48U > post_len) { *why = "post:length"; return -1; }
        const uint8_t *owner = post + pos;
        uint64_t lamports = rd64(post + pos + 32U);
        uint64_t len = rd64(post + pos + 40U);
        const uint8_t *data = post + pos + 48U;
        pos += 48U + (size_t)len;
        if (rd32(bank + (size_t)a * 96U + 76U) != 0U) continue; /* program account */
        const TrjittSimAccountPost *pa = &res->post_accounts[a];
        if (lamports == 0ULL) {
            if (pa->exists && pa->lamports != 0ULL) { *why = "post:not closed"; return -1; }
        } else if (!pa->exists || pa->lamports != lamports || pa->data_len != len ||
                   memcmp(pa->owner, owner, 32U) != 0 ||
                   (len > 0ULL && memcmp(pa->data, data, (size_t)len) != 0)) {
            *why = "post:differs";
            fprintf(stderr, "account %u: lamports %" PRIu64 " (chain %" PRIu64 "), %" PRIu64 " bytes (chain %" PRIu64 "), owner %s\n", a,
                    pa->lamports, lamports, pa->data_len, len, memcmp(pa->owner, owner, 32U) ? "differs" : "equal");
            return -1;
        }
        compared++;
    }
    if (pos != post_len) { *why = "post:length"; return -1; }
    return compared;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: sim_venues ELF_DIR REPS FIXTURE.bin...\n");
        return 2;
    }
    const char *elf_dir = argv[1];
    uint32_t reps = (uint32_t)strtoul(argv[2], NULL, 10);
    setvbuf(stdout, NULL, _IOLBF, 0);
    for (int i = 3; i < argc; i++) {
        const char *path = argv[i];
        char name[256], post_path[1024];
        const char *base = strrchr(path, '/');
        snprintf(name, sizeof(name), "%s", base ? base + 1 : path);
        char *dot = strrchr(name, '.');
        if (dot) *dot = '\0';
        snprintf(post_path, sizeof(post_path), "%s", path);
        size_t plen = strlen(post_path);
        if (plen > 4U) strcpy(post_path + plen - 4U, ".post");

        TrjittSimLoadedFixture fix;
        size_t raw_len = 0U, post_len = 0U;
        uint8_t *raw = load_file(path, &raw_len);
        uint8_t *post = load_file(post_path, &post_len);
        if (!raw || !post ||
            trjitt_sim_load_live_fixture(path, elf_dir, LEAN_SVM_MODE_QUICK, &fix) != 0) {
            printf("sim,%s,load,0,0,0,0,0\n", name);
            free(raw);
            free(post);
            continue;
        }
        uint32_t n_progs = rd32(raw), n_accts = rd32(raw + 4);
        const uint8_t *bank = raw + 164U + (size_t)n_progs * 32U;
        uint8_t (*keys)[32] = calloc(n_accts ? n_accts : 1U, 32U);
        for (uint32_t a = 0U; a < n_accts; a++) memcpy(keys[a], bank + (size_t)a * 96U, 32U);

        TrjittSimWorker *w = trjitt_sim_worker_new(fix.snapshot);
        TrjittSimOptions opts;
        memset(&opts, 0, sizeof(opts));
        opts.replace_recent_blockhash = 1U;
        opts.collect_logs             = 1U;
        opts.collect_inner_ixs        = 1U;
        opts.collect_return_data      = 1U;
        opts.default_cu_limit         = fix.default_cu_limit;
        opts.lamports_per_signature   = UINT64_MAX; /* the capture is taken after fee collection */
        opts.requested_accounts       = (const uint8_t (*)[32])keys;
        opts.requested_accounts_len   = n_accts;

        TrjittSimResult res;
        const char *status = "ok";
        int compared = 0;
        uint64_t units = 0ULL;
        if (trjitt_sim_transaction(w, &fix.tx, &opts, &res) != 0) {
            status = "engine";
        } else {
            units = res.units_consumed;
            if (res.err.kind != TRJITT_SIM_OK) {
                status = "failed";
                fprintf(stderr, "%s: error %u (custom %u) at instruction %u\n", name, res.err.kind, res.err.custom_code, res.err.ix_index);
                for (uint32_t l = res.log_count > 6U ? res.log_count - 6U : 0U; l < res.log_count; l++) fprintf(stderr, "    %s\n", res.logs[l]);
            }
            else if ((compared = check_post(bank, n_accts, post, post_len, &res, &status)) < 0) compared = 0;
            else if (units != (uint64_t)fix.expected_cu) status = "units";
            trjitt_sim_result_clear(&res);
        }

        uint64_t ns = 0ULL, hits = 0ULL;
        if (strcmp(status, "ok") == 0 && reps > 0U) {
            for (uint32_t r = 0U; r < 16U && r < reps; r++) {
                (void)trjitt_sim_transaction(w, &fix.tx, &opts, &res);
                trjitt_sim_result_clear(&res);
            }
            uint64_t h0 = trjitt_sim_worker_pda_memo_hits(w);
            uint64_t t0 = now_ns();
            for (uint32_t r = 0U; r < reps; r++) {
                (void)trjitt_sim_transaction(w, &fix.tx, &opts, &res);
                trjitt_sim_result_clear(&res);
            }
            ns = (now_ns() - t0) / reps;
            hits = (trjitt_sim_worker_pda_memo_hits(w) - h0) / reps;
        }
        printf("sim,%s,%s,%" PRIu64 ",%u,%d,%" PRIu64 ",%" PRIu64 "\n",
               name, status, units, fix.expected_cu, compared, ns, hits);

        trjitt_sim_worker_free(w);
        trjitt_sim_loaded_fixture_free(&fix);
        free(keys);
        free(raw);
        free(post);
    }
    return 0;
}
