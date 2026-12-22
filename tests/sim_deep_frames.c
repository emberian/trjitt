/*
 * tests/sim_deep_frames.c
 * Native code stores to the running function's own frame through r10 without asking for the
 * stack's store window, so a program that calls deep enough writes past the window and never
 * faults. Whatever one run leaves in such frames, the next run on the same worker must read as
 * zeros: after runs that succeed, run out of compute units or exceed the call depth, for direct
 * and indirect calls, sBPF v0 and v3, both native tiers, and when the next program is another.
 */
#include "sim_test_util.h"

enum { PLANT = 1, PROBE = 2, SPIN = 3 };   /* SPIN: plant, then loop at the deepest frame */
#define SECRET    0xdeadbeefcafebabeULL
#define MAX_CALLS 62U                      /* frames 0..63: the entry, f, and 62 calls of f */

/* Instruction data: `mode, secret, calls` (u64 each). The entry calls f; f stores the secret to
 * both ends of its frame unless probing, calls itself `calls` times, and on the way out ors
 * together what the probed frames held. The entry returns that as return data. */
static uint8_t *build_elf(uint32_t ver, int indirect, size_t *out_len) {
    const uint8_t code[] = {
        /*  0 */ I(0x79, 6, 2, 0, 0),            /* ldxdw r6, [r2+0]      */
        /*  1 */ I(0x79, 7, 2, 8, 0),            /* ldxdw r7, [r2+8]      */
        /*  2 */ I(0x79, 8, 2, 16, 0),           /* ldxdw r8, [r2+16]     */
        /*  3 */ I(0xb7, 9, 0, 0, 1),            /* r9 = address of f     */
        /*  4 */ I(0x67, 9, 0, 0, 32),
        /*  5 */ I(0x07, 9, 0, 0, 14 * 8),
        /*  6 */ I(0x85, 0, 1, 0, 7),            /* call f                */
        /*  7 */ I(0x7b, 10, 0, -8, 0),
        /*  8 */ I(0xbf, 1, 10, 0, 0),
        /*  9 */ I(0x07, 1, 0, 0, -8),
        /* 10 */ I(0xb7, 2, 0, 0, 8),
        /* 11 */ I(0x85, 0, 0, 0, 0xa226d3eb),   /* sol_set_return_data   */
        /* 12 */ I(0xb7, 0, 0, 0, 0),
        /* 13 */ I(0x95, 0, 0, 0, 0),
        /* 14 */ I(0x15, 6, 0, 2, PROBE),        /* f: jeq r6, PROBE -> 17 */
        /* 15 */ I(0x7b, 10, 7, -8, 0),
        /* 16 */ I(0x7b, 10, 7, -4096, 0),
        /* 17 */ I(0x15, 8, 0, 3, 0),            /* jeq r8, 0 -> 21       */
        /* 18 */ I(0x07, 8, 0, 0, -1),
        /* 19 */ I(0x85, 0, 1, 0, -6),           /* call f                */
        /* 20 */ I(0x05, 0, 0, 4, 0),            /* ja 25                 */
        /* 21 */ I(0xb7, 1, 0, 0, 7),
        /* 22 */ I(0x85, 0, 0, 0, 0x5c2a3178),   /* sol_log_64_           */
        /* 23 */ I(0xb7, 0, 0, 0, 0),
        /* 24 */ I(0x15, 6, 0, -1, SPIN),        /* jeq r6, SPIN -> 24    */
        /* 25 */ I(0x55, 6, 0, 4, PROBE),        /* jne r6, PROBE -> 30   */
        /* 26 */ I(0x79, 1, 10, -8, 0),
        /* 27 */ I(0x79, 3, 10, -4096, 0),
        /* 28 */ I(0x4f, 0, 1, 0, 0),
        /* 29 */ I(0x4f, 0, 3, 0, 0),
        /* 30 */ I(0x95, 0, 0, 0, 0),
    };
    uint8_t *elf = build_v3_elf(code, sizeof(code), out_len);
    wr32(elf + 48, ver);
    if (indirect) {
        const uint8_t v0[8] = { I(0x8d, 0, 0, 0, 9) }, v3[8] = { I(0x8d, 9, 0, 0, 0) };
        memcpy(elf + *out_len - sizeof(code) + 19U * 8U, ver == 0U ? v0 : v3, 8U);
    }
    return elf;
}

static Key PAYER;

static uint64_t run(TrjittSimWorker *w, Key prog, uint64_t mode, uint64_t calls, uint64_t cu, uint32_t want) {
    static TIx ix[1];
    static TTx t;
    static TrjittSimResult r;
    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.collect_return_data = 1U;
    opts.default_cu_limit    = (uint32_t)cu;
    memset(ix, 0, sizeof(ix));
    ix[0].prog = prog;
    wr64(ix[0].data, mode);
    wr64(ix[0].data + 8, SECRET);
    wr64(ix[0].data + 16, calls);
    ix[0].data_len = 24U;
    compile_tx(&t, PAYER, ix, 1U);
    assert(trjitt_sim_transaction(w, &t.tx, &opts, &r) == 0);
    if (r.err.kind != want) fprintf(stderr, "mode %" PRIu64 ", %" PRIu64 " calls: error %u, expected %u\n", mode, calls, r.err.kind, want);
    assert(r.err.kind == want);
    uint64_t v = 0U;
    if (want == TRJITT_SIM_OK) {
        assert(r.return_data.present && r.return_data.len == 8U);
        v = rd64(r.return_data.data);
    }
    trjitt_sim_result_clear(&r);
    return v;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    PAYER = key_fill(0x11);
    static const uint32_t modes[2] = { LEAN_SVM_MODE_QUICK, LEAN_SVM_MODE_FULL };
    static const uint64_t calls[] = { 0U, 1U, 2U, 3U, 4U, 5U, 11U, 40U, MAX_CALLS };
    enum { N_CALLS = sizeof(calls) / sizeof(calls[0]), N_PROGS = 8 };
    TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1000U, 1150U);
    Key p[N_PROGS];
    for (uint32_t k = 0U; k < N_PROGS; k++) {
        size_t len;
        uint8_t *elf = build_elf((k & 1U) ? 3U : 0U, (k & 2U) != 0U, &len);
        p[k] = key_fill((uint8_t)(0x40U + k));
        assert(trjitt_sim_snapshot_add_program(s, p[k].b, elf, len, modes[k >> 2]) == 0);
        free(elf);
    }
    add_acct(s, PAYER, SYSTEM_ID, 1000000000000ULL, NULL, 0U);
    assert(trjitt_sim_snapshot_seal(s) == 0);
    TrjittSimWorker *w = trjitt_sim_worker_new(s);
    assert(w != NULL);

    uint32_t probes = 0U, leaks = 0U;
    for (uint32_t k = 0U; k < N_PROGS; k++) {
        for (uint32_t c = 0U; c < N_CALLS; c++) {
            for (uint32_t end = 0U; end < 3U; end++) {
                for (uint32_t q = 0U; q < 2U; q++) {
                    const Key prober = q ? p[(k + 3U) % N_PROGS] : p[k];
                    if (end == 0U)      (void)run(w, p[k], PLANT, calls[c], 0U, TRJITT_SIM_OK);
                    else if (end == 1U) (void)run(w, p[k], SPIN, calls[c], 5000U, TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE);
                    else                (void)run(w, p[k], PLANT, MAX_CALLS + 1U + c, 0U, TRJITT_SIM_IX_ERR_CALL_DEPTH);
                    uint64_t v = run(w, prober, PROBE, MAX_CALLS, 0U, TRJITT_SIM_OK);
                    probes++;
                    if (v != 0U && leaks++ < 8U) {
                        fprintf(stderr, "leak: program %u, %" PRIu64 " calls, ending %u: the next run read 0x%016" PRIx64 "\n",
                                k, calls[c], end, v);
                    }
                }
            }
        }
    }
    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(s);
    printf("deep frames: %u probes, %u leaks\n", probes, leaks);
    return leaks ? 1 : 0;
}
