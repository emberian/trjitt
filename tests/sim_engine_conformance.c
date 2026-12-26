/*
 * tests/sim_engine_conformance.c
 * Comprehensive conformance, negative-control, 10,000-epoch CoW leak gate,
 * Helius RPC `simulateTransaction` & Jito 5-tx `simulateBundle` fidelity suite,
 * and Mainnet Slot 482,653,434 live differential parity verifier for `trjitt_sim_engine`.
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_simd_batch.h"
#include "trjitt_sim_engine.h"

/* Every check here is an `assert`, several with side effects: keep them in release builds. */
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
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

static const uint8_t SPL_TOKEN_ID[32] = {
    6,  221, 246, 225, 215, 101, 161, 147, 217, 203, 225,
    70, 206, 235, 121, 172, 28,  180, 133, 237, 95,  91,
    55, 145, 58,  140, 245, 133, 126, 255, 0,   169
};

static const uint8_t SPL_TOKEN_2022_ID[32] = {
    6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
    188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
    13,  39,  254, 189, 249, 40,  216, 161, 139, 252
};

static void build_token2022_mint(uint8_t out[278], const uint8_t auth[32], uint8_t decimals) {
    memset(out, 0, 278U);
    wr32(out + 0, 1U);
    memcpy(out + 4, auth, 32U);
    wr64(out + 36, 1000000000000ULL);
    out[44] = decimals;
    out[45] = 1U;
    out[165] = 1U;            /* AccountType::Mint */
    wr16(out + 166, 1U);      /* ExtensionType::TransferFeeConfig */
    wr16(out + 168, 108U);
    memcpy(out + 170, auth, 32U);
    memcpy(out + 202, auth, 32U);
    wr64(out + 234, 0ULL);
    wr64(out + 242, 0ULL);
    wr64(out + 250, 5000ULL);
    wr16(out + 258, 100U);    /* 100 bps = 1.00% */
    wr64(out + 260, 0ULL);
    wr64(out + 268, 5000ULL);
    wr16(out + 276, 100U);
}

static void build_token2022_acct(uint8_t out[182],
                                 const uint8_t mint[32],
                                 const uint8_t owner[32],
                                 uint64_t amount) {
    memset(out, 0, 182U);
    memcpy(out + 0,  mint,  32U);
    memcpy(out + 32, owner, 32U);
    wr64(out + 64, amount);
    out[108] = 1U;            /* AccountState::Initialized */
    out[165] = 2U;            /* AccountType::Account */
    wr16(out + 166, 7U);      /* ImmutableOwner */
    wr16(out + 168, 0U);
    wr16(out + 170, 2U);      /* TransferFeeAmount */
    wr16(out + 172, 8U);
    wr64(out + 174, 0ULL);
}

/* ============================================================================
 * Test 1: `< 30 ns` `sim_epoch++` Reset + 10,000-Epoch Zero-Leakage & 10 MiB CoW
 * ============================================================================ */
static void test_epoch_reset_and_10000_cow_isolation(void) {
    size_t t22_len = 0U;
    uint8_t *t22_elf = load_file("corpus/mainnet/spl_token_2022.so", &t22_len);
    assert(t22_elf != NULL);

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(snap != NULL);
    assert(trjitt_sim_snapshot_add_program(snap, SPL_TOKEN_2022_ID, t22_elf,
                                           (uint64_t)t22_len, LEAN_SVM_MODE_QUICK) == 0);

    /* Add a 10 MiB immutable orderbook/pool account to verify 0-byte clone on start! */
    const size_t ten_mb = 10U << 20;
    uint8_t *big_buf = (uint8_t *)malloc(ten_mb);
    assert(big_buf != NULL);
    for (size_t i = 0U; i < ten_mb; i++) {
        big_buf[i] = (uint8_t)((i * 131U + 17U) & 0xFFU);
    }
    uint8_t big_pk[32], payer_pk[32], mint_pk[32], acc_a[32], acc_b[32];
    memset(big_pk,   0xBB, 32U);
    memset(payer_pk, 0x11, 32U);
    memset(mint_pk,  0x33, 32U);
    memset(acc_a,    0x44, 32U);
    memset(acc_b,    0x55, 32U);

    uint8_t sys_id[32] = {0};
    assert(trjitt_sim_snapshot_add_account(snap, big_pk, SPL_TOKEN_2022_ID,
                                           50000000ULL, big_buf, ten_mb, 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, payer_pk, sys_id,
                                           1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);

    uint8_t mint_data[278], a_data[182], b_data[182];
    build_token2022_mint(mint_data, payer_pk, 6U);
    build_token2022_acct(a_data, mint_pk, payer_pk, 1000000ULL);
    build_token2022_acct(b_data, mint_pk, payer_pk, 200000ULL);

    assert(trjitt_sim_snapshot_add_account(snap, mint_pk, SPL_TOKEN_2022_ID,
                                           10000000ULL, mint_data, sizeof(mint_data), 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, acc_a, SPL_TOKEN_2022_ID,
                                           10000000ULL, a_data, sizeof(a_data), 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, acc_b, SPL_TOKEN_2022_ID,
                                           10000000ULL, b_data, sizeof(b_data), 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    free(big_buf);

    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    assert(w != NULL);

    /* 1a. Measure pure `trjitt_sim_worker_reset` latency over 2,000,000 epoch increments */
    const uint32_t reset_iters = 2000000U;
    uint64_t t0 = now_ns();
    for (uint32_t i = 0U; i < reset_iters; i++) {
        trjitt_sim_worker_reset(w);
    }
    uint64_t dt_ns = now_ns() - t0;
    double ns_per_reset = (double)dt_ns / (double)reset_iters;
    printf("  [OK] trjitt_sim_worker_reset: %.3f ns/reset (limit 30 with TRJITT_TEST_TIMING)\n", ns_per_reset);
    /* a time says something on a quiet machine only */
    assert(ns_per_reset < 30.0 || !getenv("TRJITT_TEST_TIMING"));

    /* 1b. Run 10,000 consecutive simulations touching Token-2022 accounts + reading 10 MiB
     *     snapshot account, verifying ZERO cross-epoch CoW leakage on every single epoch! */
    uint8_t static_keys[6][32];
    memcpy(static_keys[0], payer_pk,          32U); /* writable signer */
    memcpy(static_keys[1], acc_a,             32U); /* writable */
    memcpy(static_keys[2], acc_b,             32U); /* writable */
    memcpy(static_keys[3], big_pk,            32U); /* writable 10 MiB account (0 bytes cloned!) */
    memcpy(static_keys[4], mint_pk,           32U); /* readonly */
    memcpy(static_keys[5], SPL_TOKEN_2022_ID, 32U); /* readonly program */

    const uint8_t ix_accts[4] = { 1U, 4U, 2U, 0U }; /* src, mint, dst, auth */
    uint8_t req_keys[3][32];
    memcpy(req_keys[0], acc_a,    32U);
    memcpy(req_keys[1], acc_b,    32U);
    memcpy(req_keys[2], payer_pk, 32U);

    for (uint32_t iter = 0U; iter < 10000U; iter++) {
        uint64_t amt = 10000ULL + (uint64_t)(iter % 50000U) * 13ULL;
        uint8_t ix_data[10];
        ix_data[0] = 12U; /* TransferChecked */
        wr64(ix_data + 1, amt);
        ix_data[9] = 6U;

        TrjittSimCompiledIx ix = {
            .program_id_index = 5U,
            .accounts         = ix_accts,
            .accounts_len     = 4U,
            .data             = ix_data,
            .data_len         = sizeof(ix_data)
        };
        TrjittSimTx tx;
        memset(&tx, 0, sizeof(tx));
        tx.num_required_signatures = 1U;
        tx.num_readonly_signed     = 0U;
        tx.num_readonly_unsigned   = 2U;
        tx.static_accounts_len     = 6U;
        tx.static_accounts         = (const uint8_t (*)[32])static_keys;
        tx.instructions            = &ix;
        tx.instructions_len        = 1U;

        TrjittSimOptions opts;
        memset(&opts, 0, sizeof(opts));
        opts.replace_recent_blockhash = 1U;
        opts.collect_logs             = (iter == 0U) ? 1U : 0U;
        opts.requested_accounts       = (const uint8_t (*)[32])req_keys;
        opts.requested_accounts_len   = 3U;

        TrjittSimResult res;
        assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
        assert(res.err.kind == TRJITT_SIM_OK);
        assert(res.units_consumed >= 3400ULL && res.units_consumed <= 3600ULL);
        /* The 10 MiB account was writable in the tx, yet no line of it was copied. Only the
         * lines the transfer changed are dirty: the source amount (bytes 64..72), the destination
         * amount, and the destination's withheld fee (bytes 174..182). */
        if (res.cow_lines_dirtied != 3U) {
            fprintf(stderr, "iter %u: cow_lines_dirtied=%u\n", iter, res.cow_lines_dirtied);
        }
        assert(res.cow_lines_dirtied == 3U);

        /* Verify exact economic invariant WITHOUT any drift/leakage from iter - 1! */
        uint64_t raw_fee = (amt * 100ULL + 9999ULL) / 10000ULL;
        uint64_t fee     = (raw_fee > 5000ULL) ? 5000ULL : raw_fee;
        assert(res.post_account_count == 3U);
        assert(rd64(res.post_accounts[0].data + 64)  == 1000000ULL - amt);
        assert(rd64(res.post_accounts[1].data + 64)  == 200000ULL + (amt - fee));
        assert(rd64(res.post_accounts[1].data + 174) == fee);
        assert(res.post_accounts[2].lamports         == 1000000000ULL - 5000ULL);

        trjitt_sim_result_clear(&res);
    }

    /* Verify immutable 10 MiB snapshot account has 0 bytes altered */
    TrjittSimAccountView view;
    assert(trjitt_sim_snapshot_get_account(snap, big_pk, &view) == 0);
    assert(view.data_len == ten_mb);
    for (size_t k = 0U; k < ten_mb; k += 4093U) {
        assert(view.data[k] == (uint8_t)((k * 131U + 17U) & 0xFFU));
    }
    printf("  [OK] 10,000-epoch Sparse-CoW isolation + 10 MiB zero-clone check PASSED (192 B materialized / 10 MiB)\n");

    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
    free(t22_elf);
}

/* ============================================================================
 * Test 2: Helius RPC `simulateTransaction` Full Observable Fidelity &
 *         Planted Negative Controls (Ed25519 sigVerify, ALT v0, ReturnData,
 *         Logs, CPI InnerInstructions, Intra-Tx Rollback)
 * ============================================================================ */
static void test_rpc_observables_and_negative_controls(void) {
    /* RFC 8032 §7.1 Test Vector 2 (1-byte message 0x72) for real Ed25519 sigVerify! */
    static const uint8_t RFC8032_PK[32] = {
        0x3d,0x40,0x17,0xc3,0xe8,0x43,0x89,0x5a,0x92,0xb7,0x0a,0xa7,0x4d,0x1b,0x7e,0xbc,
        0x9c,0x98,0x2c,0xcf,0x2e,0xc4,0x96,0x8c,0xc0,0xcd,0x55,0xf1,0x2a,0xf4,0x66,0x0c
    };
    static const uint8_t RFC8032_SIG[64] = {
        0x92,0xa0,0x09,0xa9,0xf0,0xd4,0xca,0xb8,0x72,0x0e,0x82,0x0b,0x5f,0x64,0x25,0x40,
        0xa2,0xb2,0x7b,0x54,0x16,0x50,0x3f,0x8f,0xb3,0x76,0x22,0x23,0xeb,0xdb,0x69,0xda,
        0x08,0x5a,0xc1,0xe4,0x3e,0x15,0x99,0x6e,0x45,0x8f,0x36,0x13,0xd0,0xf1,0x1d,0x8c,
        0x38,0x7b,0x2e,0xae,0xb4,0x30,0x2a,0xee,0xb0,0x0d,0x29,0x16,0x12,0xbb,0x0c,0x00
    };
    static const uint8_t RFC8032_MSG[1] = { 0x72U };

    /* Build a minimal sBPF v3 ELF that exercises:
     *   - `sol_log_` ("hello-rpc"),
     *   - `sol_log_64_` (1, 2, 3, 4, 5),
     *   - `sol_set_return_data` (8 bytes: 0x1122334455667788),
     *   - returns 0 (or custom error 0x2a if ix_data[0] == 0xFF). */
    const uint8_t rodata[16] = { 'h','e','l','l','o','-','r','p','c', 0,0,0,0,0,0,0 };
    const uint8_t prog_code[] = {
        /* 0: ldx b1 r6, [r2 + 0]            */ 0x71, 0x26, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 1: jne r6, 0xff, +2 -> pc 4       */ 0x55, 0x06, 0x02, 0x00, 0xff, 0x00, 0x00, 0x00,
        /* 2: mov64 r0, 0x2a                 */ 0xb7, 0x00, 0x00, 0x00, 0x2a, 0x00, 0x00, 0x00,
        /* 3: exit                           */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 4: mov64 r1, 0 (v3 rodata @ 0)    */ 0xb7, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 5: mov64 r2, 9                    */ 0xb7, 0x02, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00,
        /* 6: call sol_log_ (0x207559bd)     */ 0x85, 0x00, 0x00, 0x00, 0xbd, 0x59, 0x75, 0x20,
        /* 7: mov64 r1, 1                    */ 0xb7, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
        /* 8: mov64 r2, 2                    */ 0xb7, 0x02, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
        /* 9: mov64 r3, 3                    */ 0xb7, 0x03, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
        /* 10: mov64 r4, 4                   */ 0xb7, 0x04, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00,
        /* 11: mov64 r5, 5                   */ 0xb7, 0x05, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00,
        /* 12: call sol_log_64_ (0x5c2a3178) */ 0x85, 0x00, 0x00, 0x00, 0x78, 0x31, 0x2a, 0x5c,
        /* 13..14: lddw r7, 0x1122334455667788 */ 0x18, 0x07, 0x00, 0x00, 0x88, 0x77, 0x66, 0x55,
                                                  0x00, 0x00, 0x00, 0x00, 0x44, 0x33, 0x22, 0x11,
        /* 15: stx b8 [r10 - 8], r7          */ 0x7b, 0x7a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
        /* 16: mov64 r1, r10                 */ 0xbf, 0xa1, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 17: add64 r1, -8                  */ 0x07, 0x01, 0x00, 0x00, 0xf8, 0xff, 0xff, 0xff,
        /* 18: mov64 r2, 8                   */ 0xb7, 0x02, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
        /* 19: call sol_set_return_data      */ 0x85, 0x00, 0x00, 0x00, 0xeb, 0xd3, 0x26, 0xa2,
        /* 20: mov64 r0, 0                   */ 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 21: exit                          */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    };

    /* Wrap in a minimal v3 ELF64 PT_LOAD image */
    size_t hdr_len = 64U + 2U * 56U;
    size_t elf_len = hdr_len + sizeof(rodata) + sizeof(prog_code);
    uint8_t *elf = (uint8_t *)calloc(1, elf_len);
    elf[0] = 0x7f; elf[1] = 'E'; elf[2] = 'L'; elf[3] = 'F';
    elf[4] = 2; elf[5] = 1; elf[6] = 1;
    wr16(elf + 16, 3U); wr16(elf + 18, 263U); wr32(elf + 20, 1U);
    wr64(elf + 24, 0x100000000ULL); wr64(elf + 32, 64ULL); wr32(elf + 48, 3U);
    wr16(elf + 52, 64U); wr16(elf + 54, 56U); wr16(elf + 56, 2U);
    /* PT_LOAD 0: RO @ 0 */
    wr32(elf + 64 + 0, 1U); wr32(elf + 64 + 4, 4U);
    wr64(elf + 64 + 8, hdr_len); wr64(elf + 64 + 16, 0ULL);
    wr64(elf + 64 + 32, sizeof(rodata)); wr64(elf + 64 + 40, sizeof(rodata)); wr64(elf + 64 + 48, 8ULL);
    memcpy(elf + hdr_len, rodata, sizeof(rodata));
    /* PT_LOAD 1: RX @ 0x100000000 */
    size_t p1 = 64U + 56U;
    wr32(elf + p1 + 0, 1U); wr32(elf + p1 + 4, 5U);
    wr64(elf + p1 + 8, hdr_len + sizeof(rodata)); wr64(elf + p1 + 16, 0x100000000ULL);
    wr64(elf + p1 + 32, sizeof(prog_code)); wr64(elf + p1 + 40, sizeof(prog_code)); wr64(elf + p1 + 48, 8ULL);
    memcpy(elf + hdr_len + sizeof(rodata), prog_code, sizeof(prog_code));

    uint8_t custom_pid[32], alt_key[32], alt_addrs[2][32], sys_id[32] = {0};
    memset(custom_pid, 0x77, 32U);
    memset(alt_key,    0xA1, 32U);
    memset(alt_addrs[0], 0xB1, 32U);
    memset(alt_addrs[1], 0xB2, 32U);

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(trjitt_sim_snapshot_add_program(snap, custom_pid, elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, RFC8032_PK, sys_id,
                                           50000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, alt_addrs[0], custom_pid,
                                           1000000ULL, rodata, 8ULL, 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_add_alt(snap, alt_key, (const uint8_t (*)[32])alt_addrs, 2U) == 0);
    assert(trjitt_sim_snapshot_seal(snap) == 0);

    TrjittSimWorker *w = trjitt_sim_worker_new(snap);

    uint8_t st_keys[2][32];
    memcpy(st_keys[0], RFC8032_PK, 32U);
    memcpy(st_keys[1], custom_pid, 32U);

    uint8_t wr_lu[1] = { 0U };
    uint8_t ro_lu[1] = { 1U };
    TrjittSimAltLookup alt_lu = { .writable_indexes = wr_lu, .writable_count = 1U,
                                  .readonly_indexes = ro_lu, .readonly_count = 1U };
    memcpy(alt_lu.account_key, alt_key, 32U);

    uint8_t ix_accts[2] = { 0U, 2U }; /* payer (static 0) + ALT writable[0] (resolved idx 2!) */
    uint8_t ok_byte = 0x01U;
    TrjittSimCompiledIx ix = { 1U, ix_accts, 2U, &ok_byte, 1U };

    uint8_t sigs[1][64];
    memcpy(sigs[0], RFC8032_SIG, 64U);

    TrjittSimTx tx;
    memset(&tx, 0, sizeof(tx));
    tx.num_required_signatures   = 1U;
    tx.num_readonly_unsigned     = 1U;
    tx.static_accounts_len       = 2U;
    tx.static_accounts           = (const uint8_t (*)[32])st_keys;
    tx.instructions              = &ix;
    tx.instructions_len          = 1U;
    tx.address_table_lookups     = &alt_lu;
    tx.address_table_lookups_len = 1U;
    tx.signatures                = (const uint8_t (*)[64])sigs;
    tx.signatures_len            = 1U;
    tx.message_bytes             = RFC8032_MSG;
    tx.message_bytes_len         = 1U;

    /* 2a. Valid Ed25519 `sigVerify: true` + v0 ALT + Logs + ReturnData + JSON-RPC output */
    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.sig_verify          = 1U;
    opts.collect_logs        = 1U;
    opts.collect_return_data = 1U;

    TrjittSimResult res;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    assert(res.err.kind == TRJITT_SIM_OK);
    assert(res.return_data.present == 1U && res.return_data.len == 8U);
    assert(rd64(res.return_data.data) == 0x1122334455667788ULL);
    assert(memcmp(res.return_data.program_id, custom_pid, 32U) == 0);
    assert(res.log_count == 6U);
    assert(strstr(res.logs[1], "Program log: hello-rpc") != NULL);
    assert(strstr(res.logs[2], "Program log: 0x1, 0x2, 0x3, 0x4, 0x5") != NULL);
    /* Agave order: units consumed, then the return-data line, then success. */
    assert(strstr(res.logs[3], " consumed ") != NULL);
    assert(strstr(res.logs[4], "Program return:") != NULL);
    assert(strstr(res.logs[5], " success") != NULL);

    char json[4096];
    size_t jlen = trjitt_sim_format_rpc_json(snap, &res, json, sizeof(json));
    assert(jlen > 0U && jlen < sizeof(json));
    assert(strstr(json, "\"err\":null") != NULL);
    assert(strstr(json, "\"returnData\":{\"programId\":") != NULL);
    trjitt_sim_result_clear(&res);

    /* 2b. Planted Negative Control 1: Flip 1 bit in Ed25519 signature -> `SignatureFailure` */
    sigs[0][17] ^= 0x01U;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    assert(res.err.kind == TRJITT_SIM_ERR_SIGNATURE_FAILURE);
    trjitt_sim_result_clear(&res);
    sigs[0][17] ^= 0x01U;

    /* 2c. Planted Negative Control 2: `sigVerify && replaceRecentBlockhash` -> `InvalidParams` */
    opts.replace_recent_blockhash = 1U;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    assert(res.err.kind == TRJITT_SIM_ERR_INVALID_PARAMS);
    trjitt_sim_result_clear(&res);

    /* 2d. Planted Negative Control 3: OOB ALT index -> `InvalidAddressLookupTableIndex` */
    opts.sig_verify = 0U;
    ro_lu[0] = 9U;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    assert(res.err.kind == TRJITT_SIM_ERR_ADDRESS_LOOKUP_INVALID_INDEX);
    trjitt_sim_result_clear(&res);
    ro_lu[0] = 1U;

    /* 2e. Planted Negative Control 4: Custom error 0x2a -> `InstructionError(0, Custom(42))` */
    uint8_t fail_byte = 0xFFU;
    ix.data = &fail_byte;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    assert(res.err.kind == TRJITT_SIM_IX_ERR_CUSTOM && res.err.custom_code == 0x2aU);
    trjitt_sim_result_clear(&res);

    printf("  [OK] Helius RPC simulateTransaction observables + 4 planted negative controls PASSED\n");

    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
    free(elf);
}

/* ============================================================================
 * Test 3: Ordered Jito 5-Tx `simulateBundle` (`tx_1 .. tx_5` Chained Dependency
 *         & Mid-Bundle Failure Rollback)
 * ============================================================================ */
/* A v0 message counts the writable addresses of all its lookup tables first, then the read-only
 * ones of all, and not one table after the other. */
static void test_two_lookup_tables(void) {
    uint8_t sys_id[32] = {0}, payer[1][32], table[2][32], addrs[2][2][32];
    memset(payer, 0x11, sizeof(payer));
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1ULL, 1ULL);
    assert(trjitt_sim_snapshot_add_account(snap, payer[0], sys_id, 1000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);
    uint8_t zero[1] = { 0U }, one[1] = { 1U };
    TrjittSimAltLookup lu[2];
    memset(lu, 0, sizeof(lu));
    for (int t = 0; t < 2; t++) {
        memset(table[t], 0xA0 + t, 32U);
        memset(addrs[t][0], 0xB0 + t, 32U);     /* looked up as writable */
        memset(addrs[t][1], 0xC0 + t, 32U);     /* and as read-only */
        assert(trjitt_sim_snapshot_add_alt(snap, table[t], (const uint8_t (*)[32])addrs[t], 2U) == 0);
        memcpy(lu[t].account_key, table[t], 32U);
        lu[t].writable_indexes = zero; lu[t].writable_count = 1U;
        lu[t].readonly_indexes = one;  lu[t].readonly_count = 1U;
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    TrjittSimTx tx, out;
    memset(&tx, 0, sizeof(tx));
    tx.num_required_signatures = 1U;
    tx.static_accounts_len = 1U;
    tx.static_accounts = (const uint8_t (*)[32])payer;
    tx.address_table_lookups = lu;
    tx.address_table_lookups_len = 2U;
    uint8_t pos[TRJITT_SIM_MAX_TX_ACCOUNTS];
    assert(trjitt_sim_tx_resolve(snap, &tx, &out, pos, NULL) == 0);
    assert(out.static_accounts_len == 5U && out.num_readonly_unsigned == 2U);
    static const uint8_t want[5] = { 0x11, 0xB0, 0xB1, 0xC0, 0xC1 };
    for (uint32_t a = 0U; a < 5U; a++) assert(out.static_accounts[pos[a]][0] == want[a]);
    trjitt_sim_tx_resolve_free(&out);
    trjitt_sim_snapshot_free(snap);
    printf("  [PASS] accounts of two lookup tables: all writable ones, then all read-only ones\n");
}

static void test_jito_5tx_simulate_bundle(void) {
    size_t spl_len = 0U;
    uint8_t *spl_elf = load_file("corpus/mainnet/spl_token.so", &spl_len);
    assert(spl_elf != NULL);

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(trjitt_sim_snapshot_add_program(snap, SPL_TOKEN_ID, spl_elf,
                                           (uint64_t)spl_len, LEAN_SVM_MODE_QUICK) == 0);

    uint8_t payer[32], mint[32], wallets[6][32], sys_id[32] = {0};
    memset(payer, 0x10, 32U);
    memset(mint,  0x20, 32U);
    assert(trjitt_sim_snapshot_add_account(snap, payer, sys_id,
                                           1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);

    uint8_t mint_data[82];
    memset(mint_data, 0, sizeof(mint_data));
    wr32(mint_data + 0, 1U);
    memcpy(mint_data + 4, payer, 32U);
    wr64(mint_data + 36, 1000000ULL);
    mint_data[44] = 6U;
    mint_data[45] = 1U;
    assert(trjitt_sim_snapshot_add_account(snap, mint, SPL_TOKEN_ID,
                                           10000000ULL, mint_data, sizeof(mint_data), 0U, UINT64_MAX) == 0);

    /* Only `wallets[0]` starts with 500,000 tokens; `wallets[1..5]` start with 0!
     * Thus `tx_k` (`wallets[k] -> wallets[k+1]`) ONLY succeeds if `tx_{k-1}`'s dirty
     * `64 B` CoW lines are visible inside the bundle! */
    for (int i = 0; i < 6; i++) {
        memset(wallets[i], (uint8_t)(0x30 + i), 32U);
        uint8_t td[165];
        memset(td, 0, sizeof(td));
        memcpy(td + 0,  mint,  32U);
        memcpy(td + 32, payer, 32U);
        wr64(td + 64, (i == 0) ? 500000ULL : 0ULL);
        td[108] = 1U;
        assert(trjitt_sim_snapshot_add_account(snap, wallets[i], SPL_TOKEN_ID,
                                               10000000ULL, td, sizeof(td), 0U, UINT64_MAX) == 0);
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);

    TrjittSimWorker *w = trjitt_sim_worker_new(snap);

    uint8_t tx_keys[5][5][32];
    uint8_t ix_data[5][10];
    TrjittSimCompiledIx ixs[5];
    TrjittSimTx txs[5];
    TrjittSimOptions bopts[5];
    TrjittSimResult bres[5];
    const uint8_t ix_accts[4] = { 1U, 3U, 2U, 0U }; /* src, mint, dst, auth */

    const uint64_t chain_amts[5] = { 500000ULL, 400000ULL, 300000ULL, 200000ULL, 100000ULL };
    for (int i = 0; i < 5; i++) {
        memcpy(tx_keys[i][0], payer,          32U);
        memcpy(tx_keys[i][1], wallets[i],     32U);
        memcpy(tx_keys[i][2], wallets[i + 1], 32U);
        memcpy(tx_keys[i][3], mint,           32U);
        memcpy(tx_keys[i][4], SPL_TOKEN_ID,   32U);

        ix_data[i][0] = 12U;
        wr64(ix_data[i] + 1, chain_amts[i]);
        ix_data[i][9] = 6U;

        ixs[i] = (TrjittSimCompiledIx){ 4U, ix_accts, 4U, ix_data[i], 10U };
        memset(&txs[i], 0, sizeof(TrjittSimTx));
        txs[i].num_required_signatures = 1U;
        txs[i].num_readonly_unsigned   = 2U;
        txs[i].static_accounts_len     = 5U;
        txs[i].static_accounts         = (const uint8_t (*)[32])tx_keys[i];
        txs[i].instructions            = &ixs[i];
        txs[i].instructions_len        = 1U;

        memset(&bopts[i], 0, sizeof(TrjittSimOptions));
        bopts[i].replace_recent_blockhash = 1U;
        bopts[i].requested_accounts       = (const uint8_t (*)[32])&wallets[5];
        bopts[i].requested_accounts_len   = (i == 4) ? 1U : 0U;
    }

    TrjittSimBundleResult bundle;
    assert(trjitt_sim_bundle(w, txs, 5U, bopts, bres, &bundle) == 0);
    assert(bundle.succeeded == 1U && bundle.executed_count == 5U);
    assert(rd64(bres[4].post_accounts[0].data + 64) == 100000ULL);
    for (int i = 0; i < 5; i++) trjitt_sim_result_clear(&bres[i]);

    /* Planted failure at tx_4 (`i = 3`): attempt to send 999,999 (> 300,000 balance) */
    wr64(ix_data[3] + 1, 999999ULL);
    assert(trjitt_sim_bundle(w, txs, 5U, bopts, bres, &bundle) == 0);
    assert(bundle.succeeded == 0U && bundle.executed_count == 4U && bundle.failed_tx_index == 3U);
    assert(bundle.first_err.kind == TRJITT_SIM_IX_ERR_CUSTOM);
    for (int i = 0; i < 4; i++) trjitt_sim_result_clear(&bres[i]);

    printf("  [OK] Jito 5-tx simulateBundle chained CoW state + mid-bundle failure rollback PASSED\n");

    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
    free(spl_elf);
}

/* ============================================================================
 * Test 4: Mainnet Slot `482,653,434` Multi-Contract Live Fixtures +
 *         3-Gear Router (`Gear 1 AVX-512 SIMD-8` == `Gear 2 Multi-Core CoW`)
 * ============================================================================ */
static void verify_live_mainnet_fixture(const char *bin_path, const char *elf_dir) {
    TrjittSimLoadedFixture fix;
    if (trjitt_sim_load_live_fixture(bin_path, elf_dir, LEAN_SVM_MODE_QUICK, &fix) != 0) {
        fprintf(stderr, "  [SKIP] fixture not present: %s\n", bin_path);
        return;
    }

    TrjittSimWorker *w = trjitt_sim_worker_new(fix.snapshot);
    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.replace_recent_blockhash = 1U;
    opts.collect_logs             = 1U;
    opts.collect_inner_ixs        = 1U;
    opts.collect_return_data      = 1U;
    opts.default_cu_limit         = fix.default_cu_limit;
    opts.lamports_per_signature   = UINT64_MAX; /* Post-admission live capture parity */

    /* Request all non-executable accounts to compare against `<fixture>.post` if present! */
    char post_path[1024];
    snprintf(post_path, sizeof(post_path), "%s", bin_path);
    size_t plen = strlen(post_path);
    if (plen > 4U && strcmp(post_path + plen - 4U, ".bin") == 0) {
        strcpy(post_path + plen - 4U, ".post");
    }
    size_t post_len = 0U, raw_bin_len = 0U;
    uint8_t *post_ref = load_file(post_path, &post_len);
    uint8_t *raw_bin  = load_file(bin_path, &raw_bin_len);

    uint32_t hdr_progs = rd32(raw_bin + 0);
    uint32_t hdr_accts = rd32(raw_bin + 4);
    const uint8_t *bank = raw_bin + 164U + (size_t)hdr_progs * 32U;

    uint8_t (*req_pks)[32] = (uint8_t (*)[32])calloc(hdr_accts, 32U);
    for (uint32_t a = 0U; a < hdr_accts; a++) {
        memcpy(req_pks[a], bank + (size_t)a * 96U, 32U);
    }
    opts.requested_accounts     = (const uint8_t (*)[32])req_pks;
    opts.requested_accounts_len = hdr_accts;

    TrjittSimResult res;
    assert(trjitt_sim_transaction(w, &fix.tx, &opts, &res) == 0);
    if (res.err.kind != TRJITT_SIM_OK) {
        fprintf(stderr, "fixture %s failed: err.kind=%u ix=%u custom=0x%x cu=%" PRIu64 "\n",
                bin_path, res.err.kind, res.err.ix_index, res.err.custom_code, res.units_consumed);
        for (uint32_t l = 0U; l < res.log_count; l++) fprintf(stderr, "  %s\n", res.logs[l]);
    }
    assert(res.err.kind == TRJITT_SIM_OK);
    if (fix.expected_cu > 0U) {
        if (res.units_consumed != (uint64_t)fix.expected_cu) {
            fprintf(stderr, "CU mismatch on %s: got=%" PRIu64 " expected=%u (diff=%" PRId64 ")\n",
                    bin_path, res.units_consumed, fix.expected_cu,
                    (int64_t)fix.expected_cu - (int64_t)res.units_consumed);
            for (uint32_t l = 0U; l < res.log_count; l++) {
                fprintf(stderr, "  log[%u]: %s\n", l, res.logs[l]);
            }
        }
        assert(res.units_consumed == (uint64_t)fix.expected_cu);
    }

    /* Compare every single account's owner, lamports, length, and payload bytes against `.post`! */
    if (post_ref != NULL) {
        size_t pos = 0U;
        for (uint32_t a = 0U; a < hdr_accts; a++) {
            const uint8_t *exp_owner = post_ref + pos;
            uint64_t exp_lam = rd64(post_ref + pos + 32U);
            uint64_t exp_len = rd64(post_ref + pos + 40U);
            const uint8_t *exp_data = post_ref + pos + 48U;
            pos += 48U + (size_t)exp_len;

            const uint8_t *bh = bank + (size_t)a * 96U;
            if (rd32(bh + 76U) != 0U) continue; /* executable program account */

            const TrjittSimAccountPost *pa = &res.post_accounts[a];
            if (exp_lam == 0ULL) {
                assert(!pa->exists || pa->lamports == 0ULL);
                continue;
            }
            assert(pa->exists);
            assert(memcmp(pa->owner, exp_owner, 32U) == 0);
            assert(pa->lamports == exp_lam);
            assert(pa->data_len == exp_len);
            if (exp_len > 0ULL) {
                assert(memcmp(pa->data, exp_data, (size_t)exp_len) == 0);
            }
        }
        assert(pos == post_len);
    }

    printf("  [OK] Mainnet 482653434 %-28s cu=%-7" PRIu64 " inner_ixs=%-2u logs=%-2u cow_lines=%u\n",
           bin_path, res.units_consumed, res.inner_ix_count, res.log_count, res.cow_lines_dirtied);

    /* If single-ix Whirlpool (`285.bin` or `fee.bin`), verify 8-way & 16-way counterfactual
     * quote parity between Gear 1 (`AVX-512 SIMD-8`) and Gear 2 (Multi-Core Zero-Clone CoW)! */
    if ((strstr(bin_path, "/285.bin") != NULL || strstr(bin_path, "/fee.bin") != NULL)) {
        int is_fee = (strstr(bin_path, "fee.bin") != NULL);
        /* Find recipient destination account index in `fix.tx.static_accounts` (bank idx 7) */
        const uint8_t *dst_pk = bank + 7U * 96U;
        uint8_t dst_tidx = 0xFFU;
        for (uint8_t k = 0U; k < fix.tx.static_accounts_len; k++) {
            if (memcmp(fix.tx.static_accounts[k], dst_pk, 32U) == 0) { dst_tidx = k; break; }
        }
        assert(dst_tidx != 0xFFU);

        uint64_t base_amt = rd64(fix.tx.instructions[0].data + 8U);
        TrjittSimQuotePatch patches[16];
        TrjittSimQuoteOut   out_g1[16], out_g2[16];
        for (int q = 0; q < 16; q++) {
            memset(&patches[q], 0, sizeof(TrjittSimQuotePatch));
            patches[q].ix_index        = 0U;
            patches[q].data_offset     = 8U;
            patches[q].data_len        = 8U;
            wr64(patches[q].bytes, base_amt + (uint64_t)q);
            patches[q].probe_src_acct  = 0xFFU;
            patches[q].probe_dst_acct  = dst_tidx;
            patches[q].balance_offset  = 64U;
            patches[q].withheld_offset = is_fee ? 183U : 0U;
        }

        /* Gear 2 (native JIT) is the reference; Gear 1 is compared on whichever 8-lane backend
         * the program has (the native AVX-512 image when available) and on the interpreter. */
        TrjittSimEngine *eng = trjitt_sim_engine_new(fix.snapshot, 4U);
        TrjittSimBatchStats st1, st2;
        assert(trjitt_sim_quote_batch(eng, &fix.tx, patches, 16U,
                                      TRJITT_SIM_GEAR_2_MULTICORE_COW, out_g2, &st2) == 0);
        const uint32_t hints[2] = { TRJITT_SIM_GEAR_1_SIMD, TRJITT_SIM_GEAR_1_LOCKSTEP };
        for (int hi = 0; hi < 2; hi++) {
            memset(out_g1, 0xEE, sizeof(out_g1));
            assert(trjitt_sim_quote_batch(eng, &fix.tx, patches, 16U, hints[hi], out_g1, &st1) == 0);
            assert(st1.selected_gear == TRJITT_SIM_GEAR_1_SIMD);
            if (hi == 1) assert(st1.gear1_native == 0U);
            for (int q = 0; q < 16; q++) {
                assert(out_g1[q].err.kind == TRJITT_SIM_OK);
                assert(out_g1[q].err.kind         == out_g2[q].err.kind);
                assert(out_g1[q].units_consumed   == out_g2[q].units_consumed);
                assert(out_g1[q].post_dst_balance == out_g2[q].post_dst_balance);
                assert(out_g1[q].amount_out_delta == out_g2[q].amount_out_delta);
                assert(out_g1[q].withheld_fee     == out_g2[q].withheld_fee);
                if (is_fee) assert(out_g1[q].withheld_fee == 5000ULL);
            }
            printf("  [OK] Gear 1 (%s, %u lanes) == Gear 2 (native JIT, 4 threads) on 16 %s quotes (cu[0]=%" PRIu64 ")\n",
                   st1.gear1_native ? "native AVX-512 image" : "lockstep interpreter", st1.simd_vector_width,
                   is_fee ? "Whirlpool+Token2022Fee" : "Whirlpool", out_g1[0].units_consumed);
            if (hi == 0 && !st1.gear1_native) break; /* both hints would run the interpreter */
        }
        trjitt_sim_engine_free(eng);
    }

    trjitt_sim_result_clear(&res);
    free(req_pks);
    free(post_ref);
    free(raw_bin);
    trjitt_sim_worker_free(w);
    trjitt_sim_loaded_fixture_free(&fix);
}

/* ============================================================================
 * Test 5: Stack, Heap & Input-Padding Hygiene Across Simulations
 *
 * One simulation plants a secret three call frames deep on the guest stack and at a chosen
 * address (heap offsets, or the realloc padding behind an account's data); the next simulation
 * on the same worker reads those exact slots without writing them first and returns what it
 * saw. A guest must find zeros there, whatever ran before it.
 * ============================================================================ */
static uint8_t *build_text_only_elf(const uint8_t *code, size_t code_len, size_t *out_len) {
    size_t hdr_len = 64U + 56U;
    size_t elf_len = hdr_len + code_len;
    uint8_t *elf = (uint8_t *)calloc(1, elf_len);
    assert(elf != NULL);
    elf[0] = 0x7f; elf[1] = 'E'; elf[2] = 'L'; elf[3] = 'F';
    elf[4] = 2; elf[5] = 1; elf[6] = 1;
    wr16(elf + 16, 3U); wr16(elf + 18, 263U); wr32(elf + 20, 1U);
    wr64(elf + 24, 0x100000000ULL); wr64(elf + 32, 64ULL); wr32(elf + 48, 3U);
    wr16(elf + 52, 64U); wr16(elf + 54, 56U); wr16(elf + 56, 1U);
    wr32(elf + 64 + 0, 1U); wr32(elf + 64 + 4, 5U);
    wr64(elf + 64 + 8, hdr_len); wr64(elf + 64 + 16, 0x100000000ULL);
    wr64(elf + 64 + 32, code_len); wr64(elf + 64 + 40, code_len);
    wr64(elf + 64 + 48, 8ULL);
    memcpy(elf + hdr_len, code, code_len);
    *out_len = elf_len;
    return elf;
}

static void test_stack_heap_hygiene(void) {
    /* ix data: [0] mode (1 plant, 2 probe), [8..16) secret, [16..24) heap offset */
    static const uint8_t probe_code[] = {
        /*  0: ldxb  r6, [r2+0]           */ 0x71, 0x26, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  1: ldxdw r7, [r2+8]           */ 0x79, 0x27, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  2: ldxdw r8, [r2+16]          */ 0x79, 0x28, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  3: lddw  r9, 0x300000000      */ 0x18, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                                             0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
        /*  5: add64 r8, r9               */ 0x0f, 0x98, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  6: call  +2  (f1 @ 9)         */ 0x85, 0x10, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
        /*  7: mov64 r0, 0                */ 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  8: exit                       */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /*  9: call  +1  (f2 @ 11)        */ 0x85, 0x10, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
        /* 10: exit                       */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 11: call  +1  (f3 @ 13)        */ 0x85, 0x10, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
        /* 12: exit                       */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 13: jeq   r6, 2, +3 (-> 17)    */ 0x15, 0x06, 0x03, 0x00, 0x02, 0x00, 0x00, 0x00,
        /* 14: stxdw [r10-8], r7          */ 0x7b, 0x7a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
        /* 15: stxdw [r8+0], r7           */ 0x7b, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 16: exit                       */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 17: ldxdw r1, [r10-8]          */ 0x79, 0xa1, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
        /* 18: ldxdw r2, [r8+0]           */ 0x79, 0x82, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 19: or64  r1, r2               */ 0x4f, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 20: stxdw [r10-16], r1         */ 0x7b, 0x1a, 0xf0, 0xff, 0x00, 0x00, 0x00, 0x00,
        /* 21: mov64 r1, r10              */ 0xbf, 0xa1, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 22: add64 r1, -16              */ 0x07, 0x01, 0x00, 0x00, 0xf0, 0xff, 0xff, 0xff,
        /* 23: mov64 r2, 8                */ 0xb7, 0x02, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
        /* 24: call sol_set_return_data   */ 0x85, 0x00, 0x00, 0x00, 0xeb, 0xd3, 0x26, 0xa2,
        /* 25: exit                       */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    };
    size_t elf_len = 0U;
    uint8_t *elf = build_text_only_elf(probe_code, sizeof(probe_code), &elf_len);

    uint8_t pid[32], payer[32], sys_id[32] = {0};
    memset(pid, 0xD7, 32U);
    memset(payer, 0x12, 32U);
    static const uint8_t CB_ID[32] = {
        0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
        0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00
    };

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(trjitt_sim_snapshot_add_program(snap, pid, elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, payer, sys_id, 1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);
    uint8_t acct[32];
    static const uint8_t acct_data[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
    memset(acct, 0xA7, 32U);
    assert(trjitt_sim_snapshot_add_account(snap, acct, pid, 5000000ULL, acct_data, sizeof(acct_data),
                                           0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);

    uint8_t keys[4][32];
    memcpy(keys[0], payer, 32U);
    memcpy(keys[1], acct,  32U);
    memcpy(keys[2], pid,   32U);
    memcpy(keys[3], CB_ID, 32U);
    static const uint8_t ix_accts[1] = { 1U };

    const uint64_t secret = 0xDEADBEEFCAFEF00DULL;
    /* Offsets from the heap base 0x300000000: start, mid and last word of the default 32 KiB
     * heap; the last word of a 256 KiB heap (requested through ComputeBudget, with a default-heap
     * run in between); and two words of the 10,240 B realloc padding behind the 16-byte account
     * (its data starts at 0x400000060). */
    static const uint64_t heap_offs[6] = {
        0x0ULL, 0x4000ULL, 0x7FF8ULL, 0x3FFF8ULL,
        0x100000060ULL + 0x18ULL, 0x100000060ULL + 0x2000ULL
    };
    uint32_t probes = 0U;

    for (size_t h = 0U; h < 6U; h++) {
        int big_heap = (heap_offs[h] == 0x3FFF8ULL);
        for (int plant_fails = 0; plant_fails < 2; plant_fails++) {
            uint8_t ix_data[24];
            uint8_t heap_req[5] = { 1U, 0U, 0U, 4U, 0U }; /* RequestHeapFrame(262144) */
            /* The heap request goes first: each instruction starts with empty return data. */
            TrjittSimCompiledIx ixs[2] = {
                { 3U, NULL, 0U, heap_req, sizeof(heap_req) },
                { 2U, ix_accts, 1U, ix_data, sizeof(ix_data) }
            };
            TrjittSimTx tx;
            memset(&tx, 0, sizeof(tx));
            tx.num_required_signatures = 1U;
            tx.num_readonly_unsigned   = 2U;
            tx.static_accounts_len     = 4U;
            tx.static_accounts         = (const uint8_t (*)[32])keys;

            TrjittSimOptions opts;
            memset(&opts, 0, sizeof(opts));
            opts.replace_recent_blockhash = 1U;
            opts.collect_return_data      = 1U;
            /* A plant that runs out of compute units still wrote its secret first. */
            TrjittSimResult res;

            memset(ix_data, 0, sizeof(ix_data));
            ix_data[0] = 1U;
            wr64(ix_data + 8, secret);
            wr64(ix_data + 16, heap_offs[h]);
            tx.instructions       = big_heap ? ixs : ixs + 1;
            tx.instructions_len   = big_heap ? 2U : 1U;
            opts.default_cu_limit = plant_fails ? (big_heap ? 163U : 13U) : 0U;
            assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
            /* The VM's instruction meter running out is `ProgramFailedToComplete`. */
            if (plant_fails) assert(res.err.kind == TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE);
            else             assert(res.err.kind == TRJITT_SIM_OK);
            trjitt_sim_result_clear(&res);
            opts.default_cu_limit = 0U;

            if (big_heap) {
                /* Default-heap run in between: the large heap must not come back dirty later. */
                ix_data[0] = 2U;
                wr64(ix_data + 16, 0x100ULL);
                tx.instructions     = ixs + 1;
                tx.instructions_len = 1U;
                assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
                assert(res.err.kind == TRJITT_SIM_OK);
                assert(res.return_data.present == 1U && res.return_data.len == 8U);
                assert(rd64(res.return_data.data) == 0ULL);
                trjitt_sim_result_clear(&res);
                probes++;
            }

            ix_data[0] = 2U;
            wr64(ix_data + 8, 0ULL);
            wr64(ix_data + 16, heap_offs[h]);
            tx.instructions     = big_heap ? ixs : ixs + 1;
            tx.instructions_len = big_heap ? 2U : 1U;
            assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
            assert(res.err.kind == TRJITT_SIM_OK);
            assert(res.return_data.present == 1U && res.return_data.len == 8U);
            if (rd64(res.return_data.data) != 0ULL) {
                fprintf(stderr, "leak: probe after %s plant at 0x300000000+0x%" PRIx64
                        " read 0x%016" PRIx64 "\n", plant_fails ? "failed" : "successful",
                        heap_offs[h], rd64(res.return_data.data));
            }
            assert(rd64(res.return_data.data) == 0ULL);
            trjitt_sim_result_clear(&res);
            probes++;
        }
    }
    printf("  [OK] stack (3 frames deep), heap and input-padding hygiene: %u probes after planted secrets read zeros\n", probes);

    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
    free(elf);
}

/* ============================================================================
 * Test 6: RPC Observables Against Stock LiteSVM
 *
 * `sim/litesvm_bench.rs` (run with `ORACLE_OUT_DIR`) writes, for every live fixture, what
 * stock LiteSVM observes: `err`, `unitsConsumed`, every log line, `returnData` and every
 * inner instruction (stack height, program, accounts, data). The same transaction is run
 * here and compared field by field. `cu_cap` variants stop the transaction halfway through
 * its compute budget, so the failure path (error, truncated logs, units) is compared too.
 * ============================================================================ */
#define ORACLE_MAX_IXS 32U
static const uint8_t ORACLE_CB_ID[32] = {
    0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
    0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00
};

static void hex_of(const uint8_t *b, size_t n, char *out) {
    static const char H[] = "0123456789abcdef";
    for (size_t i = 0U; i < n; i++) { out[2U * i] = H[b[i] >> 4]; out[2U * i + 1U] = H[b[i] & 15U]; }
    out[2U * n] = '\0';
}

/* Engine `err` in the `{:?}` form LiteSVM's `TransactionError` prints. */
static void engine_err_debug(const TrjittSimSnapshot *snap, const TrjittSimResult *res,
                             char *out, size_t cap) {
    static char json[65536];
    (void)trjitt_sim_format_rpc_json(snap, res, json, sizeof(json));
    const char *e = strstr(json, "\"err\":");
    assert(e != NULL);
    e += 6;
    unsigned ix = 0U, code = 0U;
    char name[96];
    if (strncmp(e, "null", 4U) == 0) {
        snprintf(out, cap, "ok");
    } else if (sscanf(e, "{\"InstructionError\":[%u,{\"Custom\":%u}]}", &ix, &code) == 2) {
        snprintf(out, cap, "InstructionError(%u, Custom(%u))", ix, code);
    } else if (sscanf(e, "{\"InstructionError\":[%u,\"%95[A-Za-z]\"]}", &ix, name) == 2) {
        snprintf(out, cap, "InstructionError(%u, %s)", ix, name);
    } else if (sscanf(e, "\"%95[A-Za-z]\"", name) == 1) {
        snprintf(out, cap, "%s", name);
    } else {
        snprintf(out, cap, "?");
    }
}

typedef struct OracleTally {
    uint32_t cases, err_ok, cu_ok, logs_ok, ret_ok, inner_ok;
} OracleTally;

static void compare_fixture_with_oracle(const char *fix_dir, const char *elf_dir,
                                        const char *oracle_dir, const char *name,
                                        const char *variant, OracleTally *tally) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.%s.oracle", oracle_dir, name, variant);
    FILE *of = fopen(path, "r");
    if (!of) return;

    snprintf(path, sizeof(path), "%s/%s", fix_dir, name);
    TrjittSimLoadedFixture fix;
    assert(trjitt_sim_load_live_fixture(path, elf_dir, LEAN_SVM_MODE_QUICK, &fix) == 0);
    size_t raw_len = 0U;
    uint8_t *raw = load_file(path, &raw_len);
    uint32_t n_progs = rd32(raw + 0);
    uint32_t state   = rd32(raw + 8);
    uint32_t expected_cu = rd32(raw + 16);
    const uint8_t *pkts = raw + 164U + (size_t)n_progs * 32U + state;
    uint32_t n_stages = (uint32_t)((raw_len - (size_t)(pkts - raw)) / 288U);
    uint32_t req_heap = rd32(pkts + 284U);
    int has_cb = 0;
    for (uint32_t st = 0U; st < n_stages; st++) {
        if (rd32(pkts + (size_t)st * 288U) == 253U) has_cb = 1;
    }

    /* The captured instructions, plus the same explicit ComputeBudget instructions the oracle
     * side appends when the capture has none. */
    uint8_t keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    TrjittSimCompiledIx ixs[ORACLE_MAX_IXS];
    uint8_t limit_data[5], heap_data[5];
    TrjittSimTx tx = fix.tx;
    uint32_t n_keys = tx.static_accounts_len;
    memcpy(keys, tx.static_accounts, (size_t)n_keys * 32U);
    assert(n_stages <= tx.instructions_len && n_stages + 2U <= ORACLE_MAX_IXS);
    memcpy(ixs, tx.instructions, (size_t)n_stages * sizeof(TrjittSimCompiledIx));
    uint32_t n_ixs = n_stages;
    if (!has_cb) {
        uint32_t cb_idx = n_keys;
        for (uint32_t k = 0U; k < n_keys; k++) {
            if (memcmp(keys[k], ORACLE_CB_ID, 32U) == 0) cb_idx = k;
        }
        if (cb_idx == n_keys) {
            memcpy(keys[n_keys++], ORACLE_CB_ID, 32U);
            tx.num_readonly_unsigned++;
        }
        uint32_t limit = (strcmp(variant, "cu_cap") == 0) ? (expected_cu / 2U) : 1400000U;
        limit_data[0] = 2U; wr32(limit_data + 1, limit);
        ixs[n_ixs++] = (TrjittSimCompiledIx){ (uint8_t)cb_idx, NULL, 0U, limit_data, 5U };
        if (req_heap > 32768U) {
            heap_data[0] = 1U; wr32(heap_data + 1, req_heap);
            ixs[n_ixs++] = (TrjittSimCompiledIx){ (uint8_t)cb_idx, NULL, 0U, heap_data, 5U };
        }
    }
    tx.static_accounts     = (const uint8_t (*)[32])keys;
    tx.static_accounts_len = (uint8_t)n_keys;
    tx.instructions        = ixs;
    tx.instructions_len    = n_ixs;

    TrjittSimWorker *w = trjitt_sim_worker_new(fix.snapshot);
    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.replace_recent_blockhash = 1U;
    opts.collect_logs             = 1U;
    opts.collect_inner_ixs        = 1U;
    opts.collect_return_data      = 1U;
    static TrjittSimResult res;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);

    char line[32768], want[32768], got[32768];
    int err_ok = 0, cu_ok = 0, logs_ok = 1, ret_ok = 0, inner_ok = 1;
    uint32_t log_i = 0U, inner_i = 0U, want_logs = 0U, want_inner = 0U;
    while (fgets(line, sizeof(line), of)) {
        size_t ll = strlen(line);
        while (ll > 0U && (line[ll - 1U] == '\n' || line[ll - 1U] == '\r')) line[--ll] = '\0';
        if (strncmp(line, "err ", 4U) == 0) {
            engine_err_debug(fix.snapshot, &res, got, sizeof(got));
            err_ok = (strcmp(line + 4, got) == 0);
            if (!err_ok) printf("    err: litesvm=%s engine=%s\n", line + 4, got);
        } else if (strncmp(line, "cu ", 3U) == 0) {
            uint64_t cu = strtoull(line + 3, NULL, 10);
            cu_ok = (cu == res.units_consumed);
            if (!cu_ok) printf("    cu: litesvm=%" PRIu64 " engine=%" PRIu64 "\n", cu, res.units_consumed);
        } else if (strncmp(line, "nlogs ", 6U) == 0) {
            want_logs = (uint32_t)strtoul(line + 6, NULL, 10);
            if (want_logs != res.log_count) {
                logs_ok = 0;
                printf("    logs: litesvm has %u lines, engine %u\n", want_logs, res.log_count);
            }
        } else if (strncmp(line, "log ", 4U) == 0) {
            const char *g = (log_i < res.log_count) ? res.logs[log_i] : "<missing>";
            if (strcmp(line + 4, g) != 0) {
                if (logs_ok || log_i < 3U) printf("    log[%u]: litesvm=\"%s\" engine=\"%s\"\n", log_i, line + 4, g);
                logs_ok = 0;
            }
            log_i++;
        } else if (strncmp(line, "ret ", 4U) == 0) {
            if (res.return_data.present && res.return_data.len > 0U) {
                char ph[65], dh[2U * TRJITT_SIM_MAX_RETURN_DATA + 1U];
                hex_of(res.return_data.program_id, 32U, ph);
                hex_of(res.return_data.data, res.return_data.len, dh);
                snprintf(got, sizeof(got), "%s %s", ph, dh);
            } else {
                snprintf(got, sizeof(got), "none");
            }
            ret_ok = (strcmp(line + 4, got) == 0);
            if (!ret_ok) printf("    returnData: litesvm=%s engine=%s\n", line + 4, got);
        } else if (strncmp(line, "ninner ", 7U) == 0) {
            want_inner = (uint32_t)strtoul(line + 7, NULL, 10);
            if (want_inner != res.inner_ix_count) {
                inner_ok = 0;
                printf("    innerInstructions: litesvm has %u, engine %u\n", want_inner, res.inner_ix_count);
            }
        } else if (strncmp(line, "inner ", 6U) == 0) {
            if (inner_i < res.inner_ix_count) {
                const TrjittSimInnerIx *ii = &res.inner_ixs[inner_i];
                char ph[65];
                hex_of(ii->program_id, 32U, ph);
                size_t pos = (size_t)snprintf(want, sizeof(want), "%u %u %s ",
                                              (unsigned)ii->outer_ix_index, (unsigned)ii->stack_height, ph);
                if (ii->data_len == 0U) { want[pos++] = '-'; }
                else { hex_of(ii->data, ii->data_len, want + pos); pos += 2U * ii->data_len; }
                want[pos++] = ' ';
                if (ii->accounts_len == 0U) { want[pos++] = '-'; }
                for (uint32_t a = 0U; a < ii->accounts_len; a++) {
                    hex_of(keys[ii->accounts[a]], 32U, want + pos);
                    pos += 64U;
                }
                want[pos] = '\0';
                if (strcmp(line + 6, want) != 0) {
                    if (inner_ok) printf("    inner[%u]: litesvm=%.150s\n               engine =%.150s\n", inner_i, line + 6, want);
                    inner_ok = 0;
                }
            }
            inner_i++;
        }
    }
    fclose(of);
    tally->cases++;
    tally->err_ok   += (uint32_t)err_ok;
    tally->cu_ok    += (uint32_t)cu_ok;
    tally->logs_ok  += (uint32_t)logs_ok;
    tally->ret_ok   += (uint32_t)ret_ok;
    tally->inner_ok += (uint32_t)inner_ok;
    printf("  [%s] LiteSVM oracle %-13s %-7s err=%d unitsConsumed=%d logs=%d(%u) returnData=%d innerInstructions=%d(%u)\n",
           (err_ok && cu_ok && logs_ok && ret_ok && inner_ok) ? "OK" : "DIFF", name, variant,
           err_ok, cu_ok, logs_ok, want_logs, ret_ok, inner_ok, want_inner);

    trjitt_sim_result_clear(&res);
    trjitt_sim_worker_free(w);
    trjitt_sim_loaded_fixture_free(&fix);
    free(raw);
}

/* ============================================================================
 * Test 7: Program-Address Memo
 *
 * A guest program builds a seed vector from its instruction data, calls
 * `sol_try_find_program_address` or `sol_create_program_address` and returns r0, the address
 * and the bump. The expected addresses and bumps come from an independent implementation
 * (SHA-256 plus an Ed25519 decompression test) that reproduces the example in the Solana
 * documentation: seed "helloWorld" under the System program gives
 * 46GZzzetjCURsdFPb7rcnspbEMnCBXe9kpjrsZAkKb6X with bump 254.
 *
 * Each case runs on a worker that has never derived an address, then again on the same
 * worker. Both runs must return the expected bytes and consume the same compute units, and
 * the units of a search must equal those of a single `sol_create_program_address` call plus
 * 1500 for every bump tried before the one that succeeds. The second run must be answered
 * from the memo when the key has at most 8 seeds and 128 seed bytes, and not otherwise. A
 * sweep of compute limits across the search then compares a worker that remembers the answer
 * with one that does not: the run must fail at the same limits with the same units.
 * ============================================================================ */
typedef struct PdaVec {
    const char *name;
    uint8_t     mode;        /* 1 try_find, 2 create */
    uint8_t     cnt;
    uint8_t     lens[16];
    uint8_t     pid[32];
    uint32_t    seeds_len;
    uint8_t     seeds[192];
    uint8_t     r0;
    uint8_t     bump;
    uint8_t     addr[32];
} PdaVec;

static const PdaVec PDA_VECS[] = {
    { "published example: \"helloWorld\" under the System program", 1, 1, { 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 },
      10, { 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x57, 0x6f, 0x72, 0x6c, 0x64 },
      0, 254,
      { 0x2d, 0xec, 0x91, 0x96, 0xd6, 0x88, 0xfd, 0xad, 0xb0, 0xa4, 0x40, 0xa5, 0x49, 0xba, 0x06, 0x73, 0x17, 0x27, 0x66, 0x4e, 0xef, 0x6d, 0x5b, 0xb2, 0x76, 0x14, 0xf4, 0x7a, 0x1c, 0x31, 0x29, 0x28 } },
    { "associated token account (wallet, Token program, USDC mint)", 1, 3, { 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x8c, 0x97, 0x25, 0x8f, 0x4e, 0x24, 0x89, 0xf1, 0xbb, 0x3d, 0x10, 0x29, 0x14, 0x8e, 0x0d, 0x83, 0x0b, 0x5a, 0x13, 0x99, 0xda, 0xff, 0x10, 0x84, 0x04, 0x8e, 0x7b, 0xd8, 0xdb, 0xe9, 0xf8, 0x59 },
      96, { 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac, 0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9, 0xc6, 0xfa, 0x7a, 0xf3, 0xbe, 0xdb, 0xad, 0x3a, 0x3d, 0x65, 0xf3, 0x6a, 0xab, 0xc9, 0x74, 0x31, 0xb1, 0xbb, 0xe4, 0xc2, 0xd2, 0xf6, 0xe0, 0xe4, 0x7c, 0xa6, 0x02, 0x03, 0x45, 0x2f, 0x5d, 0x61 },
      0, 255,
      { 0x85, 0x78, 0x1f, 0xa2, 0xbc, 0x49, 0x8d, 0xbe, 0x1f, 0xf4, 0xfc, 0x3b, 0x6a, 0x70, 0xf1, 0x00, 0x1e, 0x84, 0x73, 0x08, 0xfa, 0x9e, 0x60, 0x05, 0x40, 0xac, 0xee, 0x4a, 0x14, 0xde, 0x1e, 0x1b } },
    { "deep search (bump 245)", 1, 2, { 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      18, { 0x70, 0x6f, 0x6f, 0x6c, 0x2d, 0x76, 0x61, 0x75, 0x6c, 0x74, 0x47, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 },
      0, 245,
      { 0x94, 0xbf, 0xb1, 0x31, 0xdf, 0x97, 0xde, 0xbb, 0x3f, 0x21, 0x6b, 0x83, 0xfa, 0x99, 0x7a, 0xaf, 0x35, 0xcf, 0xc7, 0x73, 0x5a, 0x3d, 0x4b, 0xe4, 0x0e, 0xe9, 0x5c, 0x85, 0xd1, 0x90, 0xa6, 0x01 } },
    { "no seeds", 1, 0, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      0, { 0 },
      0, 254,
      { 0xbd, 0xb1, 0xdf, 0xf3, 0xd6, 0xde, 0x8d, 0x63, 0x38, 0x85, 0xd3, 0xdf, 0xd3, 0x9e, 0xba, 0x7d, 0x48, 0xce, 0x1a, 0x78, 0xbf, 0xc1, 0xe7, 0x9b, 0x47, 0xd0, 0xe3, 0x22, 0xbf, 0x9a, 0x6f, 0xc7 } },
    { "split \"ab\",\"c\"", 1, 2, { 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      3, { 0x61, 0x62, 0x63 },
      0, 253,
      { 0xd5, 0x4e, 0xeb, 0x49, 0x4d, 0xc1, 0xd5, 0xc8, 0x90, 0xab, 0x6a, 0xa7, 0xaa, 0x60, 0x7a, 0x79, 0x4d, 0x04, 0x2c, 0x36, 0xbe, 0xc2, 0xdc, 0xa4, 0xae, 0x09, 0xdd, 0x1f, 0x46, 0xcc, 0xb2, 0x7b } },
    { "split \"a\",\"bc\" (same bytes, same address)", 1, 2, { 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      3, { 0x61, 0x62, 0x63 },
      0, 253,
      { 0xd5, 0x4e, 0xeb, 0x49, 0x4d, 0xc1, 0xd5, 0xc8, 0x90, 0xab, 0x6a, 0xa7, 0xaa, 0x60, 0x7a, 0x79, 0x4d, 0x04, 0x2c, 0x36, 0xbe, 0xc2, 0xdc, 0xa4, 0xae, 0x09, 0xdd, 0x1f, 0x46, 0xcc, 0xb2, 0x7b } },
    { "same seeds as the published example, another program", 1, 1, { 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      10, { 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x57, 0x6f, 0x72, 0x6c, 0x64 },
      0, 254,
      { 0x23, 0x9e, 0x16, 0xcf, 0x76, 0xb2, 0xa6, 0x5d, 0x11, 0x53, 0xb5, 0x38, 0xce, 0x7f, 0xb6, 0xa9, 0x17, 0x0e, 0x0e, 0x7c, 0xd9, 0xe9, 0xf1, 0x89, 0x3f, 0xa8, 0x84, 0x10, 0x57, 0xc1, 0xa7, 0xbb } },
    { "nine seeds (not remembered)", 1, 9, { 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      9, { 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49 },
      0, 254,
      { 0x0f, 0xd6, 0x5d, 0x41, 0x0d, 0x5a, 0xb3, 0xfc, 0x28, 0x0a, 0x50, 0xb0, 0x32, 0xa6, 0xa5, 0x29, 0x9f, 0x3b, 0xef, 0xf7, 0x8c, 0x7c, 0xf7, 0x2d, 0x1d, 0xc1, 0xaf, 0x0d, 0xff, 0x6f, 0x4f, 0x0c } },
    { "160 seed bytes (not remembered)", 1, 5, { 32, 32, 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      160, { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04 },
      0, 254,
      { 0xac, 0x9f, 0x00, 0x3d, 0x3f, 0x29, 0x35, 0x2f, 0x51, 0x86, 0x2d, 0x28, 0x96, 0xce, 0x56, 0xb0, 0xda, 0xd1, 0x98, 0xf3, 0xb5, 0x50, 0xe1, 0x4a, 0x59, 0x6d, 0xa5, 0x3e, 0xa1, 0x88, 0x62, 0x79 } },
    { "eight seeds, 128 bytes (largest remembered key)", 1, 8, { 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x0c, 0x14, 0xde, 0xfc, 0x82, 0x5e, 0xc6, 0x76, 0x94, 0x25, 0x08, 0x18, 0xbb, 0x65, 0x40, 0x65, 0xf4, 0x29, 0x8d, 0x31, 0x56, 0xd5, 0x71, 0xb4, 0xd4, 0xf8, 0x09, 0x0c, 0x18, 0xe9, 0xa8, 0x63 },
      128, { 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x43, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x44, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x45, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x46, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47, 0x47 },
      0, 254,
      { 0xf6, 0x36, 0xab, 0x98, 0xf8, 0x61, 0x42, 0x44, 0x10, 0x59, 0xa6, 0xcf, 0x82, 0xe6, 0xe1, 0x0f, 0xa6, 0xca, 0xe4, 0xeb, 0x77, 0xf2, 0x65, 0x69, 0xd1, 0x11, 0x4f, 0x0d, 0x12, 0xbd, 0x8e, 0xf6 } },
    { "create: \"helloWorld\" + bump 254", 2, 2, { 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 },
      11, { 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x57, 0x6f, 0x72, 0x6c, 0x64, 0xfe },
      0, 0,
      { 0x2d, 0xec, 0x91, 0x96, 0xd6, 0x88, 0xfd, 0xad, 0xb0, 0xa4, 0x40, 0xa5, 0x49, 0xba, 0x06, 0x73, 0x17, 0x27, 0x66, 0x4e, 0xef, 0x6d, 0x5b, 0xb2, 0x76, 0x14, 0xf4, 0x7a, 0x1c, 0x31, 0x29, 0x28 } },
    { "create: \"helloWorld\" + bump 255 is a curve point", 2, 2, { 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 },
      11, { 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x57, 0x6f, 0x72, 0x6c, 0x64, 0xff },
      1, 0,
      { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 } },
    { "create: no seeds", 2, 0, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
      { 0x8c, 0x97, 0x25, 0x8f, 0x4e, 0x24, 0x89, 0xf1, 0xbb, 0x3d, 0x10, 0x29, 0x14, 0x8e, 0x0d, 0x83, 0x0b, 0x5a, 0x13, 0x99, 0xda, 0xff, 0x10, 0x84, 0x04, 0x8e, 0x7b, 0xd8, 0xdb, 0xe9, 0xf8, 0x59 },
      0, { 0 },
      1, 0,
      { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 } },
};

#define PDA_INS(op, dst, src, off, imm) \
    (uint8_t)(op), (uint8_t)(((src) << 4) | (dst)), \
    (uint8_t)((uint16_t)(off) & 0xffU), (uint8_t)((uint16_t)(off) >> 8), \
    (uint8_t)((uint32_t)(imm) & 0xffU), (uint8_t)(((uint32_t)(imm) >> 8) & 0xffU), \
    (uint8_t)(((uint32_t)(imm) >> 16) & 0xffU), (uint8_t)((uint32_t)(imm) >> 24)

/* ix data: [0] mode, [1] seed count, [2..18) seed lengths, [32..64) program id, [64..) seeds.
 * Return data: r0 (8 bytes), address (32), bump (8). */
static const uint8_t PDA_PROBE_CODE[] = {
    /*  0 mov64 r6, r2          */ PDA_INS(0xbf, 6, 2, 0, 0),
    /*  1 ldxb  r7, [r6+1]      */ PDA_INS(0x71, 7, 6, 1, 0),
    /*  2 mov64 r8, r6          */ PDA_INS(0xbf, 8, 6, 0, 0),
    /*  3 add64 r8, 64          */ PDA_INS(0x07, 8, 0, 0, 64),
    /*  4 mov64 r9, r10         */ PDA_INS(0xbf, 9, 10, 0, 0),
    /*  5 add64 r9, -512        */ PDA_INS(0x07, 9, 0, 0, -512),
    /*  6 mov64 r1, 0           */ PDA_INS(0xb7, 1, 0, 0, 0),
    /*  7 jge   r1, r7, -> 19   */ PDA_INS(0x3d, 1, 7, 11, 0),
    /*  8 mov64 r2, r6          */ PDA_INS(0xbf, 2, 6, 0, 0),
    /*  9 add64 r2, r1          */ PDA_INS(0x0f, 2, 1, 0, 0),
    /* 10 ldxb  r3, [r2+2]      */ PDA_INS(0x71, 3, 2, 2, 0),
    /* 11 mov64 r4, r1          */ PDA_INS(0xbf, 4, 1, 0, 0),
    /* 12 lsh64 r4, 4           */ PDA_INS(0x67, 4, 0, 0, 4),
    /* 13 add64 r4, r9          */ PDA_INS(0x0f, 4, 9, 0, 0),
    /* 14 stxdw [r4+0], r8      */ PDA_INS(0x7b, 4, 8, 0, 0),
    /* 15 stxdw [r4+8], r3      */ PDA_INS(0x7b, 4, 3, 8, 0),
    /* 16 add64 r8, r3          */ PDA_INS(0x0f, 8, 3, 0, 0),
    /* 17 add64 r1, 1           */ PDA_INS(0x07, 1, 0, 0, 1),
    /* 18 ja    -> 7            */ PDA_INS(0x05, 0, 0, -12, 0),
    /* 19 mov64 r0, 0           */ PDA_INS(0xb7, 0, 0, 0, 0),
    /* 20 stxdw [r10-72], r0    */ PDA_INS(0x7b, 10, 0, -72, 0),
    /* 21 stxdw [r10-104], r0   */ PDA_INS(0x7b, 10, 0, -104, 0),
    /* 22 stxdw [r10-96], r0    */ PDA_INS(0x7b, 10, 0, -96, 0),
    /* 23 stxdw [r10-88], r0    */ PDA_INS(0x7b, 10, 0, -88, 0),
    /* 24 stxdw [r10-80], r0    */ PDA_INS(0x7b, 10, 0, -80, 0),
    /* 25 mov64 r1, r9          */ PDA_INS(0xbf, 1, 9, 0, 0),
    /* 26 mov64 r2, r7          */ PDA_INS(0xbf, 2, 7, 0, 0),
    /* 27 mov64 r3, r6          */ PDA_INS(0xbf, 3, 6, 0, 0),
    /* 28 add64 r3, 32          */ PDA_INS(0x07, 3, 0, 0, 32),
    /* 29 mov64 r4, r10         */ PDA_INS(0xbf, 4, 10, 0, 0),
    /* 30 add64 r4, -104        */ PDA_INS(0x07, 4, 0, 0, -104),
    /* 31 ldxb  r0, [r6+0]      */ PDA_INS(0x71, 0, 6, 0, 0),
    /* 32 jeq   r0, 2, -> 37    */ PDA_INS(0x15, 0, 0, 4, 2),
    /* 33 mov64 r5, r10         */ PDA_INS(0xbf, 5, 10, 0, 0),
    /* 34 add64 r5, -72         */ PDA_INS(0x07, 5, 0, 0, -72),
    /* 35 call  sol_try_find_program_address */ PDA_INS(0x85, 0, 0, 0, 0x48504a38U),
    /* 36 ja    -> 38           */ PDA_INS(0x05, 0, 0, 1, 0),
    /* 37 call  sol_create_program_address   */ PDA_INS(0x85, 0, 0, 0, 0x9377323cU),
    /* 38 stxdw [r10-112], r0   */ PDA_INS(0x7b, 10, 0, -112, 0),
    /* 39 mov64 r1, r10         */ PDA_INS(0xbf, 1, 10, 0, 0),
    /* 40 add64 r1, -112        */ PDA_INS(0x07, 1, 0, 0, -112),
    /* 41 mov64 r2, 48          */ PDA_INS(0xb7, 2, 0, 0, 48),
    /* 42 call  sol_set_return_data          */ PDA_INS(0x85, 0, 0, 0, 0xa226d3ebU),
    /* 43 mov64 r0, 0           */ PDA_INS(0xb7, 0, 0, 0, 0),
    /* 44 exit                  */ PDA_INS(0x95, 0, 0, 0, 0),
};

typedef struct PdaRun {
    uint32_t err;
    uint64_t units;
    uint8_t  ret_present;
    uint8_t  ret[48];
} PdaRun;

static PdaRun pda_run(TrjittSimWorker *w, const uint8_t keys[2][32], const PdaVec *v,
                      uint8_t mode, uint32_t cu_limit) {
    uint8_t ix_data[64 + sizeof(v->seeds)];
    memset(ix_data, 0, sizeof(ix_data));
    ix_data[0] = mode;
    ix_data[1] = v->cnt;
    memcpy(ix_data + 2, v->lens, 16U);
    memcpy(ix_data + 32, v->pid, 32U);
    memcpy(ix_data + 64, v->seeds, v->seeds_len);
    TrjittSimCompiledIx ix = { 1U, NULL, 0U, ix_data, 64U + v->seeds_len };
    TrjittSimTx tx;
    memset(&tx, 0, sizeof(tx));
    tx.num_required_signatures = 1U;
    tx.num_readonly_unsigned   = 1U;
    tx.static_accounts_len     = 2U;
    tx.static_accounts         = (const uint8_t (*)[32])keys;
    tx.instructions            = &ix;
    tx.instructions_len        = 1U;
    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.replace_recent_blockhash = 1U;
    opts.collect_return_data      = 1U;
    opts.default_cu_limit         = cu_limit;
    TrjittSimResult res;
    assert(trjitt_sim_transaction(w, &tx, &opts, &res) == 0);
    PdaRun r;
    memset(&r, 0, sizeof(r));
    r.err   = (uint32_t)res.err.kind;
    r.units = res.units_consumed;
    if (res.return_data.present && res.return_data.len == 48U) {
        r.ret_present = 1U;
        memcpy(r.ret, res.return_data.data, 48U);
    }
    trjitt_sim_result_clear(&res);
    return r;
}

static int pda_run_eq(const PdaRun *a, const PdaRun *b) {
    return a->err == b->err && a->units == b->units && a->ret_present == b->ret_present &&
           memcmp(a->ret, b->ret, 48U) == 0;
}

static void test_pda_memo(void) {
    size_t elf_len = 0U;
    uint8_t *elf = build_text_only_elf(PDA_PROBE_CODE, sizeof(PDA_PROBE_CODE), &elf_len);
    uint8_t keys[2][32], sys_id[32] = {0};
    memset(keys[0], 0x12, 32U);
    memset(keys[1], 0xD9, 32U);
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(482653434ULL, 482653584ULL);
    assert(trjitt_sim_snapshot_add_program(snap, keys[1], elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
    assert(trjitt_sim_snapshot_add_account(snap, keys[0], sys_id, 1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX) == 0);
    assert(trjitt_sim_snapshot_seal(snap) == 0);

    const size_t n = sizeof(PDA_VECS) / sizeof(PDA_VECS[0]);
    uint32_t answered = 0U, searched = 0U, limits = 0U;
    for (size_t i = 0U; i < n; i++) {
        const PdaVec *v = &PDA_VECS[i];
        int remembered = v->cnt <= 8U && v->seeds_len <= 128U;
        TrjittSimWorker *w = trjitt_sim_worker_new(snap);
        assert(w != NULL && trjitt_sim_worker_pda_memo_hits(w) == 0ULL);

        PdaRun cold = pda_run(w, keys, v, v->mode, 0U);
        if (cold.err != TRJITT_SIM_OK || !cold.ret_present) {
            fprintf(stderr, "pda case '%s': err %u\n", v->name, cold.err);
        }
        assert(cold.err == TRJITT_SIM_OK && cold.ret_present);
        assert(rd64(cold.ret) == (uint64_t)v->r0);
        if (v->r0 == 0U) assert(memcmp(cold.ret + 8, v->addr, 32U) == 0);
        if (v->mode == 1U && v->r0 == 0U) assert(rd64(cold.ret + 40) == (uint64_t)v->bump);
        assert(trjitt_sim_worker_pda_memo_hits(w) == 0ULL);

        PdaRun warm = pda_run(w, keys, v, v->mode, 0U);
        assert(pda_run_eq(&cold, &warm));
        assert(trjitt_sim_worker_pda_memo_hits(w) == (remembered ? 1ULL : 0ULL));
        if (remembered) answered++; else searched++;

        if (v->mode == 1U) {
            /* Units of the search, from one create call over the same seeds on a fresh worker:
             * the find path runs three more instructions and pays 1500 per bump it skips over. */
            TrjittSimWorker *wc = trjitt_sim_worker_new(snap);
            PdaRun create = pda_run(wc, keys, v, 2U, 0U);
            assert(create.err == TRJITT_SIM_OK);
            uint64_t search_units = 1500ULL * (uint64_t)(256U - (v->r0 == 0U ? v->bump : 0U));
            assert(cold.units == create.units - 1500ULL + 3ULL + search_units);
            trjitt_sim_worker_free(wc);

            /* `w` remembers the answer; `fresh` does not until a run of its own succeeds. */
            TrjittSimWorker *fresh = trjitt_sim_worker_new(snap);
            /* Limits from just below the call, in steps of 250 units, to just above the whole
             * run, then the last failing limit and the first that succeeds. */
            uint64_t lim = cold.units - search_units - 110ULL;
            int tail = 0;
            while (tail < 3) {
                uint64_t L = lim;
                if (lim > cold.units + 250ULL) {
                    L = (tail == 0) ? cold.units - 1ULL : (tail == 1 ? cold.units : cold.units + 1ULL);
                    tail++;
                } else {
                    lim += 250ULL;
                }
                PdaRun a = pda_run(fresh, keys, v, 1U, (uint32_t)L);
                PdaRun b = pda_run(w, keys, v, 1U, (uint32_t)L);
                if (!pda_run_eq(&a, &b)) {
                    fprintf(stderr, "pda case '%s' limit %" PRIu64 ": search err %u units %" PRIu64
                            ", remembered err %u units %" PRIu64 "\n", v->name, L,
                            a.err, a.units, b.err, b.units);
                }
                assert(pda_run_eq(&a, &b));
                /* Out of units inside the syscall is `ComputationalBudgetExceeded`; the VM's own
                 * meter running out before or after it is `ProgramFailedToComplete` (as LiteSVM
                 * reports both, see the oracle test). */
                if (L < cold.units) assert(a.err == TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET ||
                                           a.err == TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE);
                else                assert(a.err == TRJITT_SIM_OK && a.units == cold.units);
                limits++;
            }
            trjitt_sim_worker_free(fresh);
        }
        trjitt_sim_worker_free(w);
    }

    /* Per-call cost on one worker: the associated-token-account key answered from the memo,
     * against distinct keys that each run the search once. */
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    PdaVec ata = PDA_VECS[1];
    (void)pda_run(w, keys, &ata, 1U, 0U);
    const uint32_t reps = 20000U;
    uint64_t t0 = now_ns();
    for (uint32_t i = 0U; i < reps; i++) (void)pda_run(w, keys, &ata, 1U, 0U);
    uint64_t hit_ns = (now_ns() - t0) / reps;
    assert(trjitt_sim_worker_pda_memo_hits(w) == (uint64_t)reps);
    t0 = now_ns();
    for (uint32_t i = 0U; i < reps; i++) {
        wr32(ata.seeds, 0x51000000U + i);   /* a new wallet each time */
        (void)pda_run(w, keys, &ata, 1U, 0U);
    }
    uint64_t miss_ns = (now_ns() - t0) / reps;
    assert(trjitt_sim_worker_pda_memo_hits(w) == (uint64_t)reps);
    trjitt_sim_worker_free(w);

    printf("  [OK] program-address memo: %zu cases match the reference (%u answered from the memo, %u outside its key), "
           "%u compute-limit points equal with and without it; simulated tx %" PRIu64 " ns remembered vs %" PRIu64 " ns searched\n",
           n, answered, searched, limits, hit_ns, miss_ns);
    trjitt_sim_snapshot_free(snap);
    free(elf);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    printf("=== trjitt_sim_engine conformance & negative-control suite ===\n");
    test_epoch_reset_and_10000_cow_isolation();
    test_rpc_observables_and_negative_controls();
    test_two_lookup_tables();
    test_jito_5tx_simulate_bundle();
    test_stack_heap_hygiene();
    test_pda_memo();

    const char *fix_dir = getenv("LIVE_FIXTURE_DIR");
    const char *elf_dir = getenv("LIVE_ELF_DIR");
    if (fix_dir && elf_dir) {
        const char *names[] = {
            "285.bin", "fee.bin", "tx40.bin", "tx49.bin",
            "tx285.bin", "tx356.bin", "route296.bin", "route302.bin"
        };
        for (size_t i = 0U; i < sizeof(names) / sizeof(names[0]); i++) {
            char p[1024];
            snprintf(p, sizeof(p), "%s/%s", fix_dir, names[i]);
            verify_live_mainnet_fixture(p, elf_dir);
        }
    }

    const char *oracle_dir = getenv("LITESVM_ORACLE_DIR");
    if (fix_dir && elf_dir && oracle_dir) {
        const char *names[] = {
            "285.bin", "fee.bin", "tx40.bin", "tx49.bin",
            "tx285.bin", "tx356.bin", "route296.bin", "route302.bin"
        };
        OracleTally tally;
        memset(&tally, 0, sizeof(tally));
        for (size_t i = 0U; i < sizeof(names) / sizeof(names[0]); i++) {
            compare_fixture_with_oracle(fix_dir, elf_dir, oracle_dir, names[i], "base", &tally);
            compare_fixture_with_oracle(fix_dir, elf_dir, oracle_dir, names[i], "cu_cap", &tally);
        }
        printf("  LiteSVM oracle: %u cases; err %u, unitsConsumed %u, logs %u, returnData %u, innerInstructions %u equal\n",
               tally.cases, tally.err_ok, tally.cu_ok, tally.logs_ok, tally.ret_ok, tally.inner_ok);
        assert(tally.cases > 0U);
        assert(tally.err_ok == tally.cases && tally.cu_ok == tally.cases && tally.logs_ok == tally.cases &&
               tally.ret_ok == tally.cases && tally.inner_ok == tally.cases);
    }

    printf("ALL trjitt_sim_engine conformance checks PASSED!\n");
    return 0;
}
