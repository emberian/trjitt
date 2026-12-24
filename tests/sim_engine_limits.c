/*
 * tests/sim_engine_limits.c
 * What a request can claim and the engine must not believe: heap sizes, lengths, indices and
 * patches that do not fit, bundles larger than the overlay. Every gear has to give the same
 * answer. Then the worker pool under batches whose thread count changes every time, and account
 * growth windows, which start closed to stores and must read as zeros in every later run.
 * Build with -fsanitize=address and with -fsanitize=thread -DSIM_POOL_TEST_DELAY_US=30.
 */
#include "sim_test_util.h"

#define SOL 1000000000ULL
static Key PAYER, P, A, B;
static uint8_t *g_elf;
static size_t   g_elf_len;

static TrjittSimSnapshot *base_snapshot(uint64_t a_len) {
    TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1000U, 1150U);
    assert(trjitt_sim_snapshot_add_program(s, P.b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t *d = (uint8_t *)calloc(1, a_len + 1U);
    wr64(d, 1000U);
    add_acct(s, PAYER, SYSTEM_ID, 1000U * SOL, NULL, 0U);
    add_acct(s, A, P, SOL, d, a_len);
    add_acct(s, B, P, SOL, d, a_len);
    free(d);
    assert(trjitt_sim_snapshot_seal(s) == 0);
    return s;
}

/* `A.data[0..8] += v`, then return the new value. The operand sits at a known script offset. */
#define ADD_OPERAND_OFFSET 16U
static void add_script(Script *sc, uint64_t a_len) {
    const uint64_t lens[1] = { a_len };
    s_add(sc, acct_va(lens, 0U) + A_DATA, 0U);
    s_return(sc, acct_va(lens, 0U) + A_DATA);
    s_end(sc);
}

static const uint32_t GEARS[3] = {
    TRJITT_SIM_GEAR_2_MULTICORE_COW, TRJITT_SIM_GEAR_1_LOCKSTEP, TRJITT_SIM_GEAR_1_SIMD
};

/* ---- 1. fields a message can lie about ---- */
static void test_hostile_messages(void) {
    TrjittSimSnapshot *snap = base_snapshot(64U);
    TrjittSimEngine *eng = trjitt_sim_engine_new(snap, 2U);
    static TIx ix[2];
    static TTx t;
    Script sc = { .len = 0U };
    add_script(&sc, 64U);
    uint32_t cases = 0U;

    enum { OK_BASE, HEAP_ALL_ONES, HEAP_SMALL, HEAP_BIG, HEAP_ODD, HEAP_OK, LONG_DATA, TOO_LONG_DATA,
           MANY_ACCTS, ACCT_INDEX, PROG_INDEX, NULL_DATA, MANY_IXS, NAMED_TWICE, N_CASES };
    for (int c = 0; c < N_CASES; c++) {
        memset(ix, 0, sizeof(ix));
        ix[0].prog = P;
        ix_acct(&ix[0], A, KF_W);
        ix_script(&ix[0], &sc);
        ix[1].prog = COMPUTE_BUDGET;
        ix[1].data[0] = 1U;
        ix[1].data_len = 5U;
        wr32(ix[1].data + 1, 65536U);
        compile_tx(&t, PAYER, ix, 2U);
        uint8_t  heap[5] = { 1U, 0U, 0U, 1U, 0U };
        uint8_t  long_data[4096], many[TRJITT_SIM_MAX_IX_ACCOUNTS + 1U];
        uint32_t want = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA, want_ix = 1U;
        memset(long_data, 0, sizeof(long_data));
        memcpy(long_data, sc.b, sc.len);
        memset(many, t.idx[0][0], sizeof(many));
        switch (c) {
            case OK_BASE:       want = TRJITT_SIM_OK; want_ix = 0U; break;
            case HEAP_ALL_ONES: wr32(heap + 1, 0xFFFFFFFFU); t.ixs[1].data = heap; break;
            case HEAP_SMALL:    wr32(heap + 1, 31744U);      t.ixs[1].data = heap; break;
            case HEAP_BIG:      wr32(heap + 1, 263168U);     t.ixs[1].data = heap; break;
            case HEAP_ODD:      wr32(heap + 1, 32769U);      t.ixs[1].data = heap; break;
            case HEAP_OK:       wr32(heap + 1, 262144U);     t.ixs[1].data = heap;
                                want = TRJITT_SIM_OK; want_ix = 0U; break;
            /* 1,100 bytes used to overrun a 1,024-byte lane buffer; it is a legal length. */
            case LONG_DATA:     t.ixs[0].data = long_data; t.ixs[0].data_len = 1100U;
                                want = TRJITT_SIM_OK; want_ix = 0U; break;
            case TOO_LONG_DATA: t.ixs[0].data = long_data; t.ixs[0].data_len = 4096U;
                                want = TRJITT_SIM_ERR_ENGINE; want_ix = 0U; break;
            case MANY_ACCTS:    t.ixs[0].accounts = many; t.ixs[0].accounts_len = TRJITT_SIM_MAX_IX_ACCOUNTS + 1U;
                                want = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT; want_ix = 0U; break;
            case ACCT_INDEX:    many[0] = 0xF0U; t.ixs[0].accounts = many; t.ixs[0].accounts_len = 1U;
                                want = TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS; want_ix = 0U; break;
            case PROG_INDEX:    t.ixs[1].program_id_index = 0xF0U;
                                want = TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS; break;
            case NULL_DATA:     t.ixs[0].data = NULL; want = TRJITT_SIM_ERR_INVALID_PARAMS; want_ix = 0U; break;
            case MANY_IXS:      /* 40 instructions: more than Gear 2 once copied onto its stack */
                for (uint32_t k = 1U; k < 40U; k++) t.ixs[k] = t.ixs[0];
                t.tx.instructions_len = 40U; want = TRJITT_SIM_OK; want_ix = 0U; break;
            case NAMED_TWICE:   memcpy(t.keys[t.idx[0][0]], PAYER.b, 32U); want = TRJITT_SIM_ERR_ACCOUNT_LOADED_TWICE; want_ix = 0U; break;
            default: break;
        }
        for (uint32_t g = 0U; g < 3U; g++) {
            TrjittSimQuotePatch q[20];
            TrjittSimQuoteOut   o[20];
            memset(q, 0, sizeof(q));
            memset(o, 0xEE, sizeof(o));
            for (uint32_t k = 0U; k < 20U; k++) {
                q[k].data_offset = ADD_OPERAND_OFFSET;
                q[k].data_len = 8U;
                wr64(q[k].bytes, k);
                q[k].probe_src_acct = q[k].probe_dst_acct = 0xFFU;
            }
            assert(trjitt_sim_quote_batch(eng, &t.tx, q, 20U, GEARS[g], o, NULL) == 0);
            for (uint32_t k = 0U; k < 20U; k++) {
                if (o[k].err.kind != want || o[k].err.ix_index != want_ix) {
                    fprintf(stderr, "case %d gear %u quote %u: err %u at %u, want %u at %u\n", c, GEARS[g], k,
                            o[k].err.kind, o[k].err.ix_index, want, want_ix);
                    abort();
                }
                cases++;
            }
        }
        /* The single-transaction path takes the same view. */
        static TrjittSimResult r;
        TrjittSimWorker *w = trjitt_sim_worker_new(snap);
        assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0);
        assert(r.err.kind == want && r.err.ix_index == want_ix);
        trjitt_sim_result_clear(&r);
        trjitt_sim_worker_free(w);
    }
    printf("  [OK] %u quotes of transactions with out-of-range fields: same error from every gear\n", cases);
    trjitt_sim_engine_free(eng);
    trjitt_sim_snapshot_free(snap);
}

/* ---- what a validator has and the engine does not ----
 * A transaction that asks for it must end in TRJITT_SIM_ERR_ENGINE, on every gear: an instruction
 * error would say that it fails on chain, and here nobody knows. The controls ask for what both
 * have, or neither. */
#define CODE_SYSCALL(hash) { I(0x85, 0, 0, 0, hash), I(0xb7, 0, 0, 0, 0), I(0x95, 0, 0, 0, 0) }
/* sol_get_sysvar(instruction data, r10 - 8, 0, 8), and what it returned */
static const uint8_t CODE_SYSVAR[] = {
    I(0xbf, 1, 2, 0, 0), I(0xbf, 2, 10, 0, 0), I(0x07, 2, 0, 0, -8), I(0xb7, 3, 0, 0, 0), I(0xb7, 4, 0, 0, 8),
    I(0x85, 0, 0, 0, 0x13c1b505), I(0x95, 0, 0, 0, 0) };
/* sol_memcmp_ of the first account's data with itself, as many bytes as the instruction data says, and the answer */
static const uint8_t CODE_MEMCMP[] = {
    I(0x79, 3, 2, 0, 0), I(0x07, 1, 0, 0, 96), I(0xbf, 2, 1, 0, 0), I(0xbf, 4, 10, 0, 0), I(0x07, 4, 0, 0, -8),
    I(0x85, 0, 0, 0, 0x5fdcde31), I(0x61, 0, 10, -8, 0), I(0x95, 0, 0, 0, 0) };

static void test_beyond_engine(void) {
    static const uint8_t recover[] = CODE_SYSCALL(0x17e40350), abort_[] = CODE_SYSCALL(0xb6fc1a11);
    static const struct { const uint8_t *code; size_t len; } CODE[4] = {
        { recover, sizeof(recover) }, { abort_, sizeof(abort_) }, { CODE_SYSVAR, sizeof(CODE_SYSVAR) }, { CODE_MEMCMP, sizeof(CODE_MEMCMP) } };
    static const uint8_t SLOT_HASHES[32] = {
        0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2f, 0x0a, 0xaf, 0xc6, 0xf2, 0x65, 0xe3, 0xfb, 0x77, 0xcc, 0x7a,
        0xda, 0x82, 0xc5, 0x29, 0xd0, 0xbe, 0x3b, 0x13, 0x6e, 0x2d, 0x00, 0x55, 0x20, 0x00, 0x00, 0x00 };
    const uint64_t len = 300000U;           /* more than 256 KiB */
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    Key prog[4];
    for (uint32_t k = 0U; k < 4U; k++) {
        size_t n = 0U;
        uint8_t *elf = build_v3_elf(CODE[k].code, CODE[k].len, &n);
        prog[k] = key_num(0x61U, k);
        assert(trjitt_sim_snapshot_add_program(snap, prog[k].b, elf, n, LEAN_SVM_MODE_QUICK) == 0);
        free(elf);
    }
    assert(trjitt_sim_snapshot_add_program(snap, P.b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t *d = (uint8_t *)calloc(1, len);
    add_acct(snap, PAYER, SYSTEM_ID, 1000U * SOL, NULL, 0U);
    add_acct(snap, A, P, SOL, d, len);
    free(d);
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    TrjittSimEngine *eng = trjitt_sim_engine_new(snap, 2U);

    enum { RECOVER, SYSVAR, NONCE_5, NONCE_6, NONCE_7, NONCE_12, SYSTEM_13, NO_PROGRAM, CPI_DATA, LONG_FILL,
           ABORT, SYSVAR_UNKNOWN, SYSTEM_14, LONG_COMPARE, COMPARE_PAST_END, N_CASES };
    for (int c = 0; c < N_CASES; c++) {
        static TIx ix[1];
        static TTx t;
        uint32_t want = TRJITT_SIM_ERR_ENGINE;
        memset(ix, 0, sizeof(ix));
        ix_acct(&ix[0], A, KF_W);
        ix[0].data_len = 32U;
        switch (c) {
            case RECOVER:          ix[0].prog = prog[0]; break;
            case SYSVAR:           ix[0].prog = prog[2]; memcpy(ix[0].data, SLOT_HASHES, 32U); break;
            case NONCE_5: case NONCE_6: case NONCE_7:
                                   ix[0].prog = SYSTEM_ID; wr32(ix[0].data, 5U + (uint32_t)(c - NONCE_5)); break;
            case NONCE_12:         ix[0].prog = SYSTEM_ID; wr32(ix[0].data, 12U); break;
            case SYSTEM_13:        ix[0].prog = SYSTEM_ID; wr32(ix[0].data, 13U); break;
            case NO_PROGRAM:       ix[0].prog = key_fill(0x77); break;
            case CPI_DATA: {       /* 1,025 bytes of instruction data, for the program itself */
                const uint64_t lens[2] = { len, 0U }, heap = 0x300000000ULL;
                const uint64_t p_va = acct_va(lens, 1U);
                Script s = { .len = 0U };
                uint8_t call[48];
                memset(call, 0, sizeof(call));
                wr64(call, p_va + 8U); wr64(call + 8, heap); wr64(call + 24, heap + 1024U); wr64(call + 32, 1025U);
                s_copy(&s, heap, call, sizeof(call));
                s_op(&s, 3U, heap, heap); s_end(&s);
                ix[0].prog = P; ix_acct(&ix[0], P, 0U); ix_script(&ix[0], &s);
                break;
            }
            case LONG_FILL: {      /* legal, and more than the overlay holds */
                const uint64_t lens[1] = { len };
                Script s = { .len = 0U };
                s_memset(&s, acct_va(lens, 0U) + A_DATA, 1U, len); s_end(&s);
                ix[0].prog = P; ix_script(&ix[0], &s);
                want = TRJITT_SIM_ERR_OVERLAY_CAPACITY;
                break;
            }
            case ABORT:            ix[0].prog = prog[1]; want = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE; break;
            case SYSVAR_UNKNOWN:   ix[0].prog = prog[2]; memset(ix[0].data, 0x99, 32U); want = TRJITT_SIM_IX_ERR_CUSTOM; break;
            case SYSTEM_14:        ix[0].prog = SYSTEM_ID; wr32(ix[0].data, 14U); want = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA; break;
            case LONG_COMPARE:     ix[0].prog = prog[3]; wr64(ix[0].data, len); want = TRJITT_SIM_OK; break;
            case COMPARE_PAST_END: ix[0].prog = prog[3]; wr64(ix[0].data, 2000000U);
                                   want = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE; break;
            default: break;
        }
        compile_tx(&t, PAYER, ix, 1U);
        for (uint32_t g = 0U; g < 3U; g++) {
            TrjittSimQuotePatch q[9];
            TrjittSimQuoteOut   o[9];
            memset(q, 0, sizeof(q));
            for (uint32_t k = 0U; k < 9U; k++) q[k].probe_src_acct = q[k].probe_dst_acct = 0xFFU;
            assert(trjitt_sim_quote_batch(eng, &t.tx, q, 9U, GEARS[g], o, NULL) == 0);
            for (uint32_t k = 0U; k < 9U; k++) {
                if (o[k].err.kind != want) fprintf(stderr, "beyond the engine, case %d gear %u quote %u: err %u, want %u\n", c, GEARS[g], k, o[k].err.kind, want);
                assert(o[k].err.kind == want);
            }
        }
        static TrjittSimResult r;
        TrjittSimWorker *w = trjitt_sim_worker_new(snap);
        assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0);
        if (r.err.kind != want) fprintf(stderr, "beyond the engine, case %d: err %u, want %u\n", c, r.err.kind, want);
        assert(r.err.kind == want);
        trjitt_sim_result_clear(&r);
        /* It leaves nothing behind: the next transaction of the worker has an outcome again. */
        memset(ix, 0, sizeof(ix));
        ix[0].prog = COMPUTE_BUDGET; ix[0].data[0] = 2U; wr32(ix[0].data + 1, 1000U); ix[0].data_len = 5U;
        compile_tx(&t, PAYER, ix, 1U);
        assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0 && r.err.kind == TRJITT_SIM_OK);
        trjitt_sim_result_clear(&r);
        trjitt_sim_worker_free(w);
    }
    printf("  [OK] what the engine lacks is the engine's error, on every gear; %d controls keep their outcome\n", N_CASES - ABORT);
    trjitt_sim_engine_free(eng);
    trjitt_sim_snapshot_free(snap);
}

/* ---- bytes a transaction is not to see ---- */
static void test_holes(uint64_t a_len) {
    TrjittSimSnapshot *snap = base_snapshot(a_len);
    static TIx ix[1];
    static TTx t;
    Script sc = { .len = 0U };
    add_script(&sc, a_len);                 /* reads and writes A.data[0..8) */
    memset(ix, 0, sizeof(ix));
    ix[0].prog = P;
    ix_acct(&ix[0], A, KF_W);
    ix_script(&ix[0], &sc);
    compile_tx(&t, PAYER, ix, 1U);
    const uint32_t a = t.idx[0][0];
    static const struct { uint32_t off, len; int saw; } CASE[] = {
        { 8U, 8U, 1 }, { 8U, 1U, 1 }, { 15U, 1U, 1 }, { 4U, 8U, 1 },    /* any byte of the word */
        { 16U, 1U, 0 }, { 0U, 8U, 0 }, { 24U, 16U, 0 },                 /* others */
    };
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    static TrjittSimResult r, q;
    assert(trjitt_sim_transaction(w, &t.tx, NULL, &q) == 0 && q.err.kind == TRJITT_SIM_OK);
    for (size_t c = 0U; c < sizeof(CASE) / sizeof(CASE[0]); c++) {
        const TrjittSimHole h = { a, CASE[c].off, CASE[c].len };
        int saw = -1;
        assert(trjitt_sim_transaction_blind(w, &t.tx, NULL, &h, 1U, &r, &saw) == 0);
        if (saw != CASE[c].saw || (!saw && (r.err.kind != TRJITT_SIM_OK || r.units_consumed != q.units_consumed))) {
            fprintf(stderr, "hole of %u bytes at %u: saw %d, error %u, %llu units\n", CASE[c].len, CASE[c].off, saw, r.err.kind, (unsigned long long)r.units_consumed);
            abort();
        }
        trjitt_sim_result_clear(&r);
    }
    /* and none is left behind */
    assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0 && r.err.kind == TRJITT_SIM_OK && r.units_consumed == q.units_consumed);
    trjitt_sim_result_clear(&r); trjitt_sim_result_clear(&q);
    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
    printf("  [OK] a transaction misses the bytes it reads and no others (account of %llu bytes)\n", (unsigned long long)a_len);
}

/* ---- 2. patches that do not fit: an error for that quote, the right value for the others ---- */
static void test_patches(void) {
    TrjittSimSnapshot *snap = base_snapshot(80U);
    TrjittSimEngine *eng = trjitt_sim_engine_new(snap, 2U);
    static TIx ix[2];
    static TTx t;
    memset(ix, 0, sizeof(ix));
    Script sc = { .len = 0U };
    add_script(&sc, 80U);
    ix[0].prog = P;
    ix_acct(&ix[0], A, KF_W);
    ix_script(&ix[0], &sc);
    ix[1].prog = COMPUTE_BUDGET;
    ix[1].data[0] = 2U;
    wr32(ix[1].data + 1, 100000U);
    ix[1].data_len = 5U;
    compile_tx(&t, PAYER, ix, 2U);
    uint8_t a_idx = t.idx[0][0];

    uint64_t gear2_cu = 0U;
    for (uint32_t g = 0U; g < 3U; g++) {
        TrjittSimQuotePatch q[24];
        TrjittSimQuoteOut   o[24];
        memset(q, 0, sizeof(q));
        for (uint32_t k = 0U; k < 24U; k++) {
            q[k].data_offset = ADD_OPERAND_OFFSET;
            q[k].data_len = 8U;
            wr64(q[k].bytes, 5U * k);
            q[k].probe_src_acct = a_idx;
            q[k].probe_dst_acct = a_idx;
            q[k].balance_offset = 72U;    /* the last word of the account */
        }
        q[1].data_offset = sc.len - 7U;               /* one byte past the end */
        q[2].data_offset = 0xFFFFFFFCU;               /* offset + length wraps to 4 */
        q[3].data_len = 17U;                          /* more bytes than a patch has */
        q[4].data_len = 0xFFFFFFF8U;
        q[5].ix_index = 2U;
        q[6].ix_index = 0xFFFFFFFFU;
        q[7].probe_src_acct = 40U;
        q[8].probe_dst_acct = 254U;
        q[9].data_len = 0U;                           /* the transaction as it is */
        q[10].ix_index = 1U; q[10].data_offset = 1U; q[10].data_len = 4U; /* a one-unit budget */
        wr32(q[10].bytes, 1U);
        q[11].ix_index = 1U; q[11].data_offset = 0U; q[11].data_len = 5U; /* an absurd heap */
        q[11].bytes[0] = 1U; wr32(q[11].bytes + 1, 0xFFFFFC00U);
        assert(trjitt_sim_quote_batch(eng, &t.tx, q, 24U, GEARS[g], o, NULL) == 0);
        for (uint32_t k = 0U; k < 24U; k++) {
            uint32_t want = (k >= 1U && k <= 8U) ? TRJITT_SIM_ERR_INVALID_PARAMS
                          : (k == 10U) ? TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE
                          : (k == 11U) ? TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA : TRJITT_SIM_OK;
            if (o[k].err.kind != want) fprintf(stderr, "gear %u quote %u: err %u, want %u\n", GEARS[g], k, o[k].err.kind, want);
            assert(o[k].err.kind == want);
            if (want == TRJITT_SIM_OK) {
                if (gear2_cu == 0U) gear2_cu = o[k].units_consumed;
                assert(o[k].units_consumed == gear2_cu && o[k].post_dst_balance == 0U);
            }
        }
        /* And the patched value really arrives, read back from the account. */
        for (uint32_t k = 0U; k < 24U; k++) q[k] = (TrjittSimQuotePatch){
            .data_offset = ADD_OPERAND_OFFSET, .data_len = 8U, .probe_src_acct = 0xFFU, .probe_dst_acct = 0xFFU };
        for (uint32_t k = 0U; k < 24U; k++) wr64(q[k].bytes, 7U * k);
        t.tx.instructions_len = 1U;                   /* return data survives the last instruction */
        assert(trjitt_sim_quote_batch(eng, &t.tx, q, 24U, GEARS[g], o, NULL) == 0);
        t.tx.instructions_len = 2U;
        for (uint32_t k = 0U; k < 24U; k++) assert(o[k].err.kind == TRJITT_SIM_OK && o[k].return_data_u64 == 1000U + 7U * k);
    }
    printf("  [OK] patches that do not fit fail alone, on every gear\n");
    trjitt_sim_engine_free(eng);
    trjitt_sim_snapshot_free(snap);
}

/* ---- 3. a bundle that needs more accounts than the overlay has entries for ---- */
static void test_overlay_overflow(void) {
    TrjittSimSnapshot *snap = base_snapshot(64U);
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    enum { TXS = 24, NEW = 40 };
    static TIx ix[TXS];
    static TTx t[TXS];
    static TrjittSimTx txs[TXS];
    static TrjittSimResult res[TXS];
    memset(ix, 0, sizeof(ix));
    for (uint32_t i = 0U; i < TXS; i++) {
        Script sc = { .len = 0U };
        s_end(&sc);
        ix[i].prog = P;
        for (uint32_t k = 0U; k < NEW; k++) ix_acct(&ix[i], key_num(0x90, i * 1000U + k), KF_W);
        ix_script(&ix[i], &sc);
        compile_tx(&t[i], PAYER, &ix[i], 1U);
        txs[i] = t[i].tx;
    }
    TrjittSimBundleResult b;
    assert(trjitt_sim_bundle(w, txs, TXS, NULL, res, &b) == 0);
    assert(b.succeeded == 0U && b.first_err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY);
    /* 768 entries: the payer and 19 x 40 new accounts fit, the 20th transaction does not. */
    assert(b.failed_tx_index == 19U);
    for (uint32_t i = 0U; i <= b.failed_tx_index; i++) trjitt_sim_result_clear(&res[i]);
    /* The worker is as good as new. */
    assert(trjitt_sim_bundle(w, txs, 5U, NULL, res, &b) == 0);
    assert(b.succeeded == 1U);
    for (uint32_t i = 0U; i < 5U; i++) trjitt_sim_result_clear(&res[i]);
    printf("  [OK] a %u-transaction bundle past the overlay's capacity stops with that error\n", (unsigned)TXS);
    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(snap);
}

/* ---- 4. the pool: every quote computed exactly once, whatever the previous fan-out was ---- */
static void test_pool(uint32_t rounds) {
    TrjittSimSnapshot *snap = base_snapshot(64U);
    TrjittSimEngine *eng = trjitt_sim_engine_new(snap, 8U);
    static TIx ix[1];
    static TTx t;
    memset(ix, 0, sizeof(ix));
    Script sc = { .len = 0U };
    add_script(&sc, 64U);
    ix[0].prog = P;
    ix_acct(&ix[0], A, KF_W);
    ix_script(&ix[0], &sc);
    compile_tx(&t, PAYER, ix, 1U);
    enum { MAX_N = 4096 };
    TrjittSimQuotePatch *q = (TrjittSimQuotePatch *)calloc(MAX_N, sizeof(*q));
    TrjittSimQuoteOut   *o = (TrjittSimQuoteOut *)calloc(MAX_N, sizeof(*o));
    uint32_t seen[9] = { 0U };
    uint64_t one_cu = 0U, item_ns = 1000U;
    for (uint32_t r = 0U; r < rounds; r++) {
        /* The engine wakes a helper per 100 us of work it expects: ask for 1, 2, 8 and 2 threads,
         * from the cost per quote seen so far (which depends on the build and the machine). */
        static const uint64_t work_ns[4] = { 50000U, 250000U, 1200000U, 250000U };
        uint32_t n = (uint32_t)(work_ns[r % 4U] / item_ns) + 1U;
        if (n > MAX_N) n = MAX_N;
        for (uint32_t k = 0U; k < n; k++) {
            q[k].data_offset = ADD_OPERAND_OFFSET;
            q[k].data_len = 8U;
            wr64(q[k].bytes, (uint64_t)r * 100000ULL + k);
            q[k].probe_src_acct = q[k].probe_dst_acct = 0xFFU;
        }
        TrjittSimBatchStats st;
        assert(trjitt_sim_quote_batch(eng, &t.tx, q, n, TRJITT_SIM_GEAR_2_MULTICORE_COW, o, &st) == 0);
        /* A helper still writing after the batch returned would race with this read and wipe. */
        for (uint32_t k = 0U; k < n; k++) {
            assert(o[k].err.kind == TRJITT_SIM_OK);
            assert(o[k].return_data_u64 == 1000U + (uint64_t)r * 100000ULL + k);
        }
        if (one_cu == 0U) one_cu = o[0].units_consumed;
        assert(st.total_units_consumed == one_cu * n);
        memset(o, 0xA5, (size_t)n * sizeof(*o));
        seen[st.worker_threads_used]++;
        uint64_t ns = st.elapsed_ns * st.worker_threads_used / n;
        if (r % 4U == 0U) item_ns = (item_ns * 7U + ns) / 8U + 1U;
    }
    printf("  [OK] pool: %u batches; by thread count:", rounds);
    for (uint32_t k = 1U; k <= 8U; k++) printf(" %u", seen[k]);
    printf("\n");
    assert(seen[1] > 0U && seen[2] > 0U && seen[8] > 0U);
    free(q);
    free(o);
    trjitt_sim_engine_free(eng);
    trjitt_sim_snapshot_free(snap);
}

/* ---- 5. growth windows ----
 * A run stores to the window behind an account in every way there is; the next run, of the same
 * or another program, reads the window and must see zeros. The stores themselves must be visible
 * to the run that made them. */
static uint64_t run_script(TrjittSimWorker *w, Key prog, const Script *sc, const Key *keys, uint32_t n) {
    static TIx ix[1];
    static TTx t;
    static TrjittSimResult r;
    memset(ix, 0, sizeof(ix));
    ix[0].prog = prog;
    for (uint32_t i = 0U; i < n; i++) ix_acct(&ix[0], keys[i], KF_W);
    ix_script(&ix[0], sc);
    compile_tx(&t, PAYER, ix, 1U);
    assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0);
    if (r.err.kind != TRJITT_SIM_OK) {
        for (uint32_t k = 0U; k < r.log_count; k++) fprintf(stderr, "%s\n", r.logs[k]);
    }
    assert(r.err.kind == TRJITT_SIM_OK);
    assert(r.return_data.present && r.return_data.len == 8U);
    uint64_t v = rd64(r.return_data.data);
    trjitt_sim_result_clear(&r);
    return v;
}

/* A snapshot of its own per case: what a run teaches about growth windows stays with the
 * program, and the default store forgets a program with its last snapshot. */
static TrjittSimSnapshot *window_snapshot(uint64_t a_len, const uint8_t *elf2, size_t elf2_len, Key p2, Key c) {
    TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1000U, 1150U);
    assert(trjitt_sim_snapshot_add_program(s, P.b, g_elf, g_elf_len, LEAN_SVM_MODE_QUICK) == 0);
    assert(trjitt_sim_snapshot_add_program(s, p2.b, elf2, elf2_len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t *d = (uint8_t *)calloc(1, a_len + 1U);
    add_acct(s, PAYER, SYSTEM_ID, 1000U * SOL, NULL, 0U);
    add_acct(s, A, P, SOL, d, a_len);
    add_acct(s, B, P, SOL, d, a_len);
    add_acct(s, c, P, SOL, d, 8U);
    free(d);
    assert(trjitt_sim_snapshot_seal(s) == 0);
    return s;
}

static void test_growth_windows(uint64_t a_len) {
    const Key P2 = key_fill(0x2F), C = key_fill(0x2E);
    uint8_t code2[sizeof(SCRIPT_CODE) + 8U];
    memcpy(code2, SCRIPT_CODE, sizeof(SCRIPT_CODE));
    memcpy(code2 + sizeof(SCRIPT_CODE), SCRIPT_CODE + sizeof(SCRIPT_CODE) - 8U, 8U);
    size_t elf2_len = 0U;
    uint8_t *elf2 = build_v3_elf(code2, sizeof(code2), &elf2_len);
    const uint64_t up = (a_len + 7U) & ~7ULL;

    /* The account orders a later run may have; each moves every field of the image. */
    const struct { uint32_t n; Key k[3]; uint64_t len[3]; } layout[4] = {
        { 3U, { A, B, C }, { a_len, a_len, 8U } },
        { 1U, { A },       { a_len } },
        { 3U, { C, A, B }, { 8U, a_len, a_len } },
        { 2U, { C, B },    { 8U, a_len } },
    };
    uint32_t cases = 0U, scans = 0U;
    for (uint32_t slot = 0U; slot < 3U; slot++) {
        const uint64_t data = acct_va(layout[0].len, slot) + A_DATA, used = (slot == 2U) ? 8U : up;
        const uint64_t at[6] = {
            data + used,                         /* first word of the window */
            data + used + 4096U,
            data + used + 10240U - 8U,           /* last word */
            data + used - 4U,                    /* begins in the data, ends in the window */
            data + used + 10240U - 4U,           /* begins in the window, ends in the rent epoch */
            data + used + 104U                   /* through a syscall */
        };
        for (uint32_t how = 0U; how < 6U; how++) {
            /* A mapped account's window and rent epoch are not neighbours in host memory. */
            if (how == 4U && slot < 2U && a_len > 32768U) continue;
            TrjittSimSnapshot *s = window_snapshot(a_len, elf2, elf2_len, P2, C);
            TrjittSimWorker *w = trjitt_sim_worker_new(s);
            for (int pass = 0; pass < 2; pass++) {       /* a closed window, then one learned open */
                Script plant = { .len = 0U };
                uint64_t want = (how == 4U) ? 0xFFFFFFFFD5D6D7D8ULL   /* the rent epoch as it was */
                              : (how == 5U) ? 0x6B6B6B6B6B6B6B6BULL : 0xD1D2D3D4D5D6D7D8ULL;
                if (how == 5U) s_memset(&plant, at[how], 0x6B, 100U);
                else           s_store(&plant, at[how], want);
                s_return(&plant, at[how]);
                if (how == 3U) {                         /* the data itself must end unchanged */
                    s_store(&plant, at[how], 0U);
                    s_store(&plant, at[how] + 8U, 0x4242424242424242ULL);
                }
                s_end(&plant);
                uint64_t got = run_script(w, P, &plant, layout[0].k, layout[0].n);
                if (got != want) fprintf(stderr, "slot %u way %u: stored %016" PRIx64 ", read %016" PRIx64 "\n", slot, how, want, got);
                assert(got == want);
                for (uint32_t r = 0U; r < 16U; r++) {
                    /* Every window of every layout, both programs, in an order that alternates. */
                    const uint32_t l = (r * 5U + how + slot) % 4U;
                    for (uint32_t k = 0U; k < layout[l].n; k++) {
                        Script scan = { .len = 0U };
                        uint64_t from = acct_va(layout[l].len, k) + A_DATA + ((layout[l].len[k] + 7U) & ~7ULL);
                        s_scan(&scan, from, 10240U);
                        s_end(&scan);
                        uint64_t v = run_script(w, (r & 1U) ? P2 : P, &scan, layout[l].k, layout[l].n);
                        if (v != 0U) {
                            fprintf(stderr, "leak: slot %u way %u pass %d, layout %u window %u reads %016" PRIx64 "\n",
                                    slot, how, pass, l, k, v);
                        }
                        assert(v == 0U);
                        scans++;
                    }
                }
                cases++;
            }
            trjitt_sim_worker_free(w);
            trjitt_sim_snapshot_free(s);
        }
    }
    printf("  [OK] growth windows (%" PRIu64 "-byte accounts): %u stores, %u later scans of whole windows read zeros\n",
           a_len, cases, scans);
    free(elf2);
}

/* ---- 6. a program that lives off small memory syscalls ----
 * In a streak of the same call its large accounts move into the flat input image, and are not
 * copied again while the image is known to hold them. That knowledge must not outlive a run that
 * wrote to them, a run of something else in the frame, or the snapshot. */
static void test_staged_streak(void) {
    /* 300 x sol_memcpy_(heap + 2048, heap + 2304, 32), then the script program. */
    static const uint8_t head[] = {
        I(0xbf, 6, 2, 0, 0),    I(0xb7, 8, 0, 0, 300),
        I(0xb7, 1, 0, 0, 3),    I(0x67, 1, 0, 0, 32),  I(0x07, 1, 0, 0, 2048),
        I(0xbf, 2, 1, 0, 0),    I(0x07, 2, 0, 0, 256), I(0xb7, 3, 0, 0, 32),
        I(0x85, 0, 0, 0, 0x717cc4a3), I(0x07, 8, 0, 0, -1), I(0x55, 8, 0, -9, 0),
    };
    uint8_t code[sizeof(head) + sizeof(SCRIPT_CODE) - 8U];
    memcpy(code, head, sizeof(head));
    memcpy(code + sizeof(head), SCRIPT_CODE + 8U, sizeof(SCRIPT_CODE) - 8U);
    size_t elf_len = 0U;
    uint8_t *elf = build_v3_elf(code, sizeof(code), &elf_len);
    const Key M = key_fill(0x3A), BIG = key_fill(0x3B);
    enum { BIG_LEN = 60000 };
    uint8_t *d = (uint8_t *)malloc(BIG_LEN);
    for (uint32_t i = 0U; i < BIG_LEN; i++) d[i] = (uint8_t)(i * 13U + 1U);
    const uint64_t a_word = rd64(d);        /* `A` keeps this; only `BIG` changes with the slots */
    TrjittSimSnapshot *s = trjitt_sim_snapshot_new(1000U, 1150U);
    assert(trjitt_sim_snapshot_add_program(s, M.b, elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
    add_acct(s, PAYER, SYSTEM_ID, 1000U * SOL, NULL, 0U);
    add_acct(s, BIG, M, SOL, d, BIG_LEN);
    add_acct(s, A, M, SOL, d, 64U);
    assert(trjitt_sim_snapshot_seal(s) == 0);
    TrjittSimWorker *w = trjitt_sim_worker_new(s);

    static TIx ix[1];
    static TTx t;
    static TrjittSimResult r;
    uint32_t runs = 0U;
    int      stored = 0;
    uint64_t stored_off = 0U;
    for (uint32_t it = 0U; it < 60U; it++) {
        /* 0: read; 1: store without the right to, 2: store with it; 3: another shape;
         * 4: a CPI (the engine compares the accounts there), then a store, then a fault */
        const uint32_t what = (it % 10U == 6U) ? 1U : (it % 10U == 8U) ? 2U : (it % 20U == 19U) ? 3U
                            : (it % 10U == 4U) ? 4U : 0U;
        const uint64_t lens[3] = { BIG_LEN, 64U, 0U };
        /* The run after a store reads the word that was stored to. */
        const uint64_t off = stored ? stored_off : 8U * ((it * 977U) % (BIG_LEN / 8U));
        const uint64_t wr_off = 8U * ((it * 31U) % 7000U);
        const uint64_t va = acct_va(lens, 0U) + A_DATA + off, wr_va = acct_va(lens, 0U) + A_DATA + wr_off;
        stored = what == 1U || what == 2U || what == 4U;
        stored_off = wr_off;
        Script sc = { .len = 0U };
        if (what == 4U) {
            Script inner = { .len = 0U };
            s_end(&inner);
            s_cpi(&sc, 0x300000000ULL, lens, lens, 2U, NULL, NULL, 0U, inner.b, inner.len);
            s_store(&sc, wr_va, 0xBADBADBADBADBADBULL);
            s_store(&sc, 0x10ULL, 0U);
        }
        if (what == 1U || what == 2U) s_store(&sc, wr_va, 0xBADBADBADBADBADBULL);
        if (what == 3U) s_return(&sc, acct_va(lens, 0U) + A_DATA);
        else            s_return(&sc, va);
        s_end(&sc);
        memset(ix, 0, sizeof(ix));
        ix[0].prog = M;
        if (what == 3U) ix_acct(&ix[0], A, KF_W);
        else {
            ix_acct(&ix[0], BIG, what == 2U ? KF_W : 0U);
            ix_acct(&ix[0], A, KF_W);
            ix_acct(&ix[0], M, 0U);
        }
        ix_script(&ix[0], &sc);
        compile_tx(&t, PAYER, ix, 1U);
        assert(trjitt_sim_transaction(w, &t.tx, NULL, &r) == 0);
        uint32_t want_err = (what == 1U) ? TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED
                          : (what == 4U) ? TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE : TRJITT_SIM_OK;
        if (r.err.kind != want_err) fprintf(stderr, "run %u: err %u, want %u\n", it, r.err.kind, want_err);
        assert(r.err.kind == want_err);
        if (what == 0U || what == 3U) {
            uint64_t want = (what == 3U) ? a_word : rd64(d + off), got = rd64(r.return_data.data);
            if (got != want) fprintf(stderr, "run %u: offset %" PRIu64 " reads %016" PRIx64 ", want %016" PRIx64 "\n", it, off, got, want);
            assert(got == want);
        }
        trjitt_sim_result_clear(&r);
        runs++;
        if (it % 15U == 14U) {
            /* The next slot changes every byte of the account. The old snapshot goes first, so
             * the allocator is free to put the new record where the old one was. */
            for (uint32_t i = 0U; i < BIG_LEN; i++) d[i] ^= 0x5AU;
            TrjittSimAccountUpdate u = { .pubkey = BIG.b, .owner = M.b, .lamports = SOL, .data = d, .data_len = BIG_LEN, .rent_epoch = UINT64_MAX };
            TrjittSimAccountUpdate gone = { .pubkey = BIG.b };
            TrjittSimSnapshot *c = trjitt_sim_snapshot_derive_delta(s, &gone, 1U);
            assert(c && trjitt_sim_snapshot_seal(c) == 0);
            trjitt_sim_snapshot_free(s);
            s = trjitt_sim_snapshot_derive_delta(c, &u, 1U);
            assert(s && trjitt_sim_snapshot_seal(s) == 0);
            trjitt_sim_snapshot_free(c);
            assert(trjitt_sim_worker_bind_snapshot(w, s) == 0);
        }
    }
    printf("  [OK] staged streaks: %u runs over a %u-byte account read what their snapshot holds\n", runs, (unsigned)BIG_LEN);
    trjitt_sim_worker_free(w);
    trjitt_sim_snapshot_free(s);
    free(elf);
    free(d);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    uint32_t rounds = (argc > 1) ? (uint32_t)strtoul(argv[1], NULL, 10) : 4000U;
    PAYER = key_fill(0x11); P = key_fill(0x22); A = key_fill(0x33); B = key_fill(0x44);
    g_elf = build_script_elf(&g_elf_len);
    const char *only = (argc > 2) ? argv[2] : "";   /* messages, windows or pool */
    if (!*only || strcmp(only, "messages") == 0) {
        test_hostile_messages();
        test_beyond_engine();
        test_holes(64U); test_holes(40000U);
        test_patches();
        test_overlay_overflow();
    }
    if (!*only || strcmp(only, "windows") == 0) {
        test_growth_windows(16U);
        test_growth_windows(165U);
        test_growth_windows(40000U);    /* too large to stage: mapped copy-on-write */
    }
    if (!*only || strcmp(only, "streak") == 0) test_staged_streak();
    if (!*only || strcmp(only, "pool") == 0) test_pool(rounds);
    free(g_elf);
    printf("ALL engine limit checks PASSED\n");
    return 0;
}
