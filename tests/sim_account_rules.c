/*
 * tests/sim_account_rules.c
 * Account ownership, lamport and length rules across instructions and CPIs, checked twice:
 * against the outcome each scenario states, and against stock LiteSVM.
 *
 *   sim_account_rules                 stated outcomes only
 *   sim_account_rules --emit <dir>    also write every scenario to <dir>/<name>.scn
 *   sim_account_rules --oracle <dir>  also compare with <dir>/<name>.state, which
 *                                     `STATE_ORACLE_DIR=<dir> litesvm-bench` writes
 */
#include "sim_test_util.h"

#if defined(__GNUC__)
#pragma GCC diagnostic ignored "-Wunused-function"
#endif
#include "../sim/trjitt_sim_crypto.h"   /* SHA-256, for addresses with seeds */

#define SOL 1000000000ULL

typedef struct Scenario {
    const char *name;
    uint32_t    n_accts, n_ixs, n_watch;
    struct { Key key, owner; uint64_t lamports, len; uint8_t fill; } accts[16];
    TIx         ixs[8];
    Key         watch[8];
    /* Stated outcome */
    uint32_t    err_kind, err_ix, err_code;
    struct { int check; Key owner; uint64_t lamports, len; } post[8];
} Scenario;

static Key PAYER, P, Q;      /* fee payer; two program ids running the script program */

static void sc_acct(Scenario *s, Key k, Key owner, uint64_t lamports, uint64_t len, uint8_t fill) {
    s->accts[s->n_accts].key = k;
    s->accts[s->n_accts].owner = owner;
    s->accts[s->n_accts].lamports = lamports;
    s->accts[s->n_accts].len = len;
    s->accts[s->n_accts++].fill = fill;
}
static TIx *sc_ix(Scenario *s, Key prog) {
    TIx *ix = &s->ixs[s->n_ixs++];
    ix->prog = prog;
    return ix;
}
static void sc_expect(Scenario *s, Key k, Key owner, uint64_t lamports, uint64_t len) {
    s->watch[s->n_watch] = k;
    s->post[s->n_watch].check = 1;
    s->post[s->n_watch].owner = owner;
    s->post[s->n_watch].lamports = lamports;
    s->post[s->n_watch++].len = len;
}
static void sc_fail(Scenario *s, uint32_t kind, uint32_t ix, uint32_t code) {
    s->err_kind = kind; s->err_ix = ix; s->err_code = code;
}
static void s_owner(Script *s, uint64_t hdr, Key owner) { s_copy(s, hdr + A_OWNER, owner.b, 32U); }

static void sc_create(Scenario *s, Key k, uint64_t lamports, uint64_t space, Key owner) {
    TIx *ix = sc_ix(s, SYSTEM_ID);
    ix_acct(ix, PAYER, KF_W | KF_S);
    ix_acct(ix, k, KF_W | KF_S);
    ix->data_len = create_account_data(ix->data, lamports, space, owner);
}

static Scenario g_sc[64];
static uint32_t g_n;
static Scenario *sc_new(const char *name) { Scenario *s = &g_sc[g_n++]; s->name = name; return s; }

/* P -> Q -> P over two instructions: the second change restores the snapshot's owner. */
static void sc_owner_round_trip(int then_write) {
    Scenario *s = sc_new(then_write ? "owner_round_trip_then_write" : "owner_round_trip");
    Key x = key_fill(0x71);
    sc_acct(s, x, P, SOL, 16U, 0U);
    const uint64_t lens[1] = { 16U };
    const Key prog[2] = { P, Q }, to[2] = { Q, P };
    for (int i = 0; i < 2; i++) {
        Script sc = { .len = 0U };
        s_owner(&sc, acct_va(lens, 0U), to[i]);
        s_end(&sc);
        TIx *ix = sc_ix(s, prog[i]);
        ix_acct(ix, x, KF_W);
        ix_script(ix, &sc);
    }
    if (then_write) {
        Script sc = { .len = 0U };
        s_store(&sc, acct_va(lens, 0U) + A_DATA, 0x1122334455667788ULL);
        s_end(&sc);
        TIx *ix = sc_ix(s, P);
        ix_acct(ix, x, KF_W);
        ix_script(ix, &sc);
    }
    sc_expect(s, x, P, SOL, 16U);
}

/* A caller moves lamports (or grows an account), lets a CPI see it, and undoes it afterwards. */
static void sc_undone_after_cpi(int lengths) {
    Scenario *s = sc_new(lengths ? "length_undone_after_cpi" : "lamports_undone_after_cpi");
    Key a = key_fill(0x72), b = key_fill(0x73);
    sc_acct(s, a, P, SOL, 8U, 0U);
    sc_acct(s, b, P, SOL, 8U, 0U);
    const uint64_t lens[3] = { 8U, 8U, 0U };
    uint64_t cur[3] = { 8U, 8U, 0U };
    uint64_t ha = acct_va(lens, 0U), hb = acct_va(lens, 1U);
    Script sc = { .len = 0U }, inner = { .len = 0U };
    s_end(&inner);
    if (lengths) {
        s_store(&sc, ha + A_LEN, 24U);
        cur[0] = 24U;
    } else {
        s_add(&sc, ha + A_LAMPORTS, (uint64_t)-5000LL);
        s_add(&sc, hb + A_LAMPORTS, 5000U);
    }
    static const uint8_t slots[2] = { 0U, 1U }, flags[2] = { KF_W, KF_W };
    s_cpi(&sc, 0x300000000ULL, lens, cur, 2U, slots, flags, 2U, inner.b, inner.len);
    if (lengths) {
        s_store(&sc, ha + A_LEN, 8U);
    } else {
        s_add(&sc, ha + A_LAMPORTS, 5000U);
        s_add(&sc, hb + A_LAMPORTS, (uint64_t)-5000LL);
    }
    s_end(&sc);
    TIx *ix = sc_ix(s, P);
    ix_acct(ix, a, KF_W);
    ix_acct(ix, b, KF_W);
    ix_acct(ix, Q, 0U);
    ix_script(ix, &sc);
    sc_expect(s, a, P, SOL, 8U);
    sc_expect(s, b, P, SOL, 8U);
}

/* Create accounts at top level, then let their program write the first and last word. */
static void sc_create_init(const char *name, uint32_t n, uint64_t space, uint64_t lamports) {
    Scenario *s = sc_new(name);
    for (uint32_t i = 0U; i < n; i++) sc_create(s, key_num(0x74, i), lamports, space, P);
    for (uint32_t i = 0U; i < n; i++) {
        const uint64_t lens[1] = { space };
        Script sc = { .len = 0U };
        s_store(&sc, acct_va(lens, 0U) + A_DATA, 0xA5A5A5A5A5A5A500ULL + i);
        s_store(&sc, acct_va(lens, 0U) + A_DATA + ((space - 8U) & ~7ULL), 0x5A5A5A5A5A5A5A00ULL + i);
        s_end(&sc);
        TIx *ix = sc_ix(s, P);
        ix_acct(ix, key_num(0x74, i), KF_W);
        ix_script(ix, &sc);
        sc_expect(s, key_num(0x74, i), P, lamports, space);
    }
}

/* `n` instructions of P, each growing one account by `step` bytes. */
static void sc_grow(const char *name, uint32_t n, uint64_t step, uint32_t err, uint32_t err_ix) {
    Scenario *s = sc_new(name);
    Key a = key_fill(0x75);
    sc_acct(s, a, P, 10U * SOL, 16U, 0x11);
    uint64_t len = 16U;
    for (uint32_t i = 0U; i < n; i++) {
        const uint64_t lens[1] = { len };
        Script sc = { .len = 0U };
        s_store(&sc, acct_va(lens, 0U) + A_LEN, len + step);
        /* The last whole word of the grown data, when it is inside the growth window. */
        if (step <= 10240U) s_store(&sc, acct_va(lens, 0U) + A_DATA + ((len + step - 8U) & ~7ULL), 0xC0DE0000ULL + i);
        s_end(&sc);
        TIx *ix = sc_ix(s, P);
        ix_acct(ix, a, KF_W);
        ix_script(ix, &sc);
        len += step;
    }
    if (err) sc_fail(s, err, err_ix, 0U);
    else     sc_expect(s, a, P, 10U * SOL, len);
}

/* P creates an account of `space` bytes through a System CPI and, if that works, writes to it. */
static void sc_cpi_create(const char *name, uint64_t space, uint32_t err) {
    Scenario *s = sc_new(name);
    Key a = key_fill(0x76);
    const uint64_t lens[3] = { 0U, 0U, 0U };
    static const uint8_t slots[2] = { 0U, 1U }, flags[2] = { KF_W | KF_S, KF_W | KF_S };
    uint8_t d[52];
    Script sc = { .len = 0U };
    (void)create_account_data(d, SOL, space, P);
    s_cpi(&sc, 0x300000000ULL, lens, lens, 2U, slots, flags, 2U, d, 52U);
    s_store(&sc, acct_va(lens, 1U) + A_DATA + 8U, 77U);
    s_end(&sc);
    TIx *ix = sc_ix(s, P);
    ix_acct(ix, PAYER, KF_W | KF_S);
    ix_acct(ix, a, KF_W | KF_S);
    ix_acct(ix, SYSTEM_ID, 0U);
    ix_script(ix, &sc);
    if (err) sc_fail(s, err, 0U, 0U);
    else     sc_expect(s, a, P, SOL, space);
}

/* P grows an account, passes it to itself in a CPI that grows it further, both within one
 * outer instruction: the limit is counted from where the outer frame started. */
static void sc_nested_growth(const char *name, uint64_t outer, uint64_t inner_step, uint32_t err) {
    Scenario *s = sc_new(name);
    Key a = key_fill(0x77);
    sc_acct(s, a, Q, 10U * SOL, 0U, 0U);
    const uint64_t lens[2] = { 0U, 0U }, cur[2] = { outer, 0U }, in_lens[1] = { outer };
    static const uint8_t slots[1] = { 0U }, flags[1] = { KF_W };
    Script in = { .len = 0U }, sc = { .len = 0U };
    s_store(&in, acct_va(in_lens, 0U) + A_LEN, outer + inner_step);
    s_end(&in);
    s_store(&sc, acct_va(lens, 0U) + A_LEN, outer);
    s_cpi(&sc, 0x300000000ULL, lens, cur, 1U, slots, flags, 1U, in.b, in.len);
    s_end(&sc);
    TIx *ix = sc_ix(s, Q);
    ix_acct(ix, a, KF_W);
    ix_acct(ix, Q, 0U);
    ix_script(ix, &sc);
    if (err) sc_fail(s, err, 0U, 0U);
    else     sc_expect(s, a, Q, 10U * SOL, outer + inner_step);
}

/* System instructions 9 (AllocateWithSeed), 10 (AssignWithSeed) and 11 (TransferWithSeed). The
 * account's address comes from `base`, the seed and `owner`; `as_owner` goes into the instruction. */
static Key seeded(Key base, const char *seed, Key owner) {
    SimSha256 h;
    Key k;
    sim_sha256_init(&h);
    sim_sha256_update(&h, base.b, 32U);
    sim_sha256_update(&h, (const uint8_t *)seed, strlen(seed));
    sim_sha256_update(&h, owner.b, 32U);
    sim_sha256_final(&h, k.b);
    return k;
}
static void sc_seeded(Scenario *s, uint32_t op, Key x, Key to, Key base, uint8_t base_flags, const char *seed,
                      uint64_t amount, Key as_owner) {
    TIx *ix = sc_ix(s, SYSTEM_ID);
    uint8_t *d = ix->data;
    const uint64_t n = strlen(seed);
    ix_acct(ix, x, KF_W);
    ix_acct(ix, base, base_flags);
    if (op == 11U) ix_acct(ix, to, KF_W);
    wr32(d, op);
    d += 4;
    if (op == 11U) { wr64(d, amount); d += 8; } else { memcpy(d, base.b, 32U); d += 32; }
    wr64(d, n);
    memcpy(d + 8, seed, n);
    d += 8U + n;
    if (op == 9U) { wr64(d, amount); d += 8; }
    memcpy(d, as_owner.b, 32U);
    ix->data_len = (uint32_t)(d + 32 - ix->data);
}
static void seeded_scenarios(void) {
    const Key base = key_fill(0x81), to = key_fill(0x82), none = { { 0 } };
    static const char LONG_SEED[] = "a seed of thirty-three characters";
    static const struct {
        const char *name, *seed;
        uint32_t op;
        int owner;                      /* of the account now: 0 System, 1 P, 2 Q */
        uint64_t len, amount;
        uint8_t base_flags;
        int other_seed;                 /* the instruction names another seed than the address */
        uint32_t err, code;
    } K[] = {
        { "transfer_with_seed", "vault", 11U, 0, 0U, SOL / 4U, KF_S, 0, 0U, 0U },
        { "transfer_with_seed_unsigned", "vault", 11U, 0, 0U, SOL / 4U, 0U, 0, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U },
        { "transfer_with_seed_other_seed", "vault", 11U, 0, 0U, SOL / 4U, KF_S, 1, TRJITT_SIM_IX_ERR_CUSTOM, 5U },
        { "transfer_with_seed_too_much", "vault", 11U, 0, 0U, SOL + 1U, KF_S, 0, TRJITT_SIM_IX_ERR_CUSTOM, 1U },
        { "transfer_with_seed_has_data", "vault", 11U, 0, 8U, SOL / 4U, KF_S, 0, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U },
        { "allocate_with_seed", "", 9U, 0, 0U, 200U, KF_S, 0, 0U, 0U },
        { "allocate_with_seed_unsigned", "x", 9U, 0, 0U, 200U, 0U, 0, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U },
        { "allocate_with_seed_other_seed", "x", 9U, 0, 0U, 200U, KF_S, 1, TRJITT_SIM_IX_ERR_CUSTOM, 5U },
        { "allocate_with_seed_in_use", "x", 9U, 0, 8U, 200U, KF_S, 0, TRJITT_SIM_IX_ERR_CUSTOM, 0U },
        { "allocate_with_seed_foreign", "x", 9U, 2, 0U, 200U, KF_S, 0, TRJITT_SIM_IX_ERR_CUSTOM, 0U },
        { "allocate_with_seed_past_10MiB", "x", 9U, 0, 0U, (10U << 20) + 1U, KF_S, 0, TRJITT_SIM_IX_ERR_CUSTOM, 3U },
        { "assign_with_seed", "thirty-two characters, the limit", 10U, 0, 0U, 0U, KF_S, 0, 0U, 0U },
        { "assign_with_seed_unsigned", "x", 10U, 0, 0U, 0U, 0U, 0, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U },
        { "assign_with_seed_already_unsigned", "x", 10U, 1, 8U, 0U, 0U, 0, 0U, 0U },
        { "assign_with_seed_foreign", "x", 10U, 2, 0U, 0U, KF_S, 0, TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID, 0U },
        { "assign_with_seed_too_long", LONG_SEED, 10U, 0, 0U, 0U, KF_S, 0, TRJITT_SIM_IX_ERR_CUSTOM, 0U },
    };
    for (uint32_t i = 0U; i < sizeof(K) / sizeof(K[0]); i++) {
        Scenario *s = sc_new(K[i].name);
        const Key x = seeded(base, K[i].seed, P), now[3] = { SYSTEM_ID, P, Q };
        sc_acct(s, x, now[K[i].owner], SOL, K[i].len, 0U);
        sc_acct(s, base, SYSTEM_ID, SOL, 0U, 0U);
        if (K[i].op == 11U) sc_acct(s, to, SYSTEM_ID, SOL, 0U, 0U);
        sc_seeded(s, K[i].op, x, K[i].op == 11U ? to : none, base, K[i].base_flags,
                  K[i].other_seed ? "another" : K[i].seed, K[i].amount, P);
        if (K[i].err) { sc_fail(s, K[i].err, 0U, K[i].code); continue; }
        if (K[i].op == 11U) {
            sc_expect(s, x, SYSTEM_ID, SOL - K[i].amount, 0U);
            sc_expect(s, to, SYSTEM_ID, SOL + K[i].amount, 0U);
        } else {
            sc_expect(s, x, P, SOL, K[i].op == 9U ? K[i].amount : K[i].len);
        }
    }

    /* AdvanceNonceAccount where it must fail; captured transactions cover where it succeeds. */
    static const uint8_t RBH[32] = { 0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x56, 0x8e, 0xe0, 0x8a, 0x84, 0x5f, 0x73, 0xd2, 0x97, 0x88,
                                     0xcf, 0x03, 0x5c, 0x31, 0x45, 0xb2, 0x1a, 0xb3, 0x44, 0xd8, 0x06, 0x2e, 0xa9, 0x40, 0x00, 0x00 };
    for (int k = 0; k < 3; k++) {
        static const char *const NAME[3] = { "nonce_wrong_sysvar", "nonce_not_a_nonce", "nonce_uninitialized" };
        Scenario *s = sc_new(NAME[k]);
        const Key x = key_fill(0x83);
        Key sysvar;
        memcpy(sysvar.b, RBH, 32U);
        sc_acct(s, x, SYSTEM_ID, SOL, 80U, k == 1 ? 9U : 0U);
        TIx *ix = sc_ix(s, SYSTEM_ID);
        ix_acct(ix, x, KF_W);
        ix_acct(ix, k == 0 ? to : sysvar, 0U);
        ix_acct(ix, PAYER, KF_W | KF_S);
        if (k == 0) sc_acct(s, to, SYSTEM_ID, SOL, 0U, 0U);
        wr32(ix->data, 4U);
        ix->data_len = 4U;
        sc_fail(s, k == 0 ? TRJITT_SIM_IX_ERR_INVALID_ARGUMENT : TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA, 0U, 0U);
    }

    /* What a program's return value is called */
    static const struct { const char *name; uint64_t r0; uint32_t kind, code; } R[] = {
        { "returns_custom_7", 7U, TRJITT_SIM_IX_ERR_CUSTOM, 7U },
        { "returns_custom_zero", 1ULL << 32, TRJITT_SIM_IX_ERR_CUSTOM, 0U },
        { "returns_invalid_argument", 2ULL << 32, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U },
        { "returns_uninitialized", 10ULL << 32, TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT, 0U },
        { "returns_illegal_owner", 18ULL << 32, TRJITT_SIM_IX_ERR_ILLEGAL_OWNER, 0U },
        { "returns_incorrect_authority", 26ULL << 32, TRJITT_SIM_IX_ERR_INCORRECT_AUTHORITY, 0U },
        { "returns_unknown_builtin", 27ULL << 32, TRJITT_SIM_IX_ERR_INVALID_ERROR, 0U },
        { "returns_both_halves", (2ULL << 32) + 1U, TRJITT_SIM_IX_ERR_INVALID_ERROR, 0U },
    };
    for (uint32_t i = 0U; i < sizeof(R) / sizeof(R[0]); i++) {
        Scenario *s = sc_new(R[i].name);
        Script x = { .len = 0U };
        s_exit(&x, R[i].r0);
        ix_script(sc_ix(s, P), &x);
        sc_fail(s, R[i].kind, 0U, R[i].code);
    }
}

static void build_scenarios(void) {
    seeded_scenarios();
    sc_owner_round_trip(0);
    sc_owner_round_trip(1);
    sc_undone_after_cpi(0);
    sc_undone_after_cpi(1);
    sc_create_init("create_init_2x10000", 2U, 10000U, SOL);
    sc_create_init("create_init_2x6144", 2U, 6144U, SOL);
    sc_create_init("create_init_100k", 1U, 100000U, 10U * SOL);
    sc_create_init("create_init_10MiB", 1U, 10U << 20, 100U * SOL);
    sc_grow("grow_10240", 1U, 10240U, 0U, 0U);
    sc_grow("grow_10240_in_each_of_3", 3U, 10240U, 0U, 0U);
    sc_grow("grow_10241", 1U, 10241U, TRJITT_SIM_IX_ERR_INVALID_REALLOC, 0U);
    sc_cpi_create("cpi_create_10240", 10240U, 0U);
    sc_cpi_create("cpi_create_10241", 10241U, TRJITT_SIM_IX_ERR_INVALID_REALLOC);
    sc_nested_growth("nested_growth_10240", 6000U, 4240U, 0U);
    sc_nested_growth("nested_growth_10241", 6000U, 4241U, TRJITT_SIM_IX_ERR_INVALID_REALLOC);

    Scenario *s = sc_new("create_past_10MiB");
    sc_create(s, key_fill(0x78), 100U * SOL, (10U << 20) + 1U, P);
    sc_fail(s, TRJITT_SIM_IX_ERR_CUSTOM, 0U, 3U);

    s = sc_new("create_3x10MiB");      /* 20 MiB of growth is allowed, the next byte is not */
    for (uint32_t i = 0U; i < 3U; i++) sc_create(s, key_num(0x79, i), 100U * SOL, 10U << 20, P);
    sc_fail(s, TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED, 2U, 0U);

    s = sc_new("create_over_funded_account");
    sc_acct(s, key_fill(0x7A), SYSTEM_ID, SOL, 0U, 0U);
    sc_create(s, key_fill(0x7A), SOL, 64U, P);
    sc_fail(s, TRJITT_SIM_IX_ERR_CUSTOM, 0U, 0U);

    /* What a shrink gives up is gone: growing back finds zeros. */
    s = sc_new("shrink_then_regrow_reads_zeros");
    {
        Key a = key_fill(0x7B);
        sc_acct(s, a, P, 10U * SOL, 256U, 0xEE);
        const uint64_t l0[1] = { 256U }, l1[1] = { 16U };
        Script x = { .len = 0U }, y = { .len = 0U };
        s_store(&x, acct_va(l0, 0U) + A_LEN, 16U);
        s_end(&x);
        s_store(&y, acct_va(l1, 0U) + A_LEN, 256U);
        s_end(&y);
        TIx *ix = sc_ix(s, P); ix_acct(ix, a, KF_W); ix_script(ix, &x);
        ix = sc_ix(s, P);      ix_acct(ix, a, KF_W); ix_script(ix, &y);
        sc_expect(s, a, P, 10U * SOL, 256U);
    }

    s = sc_new("foreign_owner_change");
    {
        Key a = key_fill(0x7C);
        sc_acct(s, a, Q, SOL, 16U, 0U);
        const uint64_t lens[1] = { 16U };
        Script x = { .len = 0U };
        s_owner(&x, acct_va(lens, 0U), P);
        s_end(&x);
        TIx *ix = sc_ix(s, P); ix_acct(ix, a, KF_W); ix_script(ix, &x);
        sc_fail(s, TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID, 0U, 0U);
    }

    s = sc_new("lamports_from_nowhere");
    {
        Key a = key_fill(0x7D);
        sc_acct(s, a, P, SOL, 16U, 0U);
        const uint64_t lens[1] = { 16U };
        Script x = { .len = 0U };
        s_add(&x, acct_va(lens, 0U) + A_LAMPORTS, 1U);
        s_end(&x);
        TIx *ix = sc_ix(s, P); ix_acct(ix, a, KF_W); ix_script(ix, &x);
        sc_fail(s, TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION, 0U, 0U);
    }
}

/* ---- scenario files and LiteSVM's answers ---- */

static void put_hex(FILE *f, const uint8_t *b, size_t n) {
    if (n == 0U) fputc('-', f);
    for (size_t i = 0U; i < n; i++) fprintf(f, "%02x", b[i]);
}

static void emit_scenario(const char *dir, const Scenario *s) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.scn", dir, s->name);
    FILE *f = fopen(path, "w");
    assert(f != NULL);
    fprintf(f, "payer "); put_hex(f, PAYER.b, 32U); fprintf(f, "\n");
    fprintf(f, "prog ");  put_hex(f, P.b, 32U);     fprintf(f, "\n");
    fprintf(f, "prog ");  put_hex(f, Q.b, 32U);     fprintf(f, "\n");
    for (uint32_t i = 0U; i < s->n_accts; i++) {
        fprintf(f, "acct "); put_hex(f, s->accts[i].key.b, 32U);
        fprintf(f, " ");     put_hex(f, s->accts[i].owner.b, 32U);
        fprintf(f, " %" PRIu64 " %" PRIu64 " %u\n", s->accts[i].lamports, s->accts[i].len, s->accts[i].fill);
    }
    for (uint32_t i = 0U; i < s->n_ixs; i++) {
        fprintf(f, "ix "); put_hex(f, s->ixs[i].prog.b, 32U);
        fprintf(f, " ");   put_hex(f, s->ixs[i].data, s->ixs[i].data_len);
        for (uint32_t a = 0U; a < s->ixs[i].n; a++) {
            fprintf(f, " "); put_hex(f, s->ixs[i].keys[a].b, 32U);
            fprintf(f, ":%u", s->ixs[i].flags[a]);
        }
        fprintf(f, "\n");
    }
    for (uint32_t i = 0U; i < s->n_watch; i++) {
        fprintf(f, "watch "); put_hex(f, s->watch[i].b, 32U); fprintf(f, "\n");
    }
    fclose(f);
}

static uint64_t fnv1a(const uint8_t *p, uint64_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint64_t i = 0U; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ULL;
    return h;
}

/* The same lines `litesvm-bench` writes for a scenario. */
static size_t state_text(const TrjittSimSnapshot *snap, const TrjittSimResult *r, char *out, size_t cap) {
    static char json[1 << 16];
    unsigned ix = 0U, code = 0U;
    char name[96];
    size_t n = 0U;
    TrjittSimResult *lite = (TrjittSimResult *)malloc(sizeof(*lite));
    memcpy(lite, r, sizeof(*lite));
    lite->post_account_count = 0U;      /* `err` is all that is wanted of the JSON */
    lite->log_count = 0U;
    (void)trjitt_sim_format_rpc_json(snap, lite, json, sizeof(json));
    free(lite);
    const char *e = strstr(json, "\"err\":") + 6;
    if (strncmp(e, "null", 4U) == 0) n += (size_t)snprintf(out + n, cap - n, "err ok\n");
    else if (sscanf(e, "{\"InstructionError\":[%u,{\"Custom\":%u}]}", &ix, &code) == 2)
        n += (size_t)snprintf(out + n, cap - n, "err InstructionError(%u, Custom(%u))\n", ix, code);
    else if (sscanf(e, "{\"InstructionError\":[%u,\"%95[A-Za-z]\"]}", &ix, name) == 2)
        n += (size_t)snprintf(out + n, cap - n, "err InstructionError(%u, %s)\n", ix, name);
    else n += (size_t)snprintf(out + n, cap - n, "err ?\n");
    n += (size_t)snprintf(out + n, cap - n, "cu %" PRIu64 "\n", r->units_consumed);
    for (uint32_t i = 0U; r->err.kind == TRJITT_SIM_OK && i < r->post_account_count; i++) {
        const TrjittSimAccountPost *pa = &r->post_accounts[i];
        char owner[65];
        for (uint32_t k = 0U; k < 32U; k++) snprintf(owner + 2U * k, 3U, "%02x", pa->owner[k]);
        n += (size_t)snprintf(out + n, cap - n, "acct %u %s %" PRIu64 " %" PRIu64 " %016" PRIx64 "\n",
                              i, owner, pa->lamports, pa->data_len, fnv1a(pa->data, pa->data_len));
    }
    return n;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const char *emit = NULL, *oracle = NULL;
    for (int i = 1; i + 1 < argc; i += 2) {
        if (strcmp(argv[i], "--emit") == 0)   emit   = argv[i + 1];
        if (strcmp(argv[i], "--oracle") == 0) oracle = argv[i + 1];
    }
    PAYER = key_fill(0x51); P = key_fill(0x52); Q = key_fill(0x53);
    build_scenarios();
    size_t elf_len = 0U;
    uint8_t *elf = build_script_elf(&elf_len);
    if (emit) {
        char path[1024];
        snprintf(path, sizeof(path), "%s/script.so", emit);
        FILE *f = fopen(path, "wb");
        assert(f != NULL && fwrite(elf, 1U, elf_len, f) == elf_len);
        fclose(f);
        for (uint32_t i = 0U; i < g_n; i++) emit_scenario(emit, &g_sc[i]);
        printf("wrote %u scenarios to %s\n", g_n, emit);
        return 0;
    }

    TrjittSimProgramStore *store = trjitt_sim_program_store_new();
    uint32_t bad = 0U, compared = 0U;
    static TrjittSimResult res;
    static TTx t;
    for (uint32_t i = 0U; i < g_n; i++) {
        const Scenario *s = &g_sc[i];
        TrjittSimSnapshot *snap = trjitt_sim_snapshot_new_in_store(store, 1000U, 1150U);
        assert(trjitt_sim_snapshot_add_program(snap, P.b, elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
        assert(trjitt_sim_snapshot_add_program(snap, Q.b, elf, elf_len, LEAN_SVM_MODE_QUICK) == 0);
        add_acct(snap, PAYER, SYSTEM_ID, 1000000U * SOL, NULL, 0U);
        for (uint32_t a = 0U; a < s->n_accts; a++) {
            uint8_t *d = (uint8_t *)malloc(s->accts[a].len + 1U);
            memset(d, s->accts[a].fill, s->accts[a].len);
            add_acct(snap, s->accts[a].key, s->accts[a].owner, s->accts[a].lamports, d, s->accts[a].len);
            free(d);
        }
        assert(trjitt_sim_snapshot_seal(snap) == 0);
        TrjittSimWorker *w = trjitt_sim_worker_new(snap);
        compile_tx(&t, PAYER, s->ixs, s->n_ixs);
        TrjittSimOptions o;
        memset(&o, 0, sizeof(o));
        o.collect_logs = 1U;
        o.default_cu_limit = 1400000U;
        o.requested_accounts = (const uint8_t (*)[32])s->watch;
        o.requested_accounts_len = s->n_watch;
        assert(trjitt_sim_transaction(w, &t.tx, &o, &res) == 0);

        int ok = (res.err.kind == s->err_kind && (s->err_kind == TRJITT_SIM_OK ||
                  (res.err.ix_index == s->err_ix && res.err.custom_code == s->err_code)));
        for (uint32_t k = 0U; ok && s->err_kind == TRJITT_SIM_OK && k < s->n_watch; k++) {
            const TrjittSimAccountPost *pa = &res.post_accounts[k];
            ok = pa->exists && memcmp(pa->owner, s->post[k].owner.b, 32U) == 0 &&
                 pa->lamports == s->post[k].lamports && pa->data_len == s->post[k].len;
        }
        static char got[1 << 14], want[1 << 14];
        size_t gn = state_text(snap, &res, got, sizeof(got));
        uint32_t differs = !ok;
        if (!ok) {
            printf("  [FAIL] %s: not the stated outcome\n%s", s->name, got);
            for (uint32_t k = 0U; k < res.log_count; k++) printf("      %s\n", res.logs[k]);
        }
        if (oracle) {
            char path[1024];
            snprintf(path, sizeof(path), "%s/%s.state", oracle, s->name);
            FILE *f = fopen(path, "r");
            assert(f != NULL);
            size_t wn = fread(want, 1U, sizeof(want) - 1U, f);
            fclose(f);
            want[wn] = '\0';
            compared++;
            if (wn != gn || memcmp(want, got, gn) != 0) {
                printf("  [FAIL] %s\n    litesvm:\n%s    engine:\n%s", s->name, want, got);
                for (uint32_t k = 0U; k < res.log_count; k++) printf("      %s\n", res.logs[k]);
                differs = 1U;
            }
        }
        bad += differs;
        trjitt_sim_result_clear(&res);
        trjitt_sim_worker_free(w);
        trjitt_sim_snapshot_free(snap);
    }
    TrjittSimProgramStoreStats st;
    trjitt_sim_program_store_stats(store, &st);
    assert(st.compiles == 1U);
    trjitt_sim_program_store_free(store);
    free(elf);
    if (bad) {
        printf("%u of %u scenarios differ\n", bad, g_n);
        return 1;
    }
    printf("  [OK] account rules: %u scenarios as stated, %u equal to LiteSVM in err, units and post-state\n", g_n, compared);
    return 0;
}
