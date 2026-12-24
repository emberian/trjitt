/*
 * tests/pool_fission_synthetic.c
 * Split execution of programs written to ask of a transaction's own accounts what real swaps
 * rarely do: which of its addresses another account's data names, how two addresses are ordered,
 * where a derived address that is no account falls against a shared word, what a hash of an
 * address is. Each scenario is one instruction sent by N users with accounts of their own, whose
 * contents relate in different ways; the batch is compared with executing it in order.
 *
 *   pool_fission_synthetic [N] [SEED]
 */
#define now_ns util_now_ns
#include "sim_test_util.h"
#undef now_ns
#include "../sim/pool_fission.h"
#include "lean_svm_jit.h"

static uint64_t rs;
static uint64_t rnd(void) {
    uint64_t z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static Key rnd_key(void) { Key k; for (int i = 0; i < 4; i++) wr64(k.b + 8 * i, rnd()); return k; }

/* ---- a program ---- */
typedef struct Asm { uint8_t b[4096]; uint32_t n; } Asm;
static void op(Asm *a, uint8_t o, uint8_t d, uint8_t s, int16_t off, int32_t imm) {
    const uint8_t i[8] = { I(o, d, s, off, imm) };
    assert(a->n + 8U <= sizeof(a->b));
    memcpy(a->b + a->n, i, 8U);
    a->n += 8U;
}
static void li(Asm *a, uint8_t d, uint64_t v) {     /* an address: 32 bits above, 31 below */
    op(a, 0xb7, d, 0, 0, (int32_t)(v >> 32)); op(a, 0x67, d, 0, 0, 32); op(a, 0x07, d, 0, 0, (int32_t)(v & 0x7FFFFFFFULL));
}
static void addr10(Asm *a, uint8_t d, int32_t off) { op(a, 0xbf, d, 10, 0, 0); op(a, 0x07, d, 0, 0, off); }
static void add_mem(Asm *a, uint8_t base, int16_t off, uint8_t src) { op(a, 0x79, 5, base, off, 0); op(a, 0x0f, 5, src, 0, 0); op(a, 0x7b, base, 5, off, 0); }
#define SYS(a, h) op(a, 0x85, 0, 0, 0, (int32_t)(h))
#define MEMCMP 0x5fdcde31U
#define TRY_FIND 0x48504a38U
#define CREATE 0x9377323cU
#define SHA256 0x11f49d86U
#define LOG 0x207559bdU

/* accounts: user (signer), state (256 bytes, ours), pool (128 bytes, ours, shared). `hash`: also
 * keep a hash of the user's address, which no path can follow. */
static const uint64_t LENS[3] = { 0ULL, 256ULL, 128ULL };
static void build_orders(Asm *a, int hash) {
    const uint64_t user = acct_va(LENS, 0U), state = acct_va(LENS, 1U) + A_DATA, pool = acct_va(LENS, 2U) + A_DATA;
    const uint64_t prog = pool + 128ULL + 10240ULL + 8ULL + 8ULL;       /* no instruction data: its length, then the program's address */
    memset(a, 0, sizeof(*a));
    li(a, 6, state); li(a, 7, pool); li(a, 8, user + 8ULL);
    op(a, 0x79, 9, 6, 0, 0);                                            /* r9 = amount */
    /* 1. is the address the state names the user's; if not, which is lower */
    op(a, 0xbf, 1, 6, 0, 0); op(a, 0x07, 1, 0, 0, 8); op(a, 0xbf, 2, 8, 0, 0); op(a, 0xb7, 3, 0, 0, 32); addr10(a, 4, -8); SYS(a, MEMCMP);
    op(a, 0x61, 1, 10, -8, 0); op(a, 0x67, 1, 0, 0, 32); op(a, 0xc7, 1, 0, 0, 32);
    op(a, 0x55, 1, 0, 4, 0);                                            /* jne r1, 0 */
    add_mem(a, 7, 0, 9); op(a, 0x05, 0, 0, 8, 0);
    op(a, 0x65, 1, 0, 4, 0);                                            /* jsgt r1, 0 */
    add_mem(a, 7, 8, 9); op(a, 0x05, 0, 0, 3, 0);
    add_mem(a, 7, 16, 9);
    /* 2. a comparison that ends inside a word, its result kept */
    op(a, 0xbf, 1, 6, 0, 0); op(a, 0x07, 1, 0, 0, 48); op(a, 0xbf, 2, 8, 0, 0); op(a, 0xb7, 3, 0, 0, 20); op(a, 0xbf, 4, 6, 0, 0); op(a, 0x07, 4, 0, 0, 124); SYS(a, MEMCMP);
    /* 3. an address derived from the user's and the amount: no account of anybody */
    op(a, 0x7b, 10, 8, -80, 0); op(a, 0xb7, 1, 0, 0, 32); op(a, 0x7b, 10, 1, -72, 0);
    op(a, 0x7b, 10, 6, -64, 0); op(a, 0xb7, 1, 0, 0, 8); op(a, 0x7b, 10, 1, -56, 0);
    addr10(a, 1, -80); op(a, 0xb7, 2, 0, 0, 2); li(a, 3, prog); op(a, 0xbf, 4, 6, 0, 0); op(a, 0x07, 4, 0, 0, 88); op(a, 0xbf, 5, 6, 0, 0); op(a, 0x07, 5, 0, 0, 120); SYS(a, TRY_FIND);
    op(a, 0x15, 0, 0, 2, 0); op(a, 0xb7, 0, 0, 0, 5); op(a, 0x95, 0, 0, 0, 0);
    op(a, 0x71, 4, 6, 120, 0); add_mem(a, 7, 24, 4);                    /* pool[24] += bump */
    /* 4. where it falls against a word every transaction rewrites */
    op(a, 0x79, 3, 6, 88, 0); op(a, 0x79, 2, 7, 40, 0);
    op(a, 0x2d, 2, 3, 4, 0);                                            /* jgt r2, r3 */
    op(a, 0xb7, 4, 0, 0, 1); add_mem(a, 7, 32, 4);
    op(a, 0x7b, 7, 3, 40, 0);
    /* 5. the same address again, from its bump */
    op(a, 0xbf, 1, 6, 0, 0); op(a, 0x07, 1, 0, 0, 120); op(a, 0x7b, 10, 1, -48, 0); op(a, 0xb7, 1, 0, 0, 1); op(a, 0x7b, 10, 1, -40, 0);
    addr10(a, 1, -80); op(a, 0xb7, 2, 0, 0, 3); li(a, 3, prog); addr10(a, 4, -120); SYS(a, CREATE);
    op(a, 0x79, 1, 10, -120, 0); op(a, 0x79, 2, 6, 88, 0);
    op(a, 0x1d, 1, 2, 2, 0); op(a, 0xb7, 0, 0, 0, 9); op(a, 0x95, 0, 0, 0, 0);
    if (hash) {
        op(a, 0x7b, 10, 8, -80, 0); op(a, 0xb7, 1, 0, 0, 32); op(a, 0x7b, 10, 1, -72, 0);
        addr10(a, 1, -80); op(a, 0xb7, 2, 0, 0, 1); op(a, 0xbf, 3, 6, 0, 0); op(a, 0x07, 3, 0, 0, 136); SYS(a, SHA256);
    }
    /* 6. too much at once undoes it all */
    op(a, 0x79, 1, 6, 40, 0); op(a, 0x3d, 1, 9, 2, 0);                  /* jge limit, amount */
    op(a, 0xb7, 0, 0, 0, 7); op(a, 0x95, 0, 0, 0, 0);
    op(a, 0xb7, 0, 0, 0, 0); op(a, 0x95, 0, 0, 0, 0);
}

/* ---- comparing a batch with its execution in order ---- */
typedef struct Rec { Key key, owner; uint64_t lamports, len; uint8_t *data; } Rec;
typedef struct Book { Rec *r; size_t n, cap; } Book;
static Rec *book(Book *b, const uint8_t key[32], int add) {
    uint64_t h; memcpy(&h, key + 8, 8U); h *= 0x9E3779B97F4A7C15ULL;
    for (size_t s = (size_t)(h >> 30) & (b->cap - 1U);; s = (s + 1U) & (b->cap - 1U)) {
        if (!b->r[s].data) {
            if (!add) return NULL;
            memcpy(b->r[s].key.b, key, 32U); b->r[s].data = (uint8_t *)calloc(1U, 1U); b->n++;
            return &b->r[s];
        }
        if (memcmp(b->r[s].key.b, key, 32U) == 0) return &b->r[s];
    }
}
static void put(Book *b, const uint8_t *key, const uint8_t *owner, uint64_t lamports, const uint8_t *data, uint64_t len) {
    Rec *r = book(b, key, 1);
    if (!lamports) len = 0ULL;
    r->lamports = lamports; r->len = len;
    if (owner && lamports) memcpy(r->owner.b, owner, 32U); else memset(r->owner.b, 0, 32U);
    r->data = (uint8_t *)realloc(r->data, len + 1U);
    if (len) memcpy(r->data, data, len);
}
static Book book_new(size_t n) { Book b = { NULL, 0U, 1024U }; while (b.cap < n * 4U) b.cap *= 2U; b.r = (Rec *)calloc(b.cap, sizeof(Rec)); return b; }
static void book_free(Book *b) { for (size_t k = 0U; k < b->cap; k++) free(b->r[k].data); free(b->r); }

static uint64_t settled;       /* transactions the last batch decided in Phase 1 */
static size_t compare(const char *name, const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n, uint32_t threads, uint32_t native, uint32_t min_members) {
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U; o.default_cu_limit = 400000U;
    Book seq = book_new(n), fis = book_new(n);
    TrjittSimErr *err = (TrjittSimErr *)calloc(n, sizeof(*err));
    uint64_t *units = (uint64_t *)calloc(n, 8U);
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    static TrjittSimResult res;
    size_t ok = 0U, bad = 0U, kinds = 0U;
    struct { TrjittSimErr e; size_t n; } hist[16];
    for (size_t i = 0U; i < n; i++) {
        TrjittSimAccountUpdate st[64];
        uint8_t req[64][32];
        uint32_t ns = 0U, nr = 0U;
        for (uint32_t a = 0U; a < txs[i].static_accounts_len; a++) {
            const Rec *r = book(&seq, txs[i].static_accounts[a], 0);
            memcpy(req[nr++], txs[i].static_accounts[a], 32U);
            if (r) st[ns++] = (TrjittSimAccountUpdate){ .pubkey = r->key.b, .owner = r->owner.b, .lamports = r->lamports, .data = r->data, .data_len = r->len, .rent_epoch = UINT64_MAX };
        }
        TrjittSimOptions oi = o;
        oi.requested_accounts = (const uint8_t (*)[32])req; oi.requested_accounts_len = nr;
        assert(trjitt_sim_transaction_with_state(w, &txs[i], &oi, st, ns, &res) == 0);
        err[i] = res.err; units[i] = res.units_consumed;
        ok += (res.err.kind == TRJITT_SIM_OK);
        size_t k = 0U;
        while (k < kinds && memcmp(&hist[k].e, &res.err, sizeof(res.err)) != 0) k++;
        if (k == kinds && kinds < 16U) { hist[kinds].e = res.err; hist[kinds++].n = 0U; }
        if (k < 16U) hist[k].n++;
        const uint32_t sg = txs[i].num_required_signatures;
        for (uint32_t a = 0U; a < res.post_account_count; a++) {
            const int wr = a < sg - txs[i].num_readonly_signed || (a >= sg && a < (uint32_t)txs[i].static_accounts_len - txs[i].num_readonly_unsigned);
            const TrjittSimAccountPost *p = &res.post_accounts[a];
            if (wr) put(&seq, p->pubkey, p->owner, p->exists ? p->lamports : 0ULL, p->data, p->data_len);
        }
        trjitt_sim_result_clear(&res);
    }
    trjitt_sim_worker_free(w);
    TrjittFissionOptions fo;
    memset(&fo, 0, sizeof(fo));
    fo.threads = threads; fo.max_paths = 32U; fo.native = native; fo.min_members = min_members; fo.sim = o;
    TrjittFissionBatch *b = trjitt_fission_new(snap, txs, n, &fo);
    assert(b && trjitt_fission_extract(b) == 0);
    int rc = 1;
    for (int r = 0; r < 8 && rc == 1; r++) { assert(trjitt_fission_reduce(b) == 0); rc = trjitt_fission_post(b); }
    assert(rc == 0);
    const TrjittFissionTxResult *fr = trjitt_fission_results(b);
    TrjittFissionStats s;
    trjitt_fission_stats(b, &s);
    for (size_t i = 0U; i < n; i++) {
        const int same = memcmp(&fr[i].err, &err[i], sizeof(err[i])) == 0 && fr[i].units_consumed == units[i];
        if (!same && bad++ < 4U) printf("    transaction %zu (how %u, path %u): error %u/%u/%u, %" PRIu64 " units; in order %u/%u/%u, %" PRIu64 "\n", i, fr[i].how, fr[i].path,
                                        fr[i].err.kind, fr[i].err.ix_index, fr[i].err.custom_code, fr[i].units_consumed, err[i].kind, err[i].ix_index, err[i].custom_code, units[i]);
    }
    const TrjittSimAccountUpdate *ch = NULL;
    const size_t nc = trjitt_fission_changed_accounts(b, &ch);
    for (size_t k = 0U; k < nc; k++) put(&fis, ch[k].pubkey, ch[k].owner, ch[k].lamports, ch[k].data, ch[k].data_len);
    size_t bad_acct = 0U;
    for (size_t k = 0U; k < seq.cap; k++) {
        const Rec *x = &seq.r[k];
        if (!x->data) continue;
        const Rec *y = book(&fis, x->key.b, 0);
        const int same = y && x->lamports == y->lamports && x->len == y->len && memcmp(x->owner.b, y->owner.b, 32U) == 0 && memcmp(x->data, y->data, x->len) == 0;
        if (!same && bad_acct++ < 4U) {
            size_t at = 0U;
            while (y && at < x->len && at < y->len && x->data[at] == y->data[at]) at++;
            printf("    account %02x%02x..: first difference at byte %zu of %" PRIu64 "\n", x->key.b[0], x->key.b[1], at, x->len);
        }
    }
    bad += bad_acct + (s.native_mismatches != 0ULL);
    settled = s.n_settled;
    printf("%-34s %zu transactions, %zu succeed, %zu outcomes; %" PRIu64 " families, %" PRIu64 " sliced, %" PRIu64 " on a recorded path, %" PRIu64 " settled ahead, %" PRIu64 " in full; %zu differ\n",
           name, n, ok, kinds, s.n_families, s.n_slices, s.n_path0 + s.n_alt + s.n_noop, s.n_settled, s.n_fallback, bad);
    trjitt_fission_free(b);
    book_free(&seq); book_free(&fis);
    free(err); free(units);
    return bad;
}

/* One user in five differs from the common case, each in another way. */
static uint32_t odd(uint32_t ways) { return (rnd() % 5ULL) ? 0U : 1U + (uint32_t)(rnd() % ways); }

static size_t scenario_orders(size_t n, int hash, uint32_t threads, uint32_t native) {
    const Key prog = key_fill(0x71), pool = rnd_key(), payer = rnd_key();
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    Asm a;
    build_orders(&a, hash);
    size_t len;
    uint8_t *elf = build_v3_elf(a.b, a.n, &len);
    assert(trjitt_sim_snapshot_add_program(snap, prog.b, elf, len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t pd[128] = { 0 };
    wr64(pd + 40, 1ULL << 62);
    add_acct(snap, pool, prog, 5000000ULL, pd, sizeof(pd));
    add_acct(snap, payer, SYSTEM_ID, 1000000000000ULL, NULL, 0U);
    TTx *t = (TTx *)calloc(n, sizeof(TTx));
    TrjittSimTx *txs = (TrjittSimTx *)calloc(n, sizeof(*txs));
    static TIx ix;
    for (size_t i = 0U; i < n; i++) {
        const Key user = rnd_key(), state = rnd_key();
        uint8_t d[256];
        for (uint32_t k = 0U; k < sizeof(d); k += 8U) wr64(d + k, 0ULL);
        wr64(d, rnd() % 1000000ULL);
        memcpy(d + 8, user.b, 32U);
        switch (odd(5U)) {
            case 1U: memcpy(d + 8, state.b, 32U); break;
            case 2U: memcpy(d + 8, pool.b, 32U); break;
            case 3U: memcpy(d + 8, rnd_key().b, 32U); break;
            case 4U: d[8U + rnd() % 32ULL] ^= (uint8_t)(1U + rnd() % 255ULL); break;
            case 5U: d[39] ^= 0x80U; break;
            default: break;
        }
        wr64(d + 40, (rnd() % 16ULL) ? 1000000ULL : 500000ULL);
        memcpy(d + 48, user.b, 32U);
        d[48U + rnd() % 32ULL] ^= (uint8_t)(rnd() % 3ULL);
        add_acct(snap, user, SYSTEM_ID, 1000000ULL + rnd() % 1000ULL, NULL, 0U);
        add_acct(snap, state, prog, 3000000ULL + rnd() % 3ULL, d, sizeof(d));
        memset(&ix, 0, sizeof(ix));
        ix.prog = prog;
        ix_acct(&ix, user, KF_S); ix_acct(&ix, state, KF_W); ix_acct(&ix, pool, KF_W);
        TIx *own = (TIx *)malloc(sizeof(TIx));      /* the message points into it; freed with the process */
        *own = ix;
        compile_tx(&t[i], payer, own, 1U);
        txs[i] = t[i].tx;
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    const size_t bad = compare(hash ? "orders, with a hash" : "orders and derived addresses", snap, txs, n, threads, native, 0U);
    trjitt_sim_snapshot_free(snap);
    free(t); free(txs); free(elf);
    return bad;
}

/* A message of 13 bytes of the user's own account is logged: text, or bytes that `sol_log_` refuses. */
static size_t scenario_text(size_t n, uint32_t threads, uint32_t native) {
    static const uint64_t lens[2] = { 64ULL, 64ULL };
    const Key prog = key_fill(0x61), pool = rnd_key(), payer = rnd_key();
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    const uint64_t own_va = acct_va(lens, 0U) + A_DATA, pool_va = acct_va(lens, 1U) + A_DATA;
    Asm a;
    memset(&a, 0, sizeof(a));
    li(&a, 6, own_va); li(&a, 7, pool_va);
    op(&a, 0x79, 9, 6, 0, 0); add_mem(&a, 7, 0, 9);
    op(&a, 0xbf, 1, 6, 0, 0); op(&a, 0x07, 1, 0, 0, 11); op(&a, 0xb7, 2, 0, 0, 13); SYS(&a, LOG);
    op(&a, 0xb7, 0, 0, 0, 0); op(&a, 0x95, 0, 0, 0, 0);
    size_t len;
    uint8_t *elf = build_v3_elf(a.b, a.n, &len);
    assert(trjitt_sim_snapshot_add_program(snap, prog.b, elf, len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t zero[64] = { 0 };
    add_acct(snap, pool, prog, 5000000ULL, zero, sizeof(zero));
    add_acct(snap, payer, SYSTEM_ID, 1000000000000ULL, NULL, 0U);
    TTx *t = (TTx *)calloc(n, sizeof(TTx));
    TrjittSimTx *txs = (TrjittSimTx *)calloc(n, sizeof(*txs));
    for (size_t i = 0U; i < n; i++) {
        const Key own = rnd_key();
        uint8_t d[64] = { 0 };
        wr64(d, rnd() % 1000000ULL);
        for (uint32_t k = 11U; k < 24U; k++) d[k] = (uint8_t)(rnd() % 128ULL);
        switch (odd(4U)) {
            case 1U: d[11U + rnd() % 13ULL] |= 0x80U; break;                                    /* a stray byte */
            case 2U: memcpy(d + 12, "\xE2\x82\xAC", 3U); break;                              /* a character of three bytes */
            case 3U: d[23] = 0xC3U; break;                                                      /* one that is cut off */
            case 4U: d[24] = 0xFFU; break;                                                      /* past the end: not looked at */
            default: break;
        }
        add_acct(snap, own, prog, 3000000ULL, d, sizeof(d));
        TIx *ix = (TIx *)calloc(1U, sizeof(TIx));
        ix->prog = prog;
        ix_acct(ix, own, KF_W); ix_acct(ix, pool, KF_W);
        compile_tx(&t[i], payer, ix, 1U);
        txs[i] = t[i].tx;
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    const size_t bad = compare("bytes of an account logged", snap, txs, n, threads, native, 0U);
    trjitt_sim_snapshot_free(snap);
    free(t); free(txs); free(elf);
    return bad;
}

/* Most add to a word of the shared account. A quarter fail, with one error or another as a second word of it says,
 * and there are too few of them to be recorded: they are executed ahead, and see that word, which no recorded path
 * changes. One transaction in the middle does change it. The failures after it have to be the other ones. */
static size_t scenario_later(size_t n, uint32_t threads, uint32_t native) {
    static const uint64_t lens[2] = { 64ULL, 64ULL };
    const Key prog = key_fill(0x62), pool = rnd_key(), payer = rnd_key();
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    const uint64_t own_va = acct_va(lens, 0U) + A_DATA, pool_va = acct_va(lens, 1U) + A_DATA;
    Asm a;
    memset(&a, 0, sizeof(a));
    li(&a, 6, own_va); li(&a, 7, pool_va);
    op(&a, 0x79, 9, 6, 0, 0);
    op(&a, 0x15, 9, 0, 7, 1); op(&a, 0x15, 9, 0, 10, 2);                /* jeq r9, 1; jeq r9, 2 */
    op(&a, 0x79, 8, 6, 8, 0); add_mem(&a, 7, 0, 8); op(&a, 0xb7, 0, 0, 0, 0); op(&a, 0x95, 0, 0, 0, 0);
    op(&a, 0xb7, 1, 0, 0, 1); op(&a, 0x7b, 7, 1, 40, 0); op(&a, 0xb7, 0, 0, 0, 0); op(&a, 0x95, 0, 0, 0, 0);
    op(&a, 0x79, 1, 7, 40, 0); op(&a, 0xb7, 0, 0, 0, 7); op(&a, 0x15, 1, 0, 1, 0); op(&a, 0xb7, 0, 0, 0, 8); op(&a, 0x95, 0, 0, 0, 0);
    size_t len;
    uint8_t *elf = build_v3_elf(a.b, a.n, &len);
    assert(trjitt_sim_snapshot_add_program(snap, prog.b, elf, len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t zero[64] = { 0 };
    add_acct(snap, pool, prog, 5000000ULL, zero, sizeof(zero));
    add_acct(snap, payer, SYSTEM_ID, 1000000000000ULL, NULL, 0U);
    TTx *t = (TTx *)calloc(n, sizeof(TTx));
    TrjittSimTx *txs = (TrjittSimTx *)calloc(n, sizeof(*txs));
    for (size_t i = 0U; i < n; i++) {
        const Key own = rnd_key();
        uint8_t d[64] = { 0 };
        wr64(d, i == n / 2U ? 1ULL : (i && rnd() % 4ULL == 0ULL) ? 2ULL : 0ULL);
        wr64(d + 8, rnd() % 1000000ULL);
        add_acct(snap, own, prog, 3000000ULL, d, sizeof(d));
        TIx *ix = (TIx *)calloc(1U, sizeof(TIx));
        ix->prog = prog;
        ix_acct(ix, own, KF_W); ix_acct(ix, pool, KF_W);
        compile_tx(&t[i], payer, ix, 1U);
        txs[i] = t[i].tx;
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    size_t bad = compare("failures that a later write changes", snap, txs, n, threads, native, (uint32_t)(n / 2U));
    if (n >= 256U && settled == 0ULL) { printf("    none was settled: this says nothing\n"); bad++; }
    trjitt_sim_snapshot_free(snap);
    free(t); free(txs); free(elf);
    return bad;
}

/* The script program calls itself on the account whose address the data of the user's own account
 * `x` names: one of the user's two others, the shared one, the program, or none. */
static size_t scenario_named(size_t n, int signer, uint32_t threads, uint32_t native) {
    const Key prog = key_fill(0x51), pool = rnd_key(), payer = rnd_key();
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    size_t len;
    uint8_t *elf = build_script_elf(&len);
    assert(trjitt_sim_snapshot_add_program(snap, prog.b, elf, len, LEAN_SVM_MODE_QUICK) == 0);
    uint8_t zero[64] = { 0 };
    add_acct(snap, pool, prog, 5000000ULL, zero, sizeof(zero));
    add_acct(snap, payer, SYSTEM_ID, 1000000000000ULL, NULL, 0U);
    /* accounts of the instruction: x, y, z, pool, program */
    static const uint64_t lens[5] = { 64ULL, 64ULL, 64ULL, 64ULL, 0ULL };
    const uint64_t callee_lens[1] = { 64ULL };
    Script in, s;
    memset(&in, 0, sizeof(in)); memset(&s, 0, sizeof(s));
    s_add(&in, acct_va(callee_lens, 0U) + A_DATA + 40ULL, 5ULL);
    s_end(&in);
    {
        const uint64_t heap = 0x300000000ULL;
        uint8_t blob[1024] = { 0 };
        const uint32_t metas = 48U, infos = 64U, dat = infos + 56U * 4U;
        wr64(blob, acct_va(lens, 4U) + 8ULL); wr64(blob + 8, heap + metas); wr64(blob + 16, 1ULL);
        wr64(blob + 24, heap + dat); wr64(blob + 32, in.len); wr64(blob + 40, 4ULL);
        wr64(blob + metas, acct_va(lens, 0U) + A_DATA);         /* the address in x's data */
        blob[metas + 8] = 1U; blob[metas + 9] = (uint8_t)signer;
        for (uint32_t k = 0U; k < 4U; k++) {
            const uint64_t h = acct_va(lens, k);
            uint8_t *m = blob + infos + 56U * k;
            wr64(m, h + 8ULL); wr64(m + 8, h + A_LAMPORTS); wr64(m + 16, 64ULL); wr64(m + 24, h + A_DATA); wr64(m + 32, h + A_OWNER); wr64(m + 40, UINT64_MAX);
            m[48] = (uint8_t)(k == 1U); m[49] = 1U;
        }
        memcpy(blob + dat, in.b, in.len);
        s_copy(&s, heap, blob, dat + in.len);
        s_op(&s, 3U, heap, heap + infos);
        s_add(&s, acct_va(lens, 3U) + A_DATA, 1ULL);            /* and one for the pool */
        s_end(&s);
    }
    TTx *t = (TTx *)calloc(n, sizeof(TTx));
    TrjittSimTx *txs = (TrjittSimTx *)calloc(n, sizeof(*txs));
    for (size_t i = 0U; i < n; i++) {
        const Key x = rnd_key(), y = rnd_key(), z = rnd_key();
        uint8_t d[64] = { 0 };
        memcpy(d, y.b, 32U);
        switch (odd(6U)) {
            case 1U: case 2U: memcpy(d, z.b, 32U); break;
            case 3U: memcpy(d, pool.b, 32U); break;
            case 4U: memcpy(d, rnd_key().b, 32U); break;
            case 5U: d[rnd() % 32ULL] ^= (uint8_t)(1U + rnd() % 255ULL); break;
            case 6U: memcpy(d, x.b, 32U); break;
            default: break;
        }
        add_acct(snap, x, prog, 3000000ULL, d, sizeof(d));
        wr64(d + 40, rnd()); add_acct(snap, y, prog, 3000000ULL, d, sizeof(d));
        wr64(d + 40, rnd()); add_acct(snap, z, prog, 3000000ULL + rnd() % 9ULL, d, sizeof(d));
        TIx *own = (TIx *)calloc(1U, sizeof(TIx));
        own->prog = prog;
        ix_acct(own, x, KF_W); ix_acct(own, y, KF_W | (signer ? KF_S : 0U)); ix_acct(own, z, KF_W); ix_acct(own, pool, KF_W); ix_acct(own, prog, 0U);
        ix_script(own, &s);
        compile_tx(&t[i], payer, own, 1U);
        txs[i] = t[i].tx;
    }
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    const size_t bad = compare(signer ? "call on a named signer" : "call on a named account", snap, txs, n, threads, native, 0U);
    trjitt_sim_snapshot_free(snap);
    free(t); free(txs); free(elf);
    return bad;
}

int main(int argc, char **argv) {
    const size_t n = (argc > 1) ? (size_t)strtoull(argv[1], NULL, 10) : 1024U;
    size_t bad = 0U;
    setvbuf(stdout, NULL, _IOLBF, 0);
    for (uint32_t mode = 0U; mode < 2U; mode++) {
        rs = (argc > 2) ? strtoull(argv[2], NULL, 10) : 1U;
        printf("%s\n", mode ? "native code and interpreter side by side, three threads:" : "native code, one thread:");
        const uint32_t threads = mode ? 3U : 1U, native = mode ? 2U : 0U;
        bad += scenario_orders(n, 0, threads, native);
        bad += scenario_orders(n / 4U, 1, threads, native);
        bad += scenario_text(n, threads, native);
        bad += scenario_later(n, threads, native);
        bad += scenario_named(n, 0, threads, native);
        bad += scenario_named(n, 1, threads, native);
    }
    printf("%s\n", bad ? "FAIL" : "PASS");
    return bad != 0U;
}
