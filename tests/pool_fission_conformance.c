/* Split execution of a batch on one pool against executing it in order.
 *
 *     pool_fission_conformance ELF_DIR SELL.bin BUY.bin [N]
 *
 * SELL.bin and BUY.bin are two captured mainnet transactions on the same PumpSwap pool (written
 * by gpu/elf_megakernel/capture.py --transaction): a `sell` and a `buy_exact_quote_in`, each with
 * its account creation, wrapping and closing instructions. The test builds one world from them
 * with N distinct users, each with accounts of their own at the addresses the programs derive,
 * and N transactions on the one pool: buys and sells of different sizes, some with a minimum
 * output the price will have moved past by the time they run, some from users who cannot pay.
 *
 * The reference executes the N transactions in order with `trjitt_sim_transaction`, carrying
 * every account a transaction wrote to the transactions after it. (For the first few hundred it
 * also derives a new snapshot per transaction with `trjitt_sim_snapshot_derive_delta`, and checks
 * that the two ways of carrying state agree.) The batch then runs through `sim/pool_fission.h`.
 * Compared: every transaction's error, failing instruction, custom code, compute units and fee,
 * and owner, lamports and every data byte of every account any transaction names.
 *
 * Environment:
 *   FISSION_THREADS (1)   FISSION_CPUS (none: e.g. 1,2,3)   FISSION_PATHS (32)   FISSION_SEED (1)
 *   FISSION_INTRINSICS (0; 1: Phase 2 divides natively for callees that are proved to divide 128-bit numbers)
 *   FISSION_BUY_PCT (50)  FISSION_SNIPE_PCT (40)  FISSION_BROKE_PCT (3)  FISSION_FEE (1: charge fees)
 *   FISSION_WALLETS (0: a user per transaction; K: K wallets send all of them)
 *   FISSION_PAYER_SOL (the fee payer's balance; the captured one pays for 50,000 transactions)
 *   FISSION_ADVERSARIAL (0; P: P percent of the transactions, one user each, name a wrong account or
 *                   an account with wrong contents: see `Attack`)
 *   FISSION_OWN_PAYER (0; 1: every transaction has a fee payer of its own, one in 16 of them too poor;
 *                   2: all with the same balance)
 *   FISSION_WARM (0; K: the measured batch is the one after K others on the same engine, on cold caches)
 *   FISSION_NATIVE (0: native code; 1: interpret every tape; 2: run both and compare)
 *   FISSION_MIN_MEMBERS (0: the engine's default; how many transactions a recorded path has to be good for)
 *   FISSION_CERTIFY (0; 1: full executions go through a caller's hook, which also confirms every recorded path once;
 *                   2: and every transaction on one)
 *   FISSION_DOUBT (0; 1: with FISSION_CERTIFY, the hook denies some of the paths it is asked to confirm)
 *   FISSION_EXTERNAL (0; 1: the engine runs on threads of the test, not its own)
 *   FISSION_PDA_CASES (20000: derivations the address solver is tested on first)
 *   FISSION_V0 (0; P: P percent of the messages take the accounts that are not a user's from a lookup table)
 *   FISSION_LIMITS (0; 1: the host gives the limits (`TRJITT_SIM_HOST_LIMITS`), another one to every transaction, some of
 *                   them about what it needs)
 *   FISSION_KEPT (0; K: the first K transactions go through kept paths (`TrjittPathStore`) as well, one after the other,
 *                 with the fee taken by the host, and lamports, data, outcome and units are compared with execution in full;
 *                 the accounts and the ComputeBudget instructions of each are in an order of its own)
 *   FISSION_KEPT_THREADS (4: threads that then run all of them at once on the same store, and before that the first half
 *                 of them while the second half is still being recorded, published and dropped)
 *   FISSION_SHAPES (0; 1: print the tapes)   FISSION_DUMP (file to write the reduce problem to)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission.h"
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"

#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#include "../sim/trjitt_sim_crypto.h"
#pragma GCC diagnostic pop

#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* An account in one piece: its lamports, then its data. */
#define MEM(a_) ((uint8_t *)(a_).lamports)
static void mem_is(TrjittPathAccount *a, uint8_t *m) { a->lamports = (uint64_t *)(void *)m; a->data = m + 8; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static uint64_t rng_state;
static uint64_t sm64(uint64_t *s) {
    uint64_t z = (*s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint64_t attack_state = 0xA77AC4ULL;
static uint64_t rng(void) {
    uint64_t z = (rng_state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint32_t env_u(const char *name, uint32_t dflt) { const char *v = getenv(name); return v ? (uint32_t)strtoul(v, NULL, 10) : dflt; }

/* A caller that executes in full itself: here with simulation workers of its own. */
typedef struct Host { const TrjittSimSnapshot *snap; const TrjittSimTx *txs; TrjittSimOptions sim; TrjittSimWorker *wk[256]; TrjittSimResult *res[256]; int confirming, doubt; uint64_t calls, denied; } Host;
static int host_execute(void *user, uint32_t thread, size_t tx, const TrjittSimAccountUpdate *state, size_t n_state, TrjittFissionRun *out) {
    Host *h = (Host *)user;
    uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    const TrjittSimTx *t = &h->txs[tx];
    TrjittSimTx whole = { 0 };
    if (t->address_table_lookups_len) { if (trjitt_sim_tx_resolve(h->snap, t, &whole, NULL, NULL) != 0) return -1; t = &whole; }
    TrjittSimOptions o = h->sim;
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < t->static_accounts_len; a++) {
        const uint32_t ns = t->num_required_signatures;
        if (a < ns - t->num_readonly_signed || (a >= ns && a < (uint32_t)t->static_accounts_len - t->num_readonly_unsigned)) memcpy(req[n++], t->static_accounts[a], 32U);
    }
    o.requested_accounts = (const uint8_t (*)[32])req; o.requested_accounts_len = n;
    if (!h->wk[thread]) h->wk[thread] = trjitt_sim_worker_new(h->snap);
    if (!h->res[thread]) h->res[thread] = (TrjittSimResult *)calloc(1U, sizeof(TrjittSimResult));
    TrjittSimResult *res = h->res[thread];
    if (!h->wk[thread] || !res) return -1;
    trjitt_sim_result_clear(res);
    const int rc = trjitt_sim_transaction_with_state(h->wk[thread], t, &o, state, n_state, res);
    trjitt_sim_tx_resolve_free(&whole);
    if (rc != 0) return -1;
    out->err = res->err; out->units_consumed = res->units_consumed; out->fee_lamports = res->fee_lamports;
    if (res->post_accounts) { out->n_post = n; memcpy(out->post, res->post_accounts, n * sizeof(out->post[0])); }
    __atomic_fetch_add(&h->calls, 1ULL, __ATOMIC_RELAXED);
    out->tag = (uint32_t)tx + 1U;
    if (h->confirming && h->doubt && tx % 3U == 0U && out->n_post) {
        out->post[n - 1U].lamports++; out->post[n - 1U].exists = 1U;
        __atomic_fetch_add(&h->denied, 1ULL, __ATOMIC_RELAXED);
    }
    return 0;
}
typedef struct Helper { TrjittFissionBatch *b; uint32_t tid; pthread_t th; } Helper;
static void *helper_main(void *p) { Helper *h = (Helper *)p; trjitt_fission_serve(h->b, h->tid); return NULL; }

/* ---- program addresses ---------------------------------------------------------------------- */

static int find_pda_from(int from, const uint8_t *const *seeds, const size_t *lens, uint32_t n, const uint8_t program[32], uint8_t out[32]) {
    for (int bump = from; bump >= 1; bump--) {
        SimSha256 sha;
        uint8_t b = (uint8_t)bump;
        sim_sha256_init(&sha);
        for (uint32_t i = 0U; i < n; i++) sim_sha256_update(&sha, seeds[i], lens[i]);
        sim_sha256_update(&sha, &b, 1U);
        sim_sha256_update(&sha, program, 32U);
        sim_sha256_update(&sha, (const uint8_t *)"ProgramDerivedAddress", 21U);
        sim_sha256_final(&sha, out);
        if (sim_ed25519_is_off_curve(out)) return bump;
    }
    return -1;
}

static int find_pda(const uint8_t *const *seeds, const size_t *lens, uint32_t n, const uint8_t program[32], uint8_t out[32]) {
    return find_pda_from(255, seeds, lens, n, program, out);
}

/* The batched solver of sim/pool_fission_pda.c against the search above, on random seeds of every
 * length, with wanted addresses that are right, of a lower bump, or no address at all. */
static size_t check_pda_solver(size_t n) {
    typedef struct { uint8_t msg[FX_PDA_BYTES], prog[32], want[32], right[32]; int bump, ok; } Case;
    Case *c = (Case *)calloc(n, sizeof(Case));
    FxPdaJob *j = (FxPdaJob *)calloc(n, sizeof(FxPdaJob));
    FxPdaSolver *z = fx_pda_solver_new();
    size_t bad = 0U;
    if (!c || !j || !z) return n;
    for (size_t i = 0U; i < n; i++) {
        const uint32_t len = (uint32_t)(rng() % (FX_PDA_BYTES + 1U));
        for (uint32_t k = 0U; k < len; k++) c[i].msg[k] = (uint8_t)rng();
        for (uint32_t k = 0U; k < 32U; k++) c[i].prog[k] = (uint8_t)rng();
        const uint8_t *seed = c[i].msg;
        const size_t l = len;
        const uint32_t kind = (rng() % 4ULL == 0ULL) ? FX_PDA_CREATE : FX_PDA_FIND, how = (uint32_t)(rng() % ((i % 1000U < 900U) ? 1024ULL : 4ULL));
        if (kind == FX_PDA_CREATE) c[i].ok = fx_pda_derive(seed, len, NULL, c[i].prog, c[i].right);
        else { c[i].bump = find_pda(&seed, &l, 1U, c[i].prog, c[i].right); c[i].ok = c[i].bump > 0; }
        memcpy(c[i].want, c[i].right, 32U);
        if (how == 1U) { c[i].want[rng() % 32ULL] ^= 1U; c[i].ok = 0; }
        if (how == 2U && kind == FX_PDA_FIND) { (void)find_pda_from(c[i].bump - 1, &seed, &l, 1U, c[i].prog, c[i].want); c[i].ok = 0; }
        j[i] = (FxPdaJob){ .msg = seed, .program = c[i].prog, .want = (how == 3U) ? NULL : c[i].want, .n = len, .kind = (uint8_t)kind };
    }
    if (fx_pda_solve(z, j, n) != 0) bad = n;
    for (size_t i = 0U; i < n; i++) {
        const int same = j[i].ok == c[i].ok && (!c[i].ok || (memcmp(j[i].addr, c[i].right, 32U) == 0 && (j[i].kind == FX_PDA_CREATE || j[i].bump == c[i].bump)));
        bad += !same;
    }
    fx_pda_solver_free(z);
    free(c); free(j);
    return bad;
}

/* ---- the two templates ------------------------------------------------------------------------- */

typedef struct Template {
    TrjittSimLoadedFixture fix;
    uint32_t swap_ix;       /* the AMM instruction */
    uint32_t wrap_ix;       /* System transfer into the wrapped-SOL account, or UINT32_MAX */
    uint8_t  user, user_base, user_quote, user_vol;   /* transaction account indices (user_vol: 0xFF when none) */
    uint8_t  pool_base, pool_quote, base_mint, quote_mint, base_prog, quote_prog, program;
    uint8_t  ata_prog[32];
    TrjittSimAccountView base_acct, vol_acct;
    uint8_t  user_key[32];
    int      is_buy;
} Template;

static int template_load(Template *t, const char *path, const char *elf_dir, int is_buy) {
    memset(t, 0, sizeof(*t));
    t->is_buy = is_buy;
    if (trjitt_sim_load_live_fixture(path, elf_dir, LEAN_SVM_MODE_QUICK, &t->fix) != 0) return -1;
    const TrjittSimTx *tx = &t->fix.tx;
    t->swap_ix = UINT32_MAX; t->wrap_ix = UINT32_MAX; t->user_vol = 0xFFU;
    for (uint32_t i = 0U; i < tx->instructions_len; i++) if (tx->instructions[i].accounts_len >= 17U) t->swap_ix = i;
    if (t->swap_ix == UINT32_MAX) return -1;
    const TrjittSimCompiledIx *ix = &tx->instructions[t->swap_ix];
    if (ix->data_len < 24U) return -1;
    t->user = ix->accounts[1]; t->base_mint = ix->accounts[3]; t->quote_mint = ix->accounts[4];
    t->user_base = ix->accounts[5]; t->user_quote = ix->accounts[6];
    t->pool_base = ix->accounts[7]; t->pool_quote = ix->accounts[8];
    t->base_prog = ix->accounts[11]; t->quote_prog = ix->accounts[12]; t->program = ix->accounts[16];
    if (is_buy && ix->accounts_len > 20U) t->user_vol = ix->accounts[20];
    memcpy(t->user_key, tx->static_accounts[t->user], 32U);
    /* the System transfer that funds the wrapped-SOL account */
    for (uint32_t i = 0U; i < t->swap_ix; i++) {
        const TrjittSimCompiledIx *c = &tx->instructions[i];
        if (c->accounts_len == 2U && c->data_len == 12U && c->data[0] == 2U && c->accounts[0] == t->user && c->accounts[1] == t->user_quote) t->wrap_ix = i;
    }
    /* the Associated Token Account program is the one the first ATA instruction names */
    int have_ata = 0;
    for (uint32_t i = 0U; i < t->swap_ix && !have_ata; i++) {
        const TrjittSimCompiledIx *c = &tx->instructions[i];
        if (c->accounts_len == 6U && c->data_len == 1U) { memcpy(t->ata_prog, tx->static_accounts[c->program_id_index], 32U); have_ata = 1; }
    }
    if (!have_ata) return -1;
    if (trjitt_sim_snapshot_get_account(t->fix.snapshot, tx->static_accounts[t->user_base], &t->base_acct) != 0) return -1;
    if (t->user_vol != 0xFFU && trjitt_sim_snapshot_get_account(t->fix.snapshot, tx->static_accounts[t->user_vol], &t->vol_acct) != 0) return -1;
    return 0;
}

static void ata_address(const Template *t, const uint8_t user[32], int quote, uint8_t out[32]) {
    const TrjittSimTx *tx = &t->fix.tx;
    const uint8_t *seeds[3] = { user, tx->static_accounts[quote ? t->quote_prog : t->base_prog], tx->static_accounts[quote ? t->quote_mint : t->base_mint] };
    const size_t lens[3] = { 32U, 32U, 32U };
    (void)find_pda(seeds, lens, 3U, t->ata_prog, out);
}
static void vol_address(const Template *t, const uint8_t user[32], uint8_t out[32]) {
    const uint8_t *seeds[2] = { (const uint8_t *)"user_volume_accumulator", user };
    const size_t lens[2] = { 23U, 32U };
    (void)find_pda(seeds, lens, 2U, t->fix.tx.static_accounts[t->program], out);
}

/* ---- the world and its transactions --------------------------------------------------------------- */

typedef struct Tx {
    TrjittSimTx          tx;
    uint8_t            (*keys)[32];
    TrjittSimCompiledIx *ixs;
    uint8_t              swap_data[32];
    uint8_t              wrap_data[12];
    uint8_t              is_buy, snipe, broke, attack;
} Tx;

/* What an adversarial transaction does differently from an honest one of the same shape. */
typedef enum Attack {
    ATTACK_NONE = 0,
    ATTACK_WRONG_OWNER,         /* the user's token account belongs to someone else */
    ATTACK_WRONG_MINT,          /* ... or holds another token */
    ATTACK_WRONG_ADDRESS,       /* an address that is not the derived one, same contents */
    ATTACK_LOWER_BUMP,          /* the address of the next bump that gives one: a real derivation, not the canonical */
    ATTACK_POOL_VAULT,          /* the pool's own vault as the user's token account (a self-transfer) */
    ATTACK_NEIGHBOUR,           /* another transaction's token account */
    ATTACK_FROZEN,              /* the token account is frozen */
    ATTACK_SHORT,               /* the token account is a byte short */
    ATTACK_PROGRAM_OWNER,       /* the token account is owned by the System program */
    ATTACK_USER_IS_BASE,        /* the user's address where the token account goes: one account twice */
    ATTACK_ACCOUNT_BYTE,        /* a random byte of the token account is another */
    ATTACK_POOR_USER,           /* the user holds next to nothing */
    ATTACK_SWAP_BYTE,           /* a random byte of the swap instruction is another */
    ATTACK_AMOUNT,              /* an amount of any magnitude */
    ATTACK_TWICE,               /* a message that names the user's address twice, which no validator takes */
    ATTACK_COUNT
} Attack;
static const char *const ATTACK_NAME[ATTACK_COUNT] = { "honest", "token account of another owner", "token account of another mint",
    "address not derived", "address of a lower bump", "pool vault as token account", "a neighbour's token account", "frozen token account",
    "token account a byte short", "token account owned by System", "user as token account",
    "random byte of token account", "user without lamports", "random byte of the swap", "amount of any size", "an account named twice" };

typedef struct World {
    TrjittSimSnapshot *snap;
    Tx                *txs;
    TrjittSimTx       *sim_txs;
    size_t             n;
    uint8_t           *blob;            /* account data of the users */
    uint8_t          (*added_keys)[32];
} World;

static void put64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8U); }
static uint64_t get64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8U); return v; }

/* `len` bytes of `src` with every occurrence of `from` replaced by `to`. */
static void clone_rekeyed(uint8_t *dst, const uint8_t *src, size_t len, const uint8_t from[32], const uint8_t to[32]) {
    memcpy(dst, src, len);
    for (size_t i = 0U; i + 32U <= len; i++) if (memcmp(src + i, from, 32U) == 0) { memcpy(dst + i, to, 32U); i += 31U; }
}

/* The account at position `p` has the address of another one: write the message as a wallet would, which has every
 * account once and names it from two places of an instruction. `p` is writable and no signer. */
static void name_once(Tx *t, uint32_t p) {
    TrjittSimTx *tx = &t->tx;
    const uint32_t n = tx->static_accounts_len;
    uint32_t same = 0U;
    while (same < n && (same == p || memcmp(t->keys[same], t->keys[p], 32U) != 0)) same++;
    if (same == n) return;
    size_t refs = 0U;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) refs += t->ixs[k].accounts_len;
    uint8_t *at = (uint8_t *)malloc(refs + 1U);
    if (!at) abort();
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        TrjittSimCompiledIx *c = &t->ixs[k];
        for (uint32_t q = 0U; q < c->accounts_len; q++) { const uint32_t a = c->accounts[q] == p ? same : c->accounts[q]; at[q] = (uint8_t)(a - (a > p)); }
        c->program_id_index = (uint8_t)(c->program_id_index - (c->program_id_index > p));
        c->accounts = at; at += c->accounts_len;
    }
    memmove(t->keys[p], t->keys[p + 1U], (size_t)(n - p - 1U) * 32U);
    tx->static_accounts_len = (uint8_t)(n - 1U);
}

/* `wallets == 0`: every transaction has a user of its own. Otherwise that many wallets send all
 * of them, each wallet both buying and selling from the same accounts. */
static int world_build(World *w, const Template *sell, const Template *buy, size_t n, uint32_t buy_pct, uint32_t broke_pct, size_t wallets,
                       uint32_t attack_pct, int own_payer) {
    static const uint8_t SYSTEM[32] = { 0 };
    memset(w, 0, sizeof(*w));
    w->n = n;
    w->txs = (Tx *)calloc(n, sizeof(Tx));
    w->sim_txs = (TrjittSimTx *)calloc(n, sizeof(TrjittSimTx));
    const size_t per_user = 6U * 32U + buy->base_acct.data_len + sell->base_acct.data_len + buy->vol_acct.data_len + 64U;
    const size_t n_users = wallets ? wallets : n;
    w->blob = (uint8_t *)calloc(n_users, per_user);
    TrjittSimAccountUpdate *ch = (TrjittSimAccountUpdate *)calloc(4U * n_users + n + 64U, sizeof(TrjittSimAccountUpdate));
    w->added_keys = (uint8_t (*)[32])calloc(4U * n + 64U, 32U);
    if (!w->txs || !w->sim_txs || !w->blob || !ch || !w->added_keys) return -1;
    size_t n_ch = 0U, n_keys = 0U;

    /* accounts the sell names that the buy's snapshot (the parent) does not hold */
    const TrjittSimTx *stx = &sell->fix.tx;
    TrjittSimAccountView *views = (TrjittSimAccountView *)calloc(stx->static_accounts_len, sizeof(TrjittSimAccountView));
    if (!views) return -1;
    for (uint32_t a = 0U; a < stx->static_accounts_len; a++) {
        TrjittSimAccountView *v = &views[a];
        if (trjitt_sim_snapshot_get_account(buy->fix.snapshot, stx->static_accounts[a], v) == 0) continue;
        if (trjitt_sim_snapshot_get_account(sell->fix.snapshot, stx->static_accounts[a], v) != 0 || v->lamports == 0ULL) continue;
        TrjittSimAccountUpdate *u = &ch[n_ch++];
        memcpy(w->added_keys[n_keys], v->pubkey, 32U);
        u->pubkey = w->added_keys[n_keys++]; u->owner = v->owner; u->lamports = v->lamports; u->data = v->data;
        u->data_len = v->data_len; u->rent_epoch = v->rent_epoch; u->executable = v->executable;
    }

    /* the fee payer both templates name, with more to spend when asked */
    static TrjittSimAccountView payer;
    if (getenv("FISSION_PAYER_SOL") && trjitt_sim_snapshot_get_account(buy->fix.snapshot, buy->fix.tx.static_accounts[0], &payer) == 0) {
        TrjittSimAccountUpdate *u = &ch[n_ch++];
        u->pubkey = payer.pubkey; u->owner = payer.owner; u->data = payer.data; u->data_len = payer.data_len;
        u->rent_epoch = payer.rent_epoch; u->executable = payer.executable;
        u->lamports = (uint64_t)env_u("FISSION_PAYER_SOL", 1U) * 1000000000ULL;
    }

    /* wallets: accounts that serve both directions */
    for (size_t k = 0U; k < wallets; k++) {
        uint8_t *blob = w->blob + k * per_user;
        uint8_t *user = blob, *base = blob + 32U, *quote = blob + 64U, *vol = blob + 96U;
        uint8_t *base_data = blob + 192U, *vol_data = base_data + sell->base_acct.data_len;
        uint64_t r[4] = { rng(), rng(), rng(), rng() };
        memcpy(user, r, 32U);
        ata_address(sell, user, 0, base);
        ata_address(sell, user, 1, quote);
        vol_address(buy, user, vol);
        TrjittSimAccountUpdate *u = &ch[n_ch++];
        u->pubkey = user; u->owner = SYSTEM; u->rent_epoch = UINT64_MAX; u->lamports = 1000000000000ULL;
        clone_rekeyed(base_data, sell->base_acct.data, (size_t)sell->base_acct.data_len, sell->user_key, user);
        put64(base_data + 64U, 10000000000000ULL);
        u = &ch[n_ch++];
        u->pubkey = base; u->owner = sell->base_acct.owner; u->lamports = sell->base_acct.lamports;
        u->data = base_data; u->data_len = sell->base_acct.data_len; u->rent_epoch = sell->base_acct.rent_epoch;
        if (buy->user_vol != 0xFFU) {
            clone_rekeyed(vol_data, buy->vol_acct.data, (size_t)buy->vol_acct.data_len, buy->user_key, user);
            u = &ch[n_ch++];
            u->pubkey = vol; u->owner = buy->vol_acct.owner; u->lamports = buy->vol_acct.lamports;
            u->data = vol_data; u->data_len = buy->vol_acct.data_len; u->rent_epoch = buy->vol_acct.rent_epoch;
        }
    }

    for (size_t i = 0U; i < n; i++) {
        Tx *t = &w->txs[i];
        t->is_buy = (rng() % 100ULL) < buy_pct;
        t->broke = !wallets && (rng() % 100ULL) < broke_pct;
        const Template *tp = t->is_buy ? buy : sell;
        const TrjittSimTx *src = &tp->fix.tx;
        uint8_t *blob = w->blob + (wallets ? i % wallets : i) * per_user;
        uint8_t *user = blob, *base = blob + 32U, *quote = blob + 64U, *vol = blob + 96U;
        uint8_t *base_data = blob + 192U, *vol_data = base_data + tp->base_acct.data_len;
        if (!wallets) {
            uint64_t r[4] = { rng(), rng(), rng(), rng() };
            memcpy(user, r, 32U);
            ata_address(tp, user, 0, base);
            ata_address(tp, user, 1, quote);
            if (tp->user_vol != 0xFFU) vol_address(tp, user, vol);
        }

        /* amounts: 0.002 .. 0.2 SOL of quote for a buy, a comparable share of base for a sell */
        const uint64_t tmpl_in = get64(src->instructions[tp->swap_ix].data + 8U);
        const uint64_t amount = tmpl_in / 16ULL + rng() % (tmpl_in * 2ULL);
        memcpy(t->swap_data, src->instructions[tp->swap_ix].data, 24U);
        put64(t->swap_data + 8U, amount);
        put64(t->swap_data + 16U, 1ULL);     /* the program refuses a minimum of zero */
        const uint64_t wrap = amount + amount / 4ULL + 100000ULL;
        if (tp->wrap_ix != UINT32_MAX) { memcpy(t->wrap_data, src->instructions[tp->wrap_ix].data, 12U); put64(t->wrap_data + 4U, wrap); }

        /* the user's accounts */
        if (!wallets) {
            TrjittSimAccountUpdate *u = &ch[n_ch++];
            u->pubkey = user; u->owner = SYSTEM; u->rent_epoch = UINT64_MAX;
            u->lamports = 20000000ULL + (t->is_buy ? (t->broke ? wrap / 2ULL : wrap) : 0ULL);
            clone_rekeyed(base_data, tp->base_acct.data, (size_t)tp->base_acct.data_len, tp->user_key, user);
            put64(base_data + 64U, t->is_buy ? 0ULL : (t->broke ? amount / 2ULL : amount + rng() % 1000ULL));
            /* attacks draw from a stream of their own, so that honest batches stay what they were */
            if (attack_pct && (sm64(&attack_state) % 100ULL) < attack_pct) {
                t->attack = (uint8_t)(1U + sm64(&attack_state) % (uint64_t)(ATTACK_COUNT - 1U));
                if (t->attack == ATTACK_NEIGHBOUR && i == 0U) t->attack = ATTACK_WRONG_OWNER;
            }
            uint64_t held = tp->base_acct.data_len;
            const uint8_t *held_by = tp->base_acct.owner;
            switch (t->attack) {
                case ATTACK_WRONG_OWNER: base_data[32U + sm64(&attack_state) % 32ULL] ^= 0x40U; break;
                case ATTACK_WRONG_MINT: base_data[sm64(&attack_state) % 32ULL] ^= 0x40U; break;
                case ATTACK_WRONG_ADDRESS: base[sm64(&attack_state) % 32ULL] ^= 0x40U; break;
                case ATTACK_LOWER_BUMP: {
                    const uint8_t *seeds[3] = { user, src->static_accounts[tp->base_prog], src->static_accounts[tp->base_mint] };
                    const size_t lens[3] = { 32U, 32U, 32U };
                    uint8_t top[32];
                    const int bump = find_pda(seeds, lens, 3U, tp->ata_prog, top);
                    (void)find_pda_from(bump - 1, seeds, lens, 3U, tp->ata_prog, base);
                    break;
                }
                case ATTACK_FROZEN: base_data[108] = 2U; break;
                case ATTACK_SHORT: held -= 1U; break;
                case ATTACK_PROGRAM_OWNER: held_by = SYSTEM; break;
                case ATTACK_ACCOUNT_BYTE: base_data[sm64(&attack_state) % held] ^= (uint8_t)(1U << (sm64(&attack_state) % 8ULL)); break;
                case ATTACK_POOR_USER: ch[n_ch - 1U].lamports = sm64(&attack_state) % ((sm64(&attack_state) & 1ULL) ? 2000000ULL : 9000000ULL); break;
                case ATTACK_SWAP_BYTE: t->swap_data[sm64(&attack_state) % 24ULL] ^= (uint8_t)(1U << (sm64(&attack_state) % 8ULL)); break;
                case ATTACK_AMOUNT: put64(t->swap_data + 8U, sm64(&attack_state) >> (sm64(&attack_state) % 64ULL)); break;
                default: break;
            }
            u = &ch[n_ch++];
            u->pubkey = base; u->owner = held_by; u->lamports = tp->base_acct.lamports;
            u->data = base_data; u->data_len = held; u->rent_epoch = tp->base_acct.rent_epoch;
            if (tp->user_vol != 0xFFU) {
                clone_rekeyed(vol_data, tp->vol_acct.data, (size_t)tp->vol_acct.data_len, tp->user_key, user);
                u = &ch[n_ch++];
                u->pubkey = vol; u->owner = tp->vol_acct.owner; u->lamports = tp->vol_acct.lamports;
                u->data = vol_data; u->data_len = tp->vol_acct.data_len; u->rent_epoch = tp->vol_acct.rent_epoch;
            }
        }

        /* the transaction: the template with this user's keys and amounts */
        t->keys = (uint8_t (*)[32])malloc((size_t)src->static_accounts_len * 32U);
        t->ixs = (TrjittSimCompiledIx *)malloc((size_t)src->instructions_len * sizeof(TrjittSimCompiledIx));
        if (!t->keys || !t->ixs) return -1;
        memcpy(t->keys, src->static_accounts, (size_t)src->static_accounts_len * 32U);
        memcpy(t->keys[tp->user], user, 32U);
        memcpy(t->keys[tp->user_base], base, 32U);
        memcpy(t->keys[tp->user_quote], quote, 32U);
        if (tp->user_vol != 0xFFU) memcpy(t->keys[tp->user_vol], vol, 32U);
        if (t->attack == ATTACK_POOL_VAULT) memcpy(t->keys[tp->user_base], src->static_accounts[tp->pool_base], 32U);
        if (t->attack == ATTACK_NEIGHBOUR) memcpy(t->keys[tp->user_base], w->blob + (i - 1U) * per_user + 32U, 32U);
        if (t->attack == ATTACK_USER_IS_BASE) memcpy(t->keys[tp->user_base], user, 32U);
        if (own_payer) {
            uint8_t *key = blob + 128U;
            for (uint32_t k = 0U; k < 4U; k++) put64(key + 8U * k, sm64(&attack_state));
            TrjittSimAccountUpdate *u = &ch[n_ch++];
            u->pubkey = key; u->owner = SYSTEM; u->rent_epoch = UINT64_MAX;
            u->lamports = (own_payer == 2) ? 1000000000ULL : (sm64(&attack_state) % 16ULL == 0ULL) ? 1000ULL + sm64(&attack_state) % 3000ULL : 100000000ULL + sm64(&attack_state) % 100000000ULL;
            memcpy(t->keys[0], key, 32U);
        }
        memcpy(t->ixs, src->instructions, (size_t)src->instructions_len * sizeof(TrjittSimCompiledIx));
        t->ixs[tp->swap_ix].data = t->swap_data;
        if (tp->wrap_ix != UINT32_MAX) t->ixs[tp->wrap_ix].data = t->wrap_data;
        t->tx = *src;
        t->tx.static_accounts = (const uint8_t (*)[32])t->keys;
        t->tx.instructions = t->ixs;
        if (t->attack == ATTACK_TWICE) memcpy(t->keys[tp->user_base], user, 32U);
        else if (t->attack == ATTACK_POOL_VAULT || t->attack == ATTACK_USER_IS_BASE) name_once(t, tp->user_base);
        t->tx.signatures = NULL; t->tx.signatures_len = 0U; t->tx.message_bytes = NULL; t->tx.message_bytes_len = 0U;
    }
    w->snap = trjitt_sim_snapshot_derive_delta(buy->fix.snapshot, ch, n_ch);
    free(ch);
    free(views);
    if (!w->snap || trjitt_sim_snapshot_seal(w->snap) != 0) return -1;
    for (size_t i = 0U; i < n; i++) w->sim_txs[i] = w->txs[i].tx;
    return 0;
}

/* ---- messages that say the same differently ------------------------------------------------------ */

static int is_writable(const TrjittSimTx *t, uint32_t a) {
    const uint32_t ns = t->num_required_signatures;
    return a < ns - t->num_readonly_signed || (a >= ns && a < (uint32_t)t->static_accounts_len - t->num_readonly_unsigned);
}

/* `src` with the accounts that are the template's own, no signer and no program, taken from a lookup table. The table
 * holds them all; `table` counts them. */
static int message_v0(const TrjittSimTx *src, const Template *tp, const uint8_t alt[32], uint8_t (*table)[32], uint32_t *n_table, TrjittSimTx *out) {
    const uint32_t n = src->static_accounts_len;
    uint8_t to[TRJITT_SIM_MAX_TX_ACCOUNTS], looked[TRJITT_SIM_MAX_TX_ACCOUNTS] = { 0 };
    uint8_t (*keys)[32] = (uint8_t (*)[32])malloc((size_t)n * 32U);
    uint8_t *idx = (uint8_t *)malloc(256U);
    TrjittSimAltLookup *lu = (TrjittSimAltLookup *)calloc(1U, sizeof(*lu));
    TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)malloc((size_t)src->instructions_len * sizeof(*ix));
    if (!keys || !idx || !lu || !ix) return -1;
    for (uint32_t a = src->num_required_signatures; a < n; a++) looked[a] = a != tp->user && a != tp->user_base && a != tp->user_quote && a != tp->user_vol;
    for (uint32_t k = 0U; k < src->instructions_len; k++) looked[src->instructions[k].program_id_index] = 0U;
    uint32_t m = 0U, ro = 0U, at = 0U;
    for (uint32_t a = 0U; a < n; a++) if (!looked[a]) { memcpy(keys[m], src->static_accounts[a], 32U); to[a] = (uint8_t)m++; ro += a >= src->num_required_signatures && !is_writable(src, a); }
    *out = *src;
    out->static_accounts = (const uint8_t (*)[32])keys; out->static_accounts_len = (uint8_t)m; out->num_readonly_unsigned = (uint8_t)ro;
    memcpy(lu->account_key, alt, 32U);
    for (int wr = 1; wr >= 0; wr--) {
        if (wr) lu->writable_indexes = idx; else lu->readonly_indexes = idx + at;
        for (uint32_t a = 0U; a < n; a++) {
            if (!looked[a] || is_writable(src, a) != wr) continue;
            uint32_t q = 0U;
            while (q < *n_table && memcmp(table[q], src->static_accounts[a], 32U) != 0) q++;
            if (q == 256U) return -1;
            if (q == *n_table) memcpy(table[(*n_table)++], src->static_accounts[a], 32U);
            idx[at++] = (uint8_t)q; to[a] = (uint8_t)m++;
            if (wr) lu->writable_count++; else lu->readonly_count++;
        }
    }
    for (uint32_t k = 0U; k < src->instructions_len; k++) {
        ix[k] = src->instructions[k];
        uint8_t *acc = (uint8_t *)malloc(ix[k].accounts_len + 1U);
        if (!acc) return -1;
        for (uint32_t q = 0U; q < ix[k].accounts_len; q++) acc[q] = to[src->instructions[k].accounts[q]];
        ix[k].accounts = acc; ix[k].program_id_index = to[src->instructions[k].program_id_index];
    }
    out->instructions = ix; out->address_table_lookups = lu; out->address_table_lookups_len = 1U;
    return 0;
}

/* `src` with its accounts in another order that a header can say, its ComputeBudget instructions elsewhere, and more or
 * fewer of them. The host gives the limits and has taken the fee. */
static int message_shuffled(const TrjittSimTx *src, TrjittSimTx *out) {
    static const uint8_t BUDGET[4] = { 3, 6, 70, 111 };
    static const uint8_t any[9] = { 3, 1 };
    const uint32_t n = src->static_accounts_len;
    uint8_t order[TRJITT_SIM_MAX_TX_ACCOUNTS], to[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (uint32_t a = 0U; a < n; a++) order[a] = (uint8_t)a;
    for (uint32_t a = n - 1U; a > 1U; a--) {        /* the fee payer stays first */
        const uint32_t q = 1U + (uint32_t)(sm64(&attack_state) % a);
        const uint8_t x = order[a], y = order[q];
        if ((x < src->num_required_signatures) != (y < src->num_required_signatures) || is_writable(src, x) != is_writable(src, y)) continue;
        order[a] = y; order[q] = x;
    }
    uint8_t (*keys)[32] = (uint8_t (*)[32])malloc((size_t)n * 32U);
    TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)malloc((size_t)(2U * src->instructions_len + 1U) * sizeof(*ix));
    if (!keys || !ix) return -1;
    uint32_t cb = UINT32_MAX, m = 0U;
    for (uint32_t a = 0U; a < n; a++) { memcpy(keys[a], src->static_accounts[order[a]], 32U); to[order[a]] = (uint8_t)a; }
    for (uint32_t a = 0U; a < n; a++) if (memcmp(keys[a], BUDGET, 4U) == 0) cb = a;
    for (uint32_t k = 0U; k <= src->instructions_len; k++) {
        if (cb != UINT32_MAX && sm64(&attack_state) % 3ULL == 0ULL) ix[m++] = (TrjittSimCompiledIx){ .program_id_index = (uint8_t)cb, .data = any, .data_len = 9U };
        if (k == src->instructions_len) break;
        const TrjittSimCompiledIx *c = &src->instructions[k];
        if (memcmp(src->static_accounts[c->program_id_index], BUDGET, 4U) == 0) continue;
        uint8_t *acc = (uint8_t *)malloc(c->accounts_len + 1U);
        if (!acc) return -1;
        for (uint32_t q = 0U; q < c->accounts_len; q++) acc[q] = to[c->accounts[q]];
        ix[m] = *c; ix[m].program_id_index = to[c->program_id_index]; ix[m++].accounts = acc;
    }
    *out = *src;
    out->static_accounts = (const uint8_t (*)[32])keys; out->instructions = ix; out->instructions_len = m;
    out->host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
    if (!out->heap_bytes) out->heap_bytes = 32768U;
    if (!out->cu_limit) out->cu_limit = 1400000U;
    return 0;
}

/* What a transaction would hand its user on the initial state: the amount of the token transfer
 * from the pool's vault to the user's account. 0 when it does not get that far. */
static uint64_t quote_out(TrjittSimWorker *wk, const World *w, size_t i, const Template *tp, const TrjittSimOptions *base_opts) {
    static TrjittSimResult res;
    TrjittSimOptions o = *base_opts;
    o.collect_inner_ixs = 1U;
    uint64_t out = 0ULL;
    if (trjitt_sim_transaction(wk, &w->sim_txs[i], &o, &res) != 0) return 0ULL;
    const uint8_t src = tp->is_buy ? tp->pool_base : tp->pool_quote, dst = tp->is_buy ? tp->user_base : tp->user_quote;
    for (uint32_t k = 0U; k < res.inner_ix_count && res.err.kind == TRJITT_SIM_OK; k++) {
        const TrjittSimInnerIx *ii = &res.inner_ixs[k];
        if (ii->accounts_len == 4U && ii->data_len == 10U && ii->data[0] == 12U && ii->accounts[0] == src && ii->accounts[2] == dst) out = get64(ii->data + 1U);
    }
    trjitt_sim_result_clear(&res);
    return out;
}

/* ---- account states by key ---------------------------------------------------------------------------- */

typedef struct Acct { uint8_t key[32], owner[32]; uint64_t lamports, len; uint8_t *data; uint8_t used, exec; uint64_t rent_epoch; } Acct;
typedef struct Map { Acct *e; size_t cap, n; } Map;

static Acct *map_get(Map *m, const uint8_t key[32], int insert) {
    uint64_t h; memcpy(&h, key + 4, 8); h *= 0x9E3779B97F4A7C15ULL;
    size_t s = (size_t)(h >> 20) & (m->cap - 1U);
    while (m->e[s].used) { if (memcmp(m->e[s].key, key, 32U) == 0) return &m->e[s]; s = (s + 1U) & (m->cap - 1U); }
    if (!insert) return NULL;
    m->e[s].used = 1U; memcpy(m->e[s].key, key, 32U); m->n++;
    return &m->e[s];
}
static void map_set(Map *m, const uint8_t key[32], const uint8_t *owner, uint64_t lamports, const uint8_t *data, uint64_t len, uint64_t rent_epoch, uint8_t exec) {
    Acct *a = map_get(m, key, 1);
    if (lamports == 0ULL) len = 0ULL;
    if (owner) memcpy(a->owner, owner, 32U); else memset(a->owner, 0, 32U);
    a->lamports = lamports; a->rent_epoch = rent_epoch; a->exec = exec;
    if (len > a->len || !a->data) a->data = (uint8_t *)realloc(a->data, len ? (size_t)len : 1U);
    a->len = len;
    if (len) memcpy(a->data, data, (size_t)len);
}
static int map_init(Map *m, size_t want) {
    m->cap = 1024U; while (m->cap < want * 2U) m->cap <<= 1;
    m->n = 0U; m->e = (Acct *)calloc(m->cap, sizeof(Acct));
    return m->e ? 0 : -1;
}

typedef struct Outcome { TrjittSimErr err; uint64_t units, fee; } Outcome;

/* The batch in order: every account a transaction may write is carried to the ones after it. */
static int run_sequential(const World *w, const TrjittSimOptions *opts, Map *state, Outcome *out, uint64_t *exec_ns) {
    TrjittSimWorker *wk = trjitt_sim_worker_new(w->snap);
    static TrjittSimResult res;
    if (!wk) return -1;
    uint8_t (*req)[32] = (uint8_t (*)[32])malloc((size_t)TRJITT_SIM_MAX_TX_ACCOUNTS * 32U);
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    *exec_ns = 0ULL;
    for (size_t i = 0U; i < w->n; i++) {
        const TrjittSimTx *tx = &w->sim_txs[i];
        uint32_t n_req = 0U, n_st = 0U;
        const uint32_t ns = tx->num_required_signatures;
        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            const int wr = a < ns - tx->num_readonly_signed || (a >= ns && a < (uint32_t)tx->static_accounts_len - tx->num_readonly_unsigned);
            if (wr) memcpy(req[n_req++], tx->static_accounts[a], 32U);
            const Acct *c = map_get(state, tx->static_accounts[a], 0);
            if (c) {
                TrjittSimAccountUpdate *u = &st[n_st++];
                u->pubkey = c->key; u->owner = c->owner; u->lamports = c->lamports; u->data = c->data; u->data_len = c->len;
                u->rent_epoch = c->rent_epoch; u->executable = c->exec;
            }
        }
        TrjittSimOptions o = *opts;
        o.requested_accounts = (const uint8_t (*)[32])req; o.requested_accounts_len = n_req;
        const uint64_t t0 = now_ns();
        if (trjitt_sim_transaction_with_state(wk, tx, &o, st, n_st, &res) != 0) return -1;
        *exec_ns += now_ns() - t0;
        out[i].err = res.err; out[i].units = res.units_consumed; out[i].fee = res.fee_lamports;
        for (uint32_t q = 0U; q < res.post_account_count; q++) {
            const TrjittSimAccountPost *pa = &res.post_accounts[q];
            map_set(state, pa->pubkey, pa->exists ? pa->owner : NULL, pa->exists ? pa->lamports : 0ULL, pa->data, pa->data_len, pa->rent_epoch, pa->executable);
        }
        trjitt_sim_result_clear(&res);
    }
    free(req);
    trjitt_sim_worker_free(wk);
    return 0;
}

/* ---- the same transactions on kept paths ----------------------------------------------------------- */

/* The accounts of a transaction as a kept path takes them. */
typedef struct Laid {
    TrjittSimTx        tx;
    TrjittPathAccount  ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t            owner[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    TrjittPathOutcome  out;
    uint8_t          **was, **now;          /* the accounts before the run, and after one that held */
    int                held;
} Laid;
typedef struct Runner { pthread_t th; TrjittPathStore *ps; const Laid *l; size_t n, first; const TrjittSimClock *clock; uint64_t held, bad, ns; } Runner;
static void *runner_main(void *p) {
    Runner *r = (Runner *)p;
    for (int round = 0; round < 8; round++) for (size_t k = 0U; k < r->n; k++) {
        const Laid *l = &r->l[(r->first + k) % r->n];
        TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
        TrjittPathOutcome o;
        if (!l->held) continue;
        for (uint32_t a = 0U; a < l->tx.static_accounts_len; a++) {
            ac[a] = l->ac[a];
            mem_is(&ac[a], (uint8_t *)malloc((size_t)ac[a].data_len + 16U));
            memcpy(MEM(ac[a]), l->was[a], (size_t)ac[a].data_len + 8U);
        }
        const uint64_t t0 = now_ns();
        const int h = trjitt_path_run(r->ps, &l->tx, ac, r->clock, &o);
        r->ns += now_ns() - t0;
        r->held += (uint64_t)h;
        int same = h && o.err.kind == l->out.err.kind && o.err.ix_index == l->out.err.ix_index && o.err.custom_code == l->out.err.custom_code && o.units_consumed == l->out.units_consumed;
        for (uint32_t a = 0U; a < l->tx.static_accounts_len; a++) { same = same && memcmp(MEM(ac[a]), l->now[a], (size_t)ac[a].data_len + 8U) == 0; free(MEM(ac[a])); }
        r->bad += h && !same;       /* one whose path had to make room is executed in full */
    }
    return NULL;
}

/* Returns the number of differences. */
static size_t run_kept(const World *w, const char *elf_dir, const TrjittSimOptions *base, size_t n) {
    TrjittSimOptions o = *base;
    o.lamports_per_signature = UINT64_MAX;
    TrjittPathStore *ps = trjitt_path_store_new(&o, 0U, 0U);
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    struct { uint8_t key[32]; TrjittSimProgram *p; } prog[64];
    uint32_t n_prog = 0U;
    TrjittSimClock clock;
    TrjittSimAccountView cv;
    static const uint8_t CLOCK[32] = { 6, 167, 213, 23, 24, 199, 116, 201, 40, 86, 99, 152, 105, 29, 94, 182, 139, 94, 184, 163, 155, 75, 109, 92, 115, 85, 91, 33, 0, 0, 0, 0 };
    memset(&clock, 0, sizeof(clock));
    if (trjitt_sim_snapshot_get_account(w->snap, CLOCK, &cv) == 0 && cv.data_len >= sizeof(clock)) memcpy(&clock, cv.data, sizeof(clock));
    Map state;
    Laid *l = (Laid *)calloc(n, sizeof(Laid));
    static TrjittSimResult res;
    size_t bad = 0U, held = 0U, held_ok = 0U, recorded = 0U, exhausted = 0U, bails[128] = { 0 }, by_attack[ATTACK_COUNT] = { 0 }, taken_by_attack[ATTACK_COUNT] = { 0 };
    if (!ps || !st || !l || map_init(&state, 8U * n + 1024U) != 0) return 1U;
    Runner live[64];
    const uint32_t nt = env_u("FISSION_KEPT_THREADS", 4U) > 64U ? 64U : env_u("FISSION_KEPT_THREADS", 4U);
    for (size_t i = 0U; i < n; i++) {
        if (i == n / 2U) for (uint32_t t = 0U; t < nt; t++) { live[t] = (Runner){ .ps = ps, .l = l, .n = i, .first = i * t / nt, .clock = &clock }; if (pthread_create(&live[t].th, NULL, runner_main, &live[t]) != 0) return 1U; }
        if (message_shuffled(&w->sim_txs[i], &l[i].tx) != 0) return 1U;
        const TrjittSimTx *tx = &l[i].tx;
        const uint32_t cnt = tx->static_accounts_len;
        TrjittSimAccountUpdate up[TRJITT_SIM_MAX_TX_ACCOUNTS];
        uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
        uint32_t n_req = 0U;
        int twice = 0;
        l[i].was = (uint8_t **)calloc(cnt, sizeof(uint8_t *)); l[i].now = (uint8_t **)calloc(cnt, sizeof(uint8_t *));
        for (uint32_t a = 0U; a < cnt; a++) {
            const uint8_t *key = tx->static_accounts[a];
            for (uint32_t q = 0U; q < a; q++) twice |= memcmp(key, tx->static_accounts[q], 32U) == 0;
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v));
            const Acct *c = map_get(&state, key, 0);
            if (c) { v.lamports = c->lamports; v.data = c->data; v.data_len = c->len; v.executable = c->exec; v.rent_epoch = c->rent_epoch; memcpy(l[i].owner[a], c->owner, 32U); }
            else if (trjitt_sim_snapshot_get_account(w->snap, key, &v) == 0) memcpy(l[i].owner[a], v.owner, 32U);
            if (!v.lamports) { memset(l[i].owner[a], 0, 32U); v.data_len = 0ULL; v.executable = 0U; }
            uint8_t *mem = (uint8_t *)calloc(1U, (size_t)v.data_len + 16U);
            memcpy(mem, &v.lamports, 8U);
            if (v.data_len) memcpy(mem + 8, v.data, (size_t)v.data_len);
            l[i].was[a] = mem;
            l[i].now[a] = (uint8_t *)malloc((size_t)v.data_len + 16U);
            memcpy(l[i].now[a], mem, (size_t)v.data_len + 8U);
            int runs = v.executable != 0U;
            for (uint32_t k = 0U; k < tx->instructions_len; k++) runs |= tx->instructions[k].program_id_index == a;
            TrjittSimProgram *p = NULL;
            if (runs) {
                uint32_t q = 0U;
                while (q < n_prog && memcmp(prog[q].key, key, 32U) != 0) q++;
                if (q == n_prog && n_prog < 64U) {
                    char b58[45], path[1024];
                    trjitt_sim_base58_encode32(key, b58);
                    snprintf(path, sizeof(path), "%s/%s.so", elf_dir, b58);
                    memcpy(prog[q].key, key, 32U); prog[q].p = NULL; n_prog++;
                    FILE *f = fopen(path, "rb");
                    if (f) {
                        fseek(f, 0, SEEK_END);
                        const long len = ftell(f);
                        rewind(f);
                        uint8_t *b = (uint8_t *)malloc((size_t)len);
                        if (b && fread(b, 1, (size_t)len, f) == (size_t)len) (void)trjitt_sim_program_store_get(st, b, (uint64_t)len, LEAN_SVM_MODE_QUICK, &prog[q].p);
                        free(b); fclose(f);
                    }
                }
                p = prog[q].p;
            }
            l[i].ac[a] = (TrjittPathAccount){ .lamports = (uint64_t *)(void *)l[i].now[a], .data = l[i].now[a] + 8, .owner = l[i].owner[a], .data_len = v.data_len, .program = p, .executable = v.executable };
            up[a] = (TrjittSimAccountUpdate){ .pubkey = key, .owner = l[i].owner[a], .lamports = v.lamports, .data = mem + 8, .data_len = v.data_len, .rent_epoch = v.lamports ? v.rent_epoch : 0ULL, .executable = v.executable };
            if (is_writable(tx, a)) memcpy(req[n_req++], key, 32U);
        }
        if (twice) continue;
        TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(w->snap, up, cnt);
        if (!snap || trjitt_sim_snapshot_set_clock(snap, &clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("  no snapshot for transaction %zu\n", i); return bad + 1U; }
        TrjittSimWorker *wk = trjitt_sim_worker_new(snap);
        TrjittSimOptions oo = o;
        oo.requested_accounts = (const uint8_t (*)[32])req; oo.requested_accounts_len = n_req;
        trjitt_sim_result_clear(&res);
        if (trjitt_sim_transaction(wk, tx, &oo, &res) != 0) return bad + 1U;
        l[i].held = trjitt_path_run(ps, tx, l[i].ac, &clock, &l[i].out);
        held += (size_t)l[i].held; held_ok += l[i].held && res.err.kind == TRJITT_SIM_OK;
        exhausted += res.err.kind == TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
        by_attack[w->txs[i].attack]++; taken_by_attack[w->txs[i].attack] += (size_t)l[i].held;
        if (!l[i].held) {
            const int64_t id = trjitt_path_record(ps, snap, tx, l[i].ac);
            if (id < 0) bails[(-id) & 127]++;
            else {
                recorded++;
                l[i].held = trjitt_path_try(ps, (uint32_t)id, tx, l[i].ac, &clock, &l[i].out);
                if (!l[i].held) { bad++; printf("  kept path of transaction %zu does not hold for it\n", i); }
                trjitt_path_publish(ps, (uint32_t)id, 0U);
                if (recorded % 5U == 4U) trjitt_path_drop(ps, (uint32_t)id);       /* it is recorded again when the next one asks for it */
            }
        }
        const TrjittPathOutcome *po = &l[i].out;
        const char *what = NULL;
        if (l[i].held && (po->err.kind != res.err.kind || po->err.ix_index != res.err.ix_index || po->err.custom_code != res.err.custom_code)) what = "outcome";
        else if (l[i].held && po->units_consumed != res.units_consumed) what = "compute units";
        for (uint32_t a = 0U, q = 0U; a < cnt; a++) {
            if (!is_writable(tx, a)) { if (l[i].held && memcmp(l[i].now[a], l[i].was[a], (size_t)l[i].ac[a].data_len + 8U) != 0) what = "a read-only account"; continue; }
            const TrjittSimAccountPost *pa = &res.post_accounts[q++];
            const uint64_t lam = pa->exists ? pa->lamports : 0ULL, len = pa->exists ? pa->data_len : 0ULL;
            map_set(&state, pa->pubkey, pa->exists ? pa->owner : NULL, lam, pa->data, len, pa->rent_epoch, pa->executable);
            if (l[i].held && (memcmp(&lam, l[i].now[a], 8U) != 0 || (lam && (len != l[i].ac[a].data_len || memcmp(pa->owner, l[i].owner[a], 32U) != 0 || (len && memcmp(pa->data, l[i].now[a] + 8, (size_t)len) != 0))))) what = "an account";
        }
        if (what) { bad++; if (bad < 10U) printf("  kept path %u on transaction %zu: %s differs (error %u/%u, %" PRIu64 " units; executed %u/%u, %" PRIu64 ")\n", po->path, i, what, po->err.kind, po->err.ix_index, po->units_consumed, res.err.kind, res.err.ix_index, res.units_consumed); }
        trjitt_sim_worker_free(wk);
        trjitt_sim_snapshot_free(snap);
    }
    printf("kept:      %zu transactions one after the other, %zu on a path recorded before (%zu that succeed), %zu paths recorded, %zu out of units; %zu differ", n, held, held_ok, recorded, exhausted, bad);
    for (uint32_t k = 0U; k < 128U; k++) if (bails[k]) printf("; reason %u: %zu", k, bails[k]);
    printf("\n");
    for (uint32_t a = 1U; a < ATTACK_COUNT; a++) if (by_attack[a]) printf("  attack on kept paths: %-32s %5zu sent, %5zu on a path of another\n", ATTACK_NAME[a], by_attack[a], taken_by_attack[a]);
    uint64_t beside = 0ULL, beside_bad = 0ULL;
    for (uint32_t t = 0U; t < nt; t++) { pthread_join(live[t].th, NULL); beside += live[t].held; beside_bad += live[t].bad; }
    printf("           %u threads while the second half was recorded: %" PRIu64 " runs held, %" PRIu64 " differ\n", nt, beside, beside_bad);
    bad += (size_t)beside_bad;
    Runner r[64];
    uint64_t together = 0ULL, wrong = 0ULL, ns = 0ULL;
    const uint64_t t0 = now_ns();
    for (uint32_t t = 0U; t < nt; t++) { r[t] = (Runner){ .ps = ps, .l = l, .n = n, .first = n * t / nt, .clock = &clock }; if (pthread_create(&r[t].th, NULL, runner_main, &r[t]) != 0) return bad + 1U; }
    for (uint32_t t = 0U; t < nt; t++) { pthread_join(r[t].th, NULL); together += r[t].held; wrong += r[t].bad; ns += r[t].ns; }
    TrjittPathStats ks;
    trjitt_path_stats(ps, &ks);
    printf("           %u threads on the same store: %" PRIu64 " runs held in %.1f ms, %.2f us each, %" PRIu64 " differ; %.2f tapes tried a run\n", nt, together, (double)(now_ns() - t0) / 1e6, together ? (double)ns / 1e3 / (double)together : 0.0, wrong, ks.n_held ? (double)ks.n_tried / (double)ks.n_held : 0.0);
    trjitt_path_store_free(ps);
    return bad + (size_t)wrong;
}

/* The same for the first `n` transactions with a snapshot derived per transaction, compared with
 * `out` and with nothing shared with the carrying above but the engine. Returns mismatches. */
static size_t check_with_derived_snapshots(const World *w, const TrjittSimOptions *opts, const Outcome *out, size_t n) {
    TrjittSimSnapshot *cur = w->snap;
    TrjittSimWorker *wk = trjitt_sim_worker_new(cur);
    static TrjittSimResult res;
    size_t bad = 0U;
    uint8_t (*req)[32] = (uint8_t (*)[32])malloc((size_t)TRJITT_SIM_MAX_TX_ACCOUNTS * 32U);
    TrjittSimAccountUpdate ch[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (size_t i = 0U; i < n && wk; i++) {
        const TrjittSimTx *tx = &w->sim_txs[i];
        uint32_t n_req = 0U;
        const uint32_t ns = tx->num_required_signatures;
        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            if (a < ns - tx->num_readonly_signed || (a >= ns && a < (uint32_t)tx->static_accounts_len - tx->num_readonly_unsigned)) memcpy(req[n_req++], tx->static_accounts[a], 32U);
        }
        TrjittSimOptions o = *opts;
        o.requested_accounts = (const uint8_t (*)[32])req; o.requested_accounts_len = n_req;
        if (trjitt_sim_transaction(wk, tx, &o, &res) != 0) { bad++; break; }
        if (res.err.kind != out[i].err.kind || res.err.custom_code != out[i].err.custom_code || res.units_consumed != out[i].units) bad++;
        for (uint32_t q = 0U; q < res.post_account_count; q++) {
            const TrjittSimAccountPost *pa = &res.post_accounts[q];
            ch[q].pubkey = pa->pubkey; ch[q].owner = pa->owner; ch[q].lamports = pa->exists ? pa->lamports : 0ULL;
            ch[q].data = pa->data; ch[q].data_len = pa->data_len; ch[q].rent_epoch = pa->rent_epoch; ch[q].executable = pa->executable;
        }
        TrjittSimSnapshot *next = trjitt_sim_snapshot_derive_delta(cur, ch, res.post_account_count);
        trjitt_sim_result_clear(&res);
        if (!next || trjitt_sim_snapshot_seal(next) != 0 || trjitt_sim_worker_bind_snapshot(wk, next) != 0) { bad++; break; }
        if (cur != w->snap) trjitt_sim_snapshot_free(cur);
        cur = next;
    }
    if (wk) trjitt_sim_worker_free(wk);
    if (cur != w->snap) trjitt_sim_snapshot_free(cur);
    free(req);
    return bad;
}

/* The reduce problem as a file (gpu/pool_fission/README.md has the layout): digests, parameters,
 * shapes and the shared bytes before Phase 2, with what Phase 2 made of them. */
static void wr(FILE *f, const void *p, size_t n) {
    static const uint8_t zero[8] = { 0 };
    if (n) fwrite(p, 1U, n, f);
    if (n & 7U) fwrite(zero, 1U, 8U - (n & 7U), f);
}
static int dump_reduce(const char *path, const TrjittFissionBatch *b, size_t n_tx, const uint8_t *arena0, size_t arena_len) {
    FILE *f = fopen(path, "wb");
    if (!f) return -1;
    size_t n_dig = 0U, n_par = 0U, n_ow = 0U, alen = 0U;
    const TrjittPoolDigest *dg = trjitt_fission_digests(b, &n_dig);
    const uint64_t *par = trjitt_fission_params(b, &n_par);
    const uint64_t *ow = trjitt_fission_out_words(b, &n_ow);
    const uint8_t *arena = trjitt_fission_arena(b, &alen);
    const TrjittFissionOut *outs = trjitt_fission_outs(b);
    const uint32_t n_sh = trjitt_fission_shape_count(b);
    const uint64_t hdr[6] = { n_tx, n_dig, n_sh, n_par, arena_len, n_ow };
    wr(f, "FXDUMP01", 8U);
    wr(f, hdr, sizeof(hdr));
    wr(f, dg, n_dig * sizeof(TrjittPoolDigest));
    wr(f, par, n_par * 8U);
    wr(f, arena0, arena_len);
    wr(f, arena, alen);
    uint32_t *col = (uint32_t *)malloc((n_tx + 1U) * 4U);
    for (size_t i = 0U; i < n_tx; i++) col[i] = outs[i].taken;
    wr(f, col, n_tx * 4U);
    for (size_t i = 0U; i < n_tx; i++) col[i] = outs[i].out_off;
    wr(f, col, n_tx * 4U);
    free(col);
    wr(f, ow, n_ow * 8U);
    for (uint32_t s = 0U; s < n_sh; s++) {
        const TrjittFissionShape *sh = trjitt_fission_shape(b, s);
        const uint32_t h[12] = { sh->n_params, sh->n_consts, sh->n_ops, sh->n_values, sh->n_loads, sh->n_guards, sh->n_stores,
                                 sh->n_calls, sh->klass, sh->members, 0U, 0U };
        wr(f, h, sizeof(h));
        wr(f, sh->consts, (size_t)sh->n_consts * 8U);
        wr(f, sh->ops, (size_t)sh->n_ops * sizeof(TrjittFissionOp));
    }
    return fclose(f);
}

static const char *bail_name(uint32_t b) {
    static const char *const N[] = { "none", "tape", "foreign-write", "shared-meta", "poison", "lookup-table", "builtin", "params", "outs", "engine", "alias", "not-here", "too-few", "asked", "rent", "contradicted" };
    return b < sizeof(N) / sizeof(N[0]) ? N[b] : "?";
}

/* pool_fission_conformance --replay ELF_DIR REPS FIXTURE.bin...
 *
 * Any captured transaction, whatever its programs: a batch of REPS copies of it on its own
 * snapshot, so that every copy after the first sees what the ones before it left (every account
 * it may write is shared). In order and through fission; one line per fixture:
 *
 *     replay,<fixture>,<same|DIFFERENT|error>,<copies that succeed in order>,<on a recorded path>,<executed in full>,<reason the first had no path>,<shapes>,<operations per tape>
 */
static int replay_main(int argc, char **argv) {
    const char *elf_dir = argv[2];
    const size_t reps = (size_t)strtoull(argv[3], NULL, 10);
    int bad_any = 0;
    for (int f = 4; f < argc; f++) {
        const char *base = strrchr(argv[f], '/');
        base = base ? base + 1 : argv[f];
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], elf_dir, LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("replay,%s,error,0,0,0,load,0,0\n", base); continue; }
        World w;
        memset(&w, 0, sizeof(w));
        w.snap = fix.snapshot; w.n = reps;
        w.sim_txs = (TrjittSimTx *)calloc(reps, sizeof(TrjittSimTx));
        for (size_t i = 0U; i < reps; i++) w.sim_txs[i] = fix.tx;
        TrjittSimOptions opts;
        memset(&opts, 0, sizeof(opts));
        opts.replace_recent_blockhash = 1U;
        opts.default_cu_limit = fix.default_cu_limit;
        opts.lamports_per_signature = UINT64_MAX;       /* the capture is taken after fee collection */
        Map ref;
        Outcome *ro = (Outcome *)calloc(reps, sizeof(Outcome));
        uint64_t seq_ns = 0ULL;
        TrjittFissionOptions fo;
        memset(&fo, 0, sizeof(fo));
        fo.threads = 1U; fo.max_paths = env_u("FISSION_PATHS", 3U); fo.min_members = 1U; fo.native = env_u("FISSION_NATIVE", 0U); fo.sim = opts;
        TrjittFissionBatch *b = NULL;
        int rc = 1;
        if (map_init(&ref, 64U * reps + 1024U) == 0 && ro && run_sequential(&w, &opts, &ref, ro, &seq_ns) == 0 &&
            (b = trjitt_fission_new(w.snap, w.sim_txs, reps, &fo)) != NULL && trjitt_fission_extract(b) == 0) {
            int rounds = 0;
            do { if (trjitt_fission_reduce(b) != 0) { rc = -1; break; } rc = trjitt_fission_post(b); } while (rc == 1 && ++rounds < 8);
        } else rc = -1;
        if (rc != 0) { printf("replay,%s,error,0,0,0,engine,0,0\n", base); bad_any = 1; continue; }
        TrjittFissionStats st;
        trjitt_fission_stats(b, &st);
        const TrjittFissionTxResult *fr = trjitt_fission_results(b);
        size_t bad = 0U, ok_seq = 0U;
        for (size_t i = 0U; i < reps; i++) {
            ok_seq += (ro[i].err.kind == TRJITT_SIM_OK);
            bad += !(fr[i].err.kind == ro[i].err.kind && fr[i].err.ix_index == ro[i].err.ix_index &&
                     fr[i].err.custom_code == ro[i].err.custom_code && fr[i].units_consumed == ro[i].units);
        }
        Map fm;
        const TrjittSimAccountUpdate *ch = NULL;
        const size_t n_ch = trjitt_fission_changed_accounts(b, &ch);
        if (map_init(&fm, n_ch + 1024U) != 0) return 2;
        for (size_t k = 0U; k < n_ch; k++) map_set(&fm, ch[k].pubkey, ch[k].lamports ? ch[k].owner : NULL, ch[k].lamports, ch[k].data, ch[k].data_len, ch[k].rent_epoch, ch[k].executable);
        for (uint32_t a = 0U; a < fix.tx.static_accounts_len; a++) {
            const uint8_t *key = fix.tx.static_accounts[a];
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v));
            Acct init = { 0 };
            if (trjitt_sim_snapshot_get_account(w.snap, key, &v) == 0) { memcpy(init.owner, v.owner, 32U); init.lamports = v.lamports; init.len = v.data_len; init.data = (uint8_t *)(uintptr_t)v.data; }
            const Acct *r = map_get(&ref, key, 0), *g = map_get(&fm, key, 0);
            if (!r) r = &init;
            if (!g) g = &init;
            const int rl = r->lamports != 0ULL, gl = g->lamports != 0ULL;
            if (rl != gl || (rl && (r->lamports != g->lamports || r->len != g->len || memcmp(r->owner, g->owner, 32U) != 0 ||
                                    (r->len && memcmp(r->data, g->data, (size_t)r->len) != 0)))) bad++;
        }
        bad += (st.native_mismatches != 0ULL);
        uint32_t why = 0U;
        for (uint32_t k = 1U; k < TRJITT_FISSION_BAIL_COUNT; k++) if (st.n_bail[k]) why = k;
        const uint64_t taped = st.n_path0 + st.n_alt;
        printf("replay,%s,%s,%zu,%" PRIu64 ",%" PRIu64 ",%s,%" PRIu64 ",%.0f\n", base, bad ? "DIFFERENT" : "same", ok_seq,
               st.n_path0 + st.n_alt + st.n_noop, st.n_fallback, bail_name(why), st.n_shapes, taped ? (double)st.ops_evaluated / (double)taped : 0.0);
        bad_any |= (bad != 0U);
        trjitt_fission_free(b);
        free(w.sim_txs); free(ro);
        trjitt_sim_loaded_fixture_free(&fix);
    }
    return bad_any;
}

int main(int argc, char **argv) {
    if (argc >= 5 && strcmp(argv[1], "--replay") == 0) return replay_main(argc, argv);
    if (argc < 4) { fprintf(stderr, "usage: pool_fission_conformance ELF_DIR SELL.bin BUY.bin [N]\n       pool_fission_conformance --replay ELF_DIR REPS FIXTURE.bin...\n"); return 2; }
    const size_t n = (argc > 4) ? (size_t)strtoull(argv[4], NULL, 10) : 16384U;
    rng_state = env_u("FISSION_SEED", 1U);
    setvbuf(stdout, NULL, _IOLBF, 0);

    uint32_t cpus[64], n_cpus = 0U;
    if (getenv("FISSION_CPUS")) {
        char buf[256];
        snprintf(buf, sizeof(buf), "%s", getenv("FISSION_CPUS"));
        for (char *tok = strtok(buf, ","); tok && n_cpus < 64U; tok = strtok(NULL, ",")) cpus[n_cpus++] = (uint32_t)strtoul(tok, NULL, 10);
    }
    if (n_cpus) { cpu_set_t set; CPU_ZERO(&set); CPU_SET(cpus[0], &set); (void)sched_setaffinity(0, sizeof(set), &set); }

    Template sell, buy;
    if (template_load(&sell, argv[2], argv[1], 0) != 0 || template_load(&buy, argv[3], argv[1], 1) != 0) { fprintf(stderr, "cannot load the fixtures\n"); return 2; }
    /* the templates' own accounts sit at the addresses derived here */
    uint8_t chk[32];
    ata_address(&sell, sell.user_key, 0, chk);
    int derive_ok = memcmp(chk, sell.fix.tx.static_accounts[sell.user_base], 32U) == 0;
    ata_address(&buy, buy.user_key, 1, chk);
    derive_ok &= memcmp(chk, buy.fix.tx.static_accounts[buy.user_quote], 32U) == 0;
    if (buy.user_vol != 0xFFU) { vol_address(&buy, buy.user_key, chk); derive_ok &= memcmp(chk, buy.fix.tx.static_accounts[buy.user_vol], 32U) == 0; }
    printf("templates: sell %u accounts / %u instructions, buy %u / %u; derived addresses %s\n",
           sell.fix.tx.static_accounts_len, sell.fix.tx.instructions_len, buy.fix.tx.static_accounts_len, buy.fix.tx.instructions_len,
           derive_ok ? "match the captured ones" : "DO NOT match the captured ones");
    if (!derive_ok) return 2;
    {
        const uint64_t keep = rng_state;
        const size_t cases = env_u("FISSION_PDA_CASES", 20000U), bad = check_pda_solver(cases);
        rng_state = keep;
        printf("address solver: %zu of %zu derivations differ from the search\n", bad, cases);
        if (bad) return 1;
    }

    World w;
    const size_t wallets = env_u("FISSION_WALLETS", 0U);
    if (world_build(&w, &sell, &buy, n, env_u("FISSION_BUY_PCT", 50U), env_u("FISSION_BROKE_PCT", 3U), wallets,
                    env_u("FISSION_ADVERSARIAL", 0U), (int)env_u("FISSION_OWN_PAYER", 0U)) != 0) { fprintf(stderr, "cannot build the world\n"); return 2; }

    TrjittSimOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.replace_recent_blockhash = 1U;
    opts.default_cu_limit = sell.fix.default_cu_limit;
    opts.lamports_per_signature = env_u("FISSION_FEE", 1U) ? 0ULL : UINT64_MAX;

    /* snipes: a minimum output equal to what the initial state would pay */
    const uint32_t snipe_pct = env_u("FISSION_SNIPE_PCT", 40U);
    size_t n_snipe = 0U, n_broke = 0U, n_buy = 0U;
    {
        TrjittSimWorker *wk = trjitt_sim_worker_new(w.snap);
        for (size_t i = 0U; i < n; i++) {
            Tx *t = &w.txs[i];
            n_buy += t->is_buy; n_broke += t->broke;
            if (t->broke || (rng() % 100ULL) >= snipe_pct || w.sim_txs[i].static_accounts_len != (t->is_buy ? &buy : &sell)->fix.tx.static_accounts_len) continue;
            const uint64_t out = quote_out(wk, &w, i, t->is_buy ? &buy : &sell, &opts);
            if (!out) continue;
            put64(t->swap_data + 16U, out);
            t->snipe = 1U; n_snipe++;
        }
        trjitt_sim_worker_free(wk);
    }
    if (env_u("FISSION_LIMITS", 0U)) {
        TrjittSimWorker *wk = trjitt_sim_worker_new(w.snap);
        static TrjittSimResult lr;
        for (size_t i = 0U; i < n; i++) {
            TrjittSimTx *t = &w.sim_txs[i];
            t->host_rules = TRJITT_SIM_HOST_LIMITS; t->heap_bytes = 32768U; t->cu_limit = 1400000U;
            if (!env_u("FISSION_FEE", 1U)) t->host_rules |= TRJITT_SIM_HOST_FEE;
            trjitt_sim_result_clear(&lr);
            if (i % 4U == 0U && trjitt_sim_transaction(wk, t, &opts, &lr) == 0 && lr.units_consumed > 64ULL) t->cu_limit = (uint32_t)lr.units_consumed + (uint32_t)(sm64(&attack_state) % 129ULL) - 64U;
            else t->cu_limit = 150000U + (uint32_t)(sm64(&attack_state) % 1250000ULL);
        }
        trjitt_sim_worker_free(wk);
    }
    /* the messages the engine gets, where they are not the ones executed in order */
    const TrjittSimTx *given = w.sim_txs;
    if (env_u("FISSION_V0", 0U)) {
        TrjittSimTx *v0 = (TrjittSimTx *)malloc(n * sizeof(TrjittSimTx));
        static uint8_t table[256][32];
        uint8_t alt[32];
        uint32_t n_table = 0U;
        memset(alt, 0xA1, 32U);
        if (!v0) return 2;
        for (size_t i = 0U; i < n; i++) {
            v0[i] = w.sim_txs[i];
            if (sm64(&attack_state) % 100ULL < env_u("FISSION_V0", 0U) && v0[i].static_accounts_len == (w.txs[i].is_buy ? &buy : &sell)->fix.tx.static_accounts_len && message_v0(&w.sim_txs[i], w.txs[i].is_buy ? &buy : &sell, alt, table, &n_table, &v0[i]) != 0) { fprintf(stderr, "cannot write a v0 message\n"); return 2; }
        }
        TrjittSimSnapshot *with = trjitt_sim_snapshot_derive_delta(w.snap, NULL, 0U);
        if (!with || trjitt_sim_snapshot_add_alt(with, alt, (const uint8_t (*)[32])table, n_table) != 0 || trjitt_sim_snapshot_seal(with) != 0) { fprintf(stderr, "cannot add the lookup table\n"); return 2; }
        w.snap = with; given = v0;
        printf("messages:  %u%% of version 0, with a lookup table of %u addresses\n", env_u("FISSION_V0", 0U), n_table);
    }
    printf("batch: %zu transactions on one pool: %zu buys, %zu sells; %zu with a minimum output at the initial price, %zu from users who cannot pay\n",
           n, n_buy, n - n_buy, n_snipe, n_broke);
    if (wallets) printf("       sent by %zu wallets, each buying and selling from its own accounts\n", wallets);
    else printf("       every transaction from a user of its own%s\n", env_u("FISSION_OWN_PAYER", 0U) ? ", who pays its fee" : "");

    /* reference */
    Map ref;
    Outcome *ref_out = (Outcome *)calloc(n, sizeof(Outcome));
    uint64_t seq_ns = 0ULL;
    if (map_init(&ref, 8U * n + 1024U) != 0 || !ref_out || run_sequential(&w, &opts, &ref, ref_out, &seq_ns) != 0) { fprintf(stderr, "reference failed\n"); return 2; }
    size_t ref_ok = 0U, ref_slip = 0U, ref_other = 0U;
    for (size_t i = 0U; i < n; i++) {
        if (ref_out[i].err.kind == TRJITT_SIM_OK) ref_ok++;
        else if (w.txs[i].snipe) ref_slip++;
        else ref_other++;
    }
    {
        /* what the failures are */
        struct { TrjittSimErr e; size_t n; } hist[12];
        uint32_t nh = 0U;
        for (size_t i = 0U; i < n; i++) {
            if (ref_out[i].err.kind == TRJITT_SIM_OK) continue;
            uint32_t k = 0U;
            for (; k < nh; k++) if (memcmp(&hist[k].e, &ref_out[i].err, sizeof(TrjittSimErr)) == 0) break;
            if (k == nh) { if (nh == 12U) continue; hist[nh].e = ref_out[i].err; hist[nh].n = 0U; nh++; }
            hist[k].n++;
        }
        for (uint32_t k = 0U; k < nh; k++) printf("  %zu transactions fail with error %u at instruction %u (custom %u)\n", hist[k].n, hist[k].e.kind, hist[k].e.ix_index, hist[k].e.custom_code);
        if (getenv("FISSION_LOG_TX")) {
            static TrjittSimResult lr;
            TrjittSimOptions lo = opts;
            lo.collect_logs = 1U;
            TrjittSimWorker *wk = trjitt_sim_worker_new(w.snap);
            const size_t li = env_u("FISSION_LOG_TX", 0U) % n;
            (void)trjitt_sim_transaction(wk, &w.sim_txs[li], &lo, &lr);
            printf("  transaction %zu alone on the initial state: error %u at instruction %u (custom %u), %" PRIu64 " units\n", li, lr.err.kind, lr.err.ix_index, lr.err.custom_code, lr.units_consumed);
            for (uint32_t l = 0U; l < lr.log_count; l++) printf("    %s\n", lr.logs[l]);
            trjitt_sim_result_clear(&lr);
            trjitt_sim_worker_free(wk);
        }
    }
    const size_t n_derived = (n < 256U) ? n : 256U;
    const size_t derived_bad = check_with_derived_snapshots(&w, &opts, ref_out, n_derived);
    printf("in order:  %.1f ms executing (%.0f swaps/s, %.1f us each); %zu succeed, %zu snipes fail, %zu other failures; first %zu agree with per-transaction snapshots: %s\n",
           (double)seq_ns / 1e6, (double)n * 1e9 / (double)seq_ns, (double)seq_ns / 1e3 / (double)n, ref_ok, ref_slip, ref_other,
           n_derived, derived_bad ? "NO" : "yes");

    const size_t n_kept = env_u("FISSION_KEPT", 0U) < n ? env_u("FISSION_KEPT", 0U) : n;
    const size_t kept_bad = n_kept ? run_kept(&w, argv[1], &opts, n_kept) : 0U;

    /* fission */
    TrjittFissionOptions fo;
    memset(&fo, 0, sizeof(fo));
    fo.threads = env_u("FISSION_THREADS", 1U);
    fo.cpus = n_cpus ? cpus : NULL; fo.n_cpus = n_cpus;
    fo.max_paths = env_u("FISSION_PATHS", 32U);
    fo.native = env_u("FISSION_NATIVE", 0U);
    /* a reduce problem for another reducer should have a path for everything that can have one */
    fo.min_members = env_u("FISSION_MIN_MEMBERS", getenv("FISSION_DUMP") ? 1U : 0U);
    fo.sim = opts;
    fo.native_division = env_u("FISSION_INTRINSICS", 0U);
    static Host host;
    host.snap = w.snap; host.txs = given; host.sim = opts; host.doubt = (int)env_u("FISSION_DOUBT", 0U);
    fo.certify = env_u("FISSION_CERTIFY", 0U);
    if (fo.certify) { fo.execute = host_execute; fo.execute_user = &host; }
    static Helper helper[256];
    if (env_u("FISSION_EXTERNAL", 0U)) fo.external_threads = 1U;
    TrjittFissionBatch *b = NULL;
    if (fo.external_threads) {
        b = trjitt_fission_new(NULL, NULL, 0U, &fo);
        if (!b) return 2;
        /* let the threads in and out once before the batch */
        for (int k = 0; k < 2; k++) {
            trjitt_fission_open(b);
            for (uint32_t t = 1U; t < fo.threads; t++) { helper[t] = (Helper){ b, t, 0 }; if (pthread_create(&helper[t].th, NULL, helper_main, &helper[t]) != 0) return 2; }
            if (k == 0) { trjitt_fission_close(b); for (uint32_t t = 1U; t < fo.threads; t++) pthread_join(helper[t].th, NULL); }
        }
    } else if (env_u("FISSION_WARM", 0U)) {
        /* an engine that has run batches before: this one, whose data is then driven out of the caches */
        b = trjitt_fission_new(w.snap, given, n, &fo);
        for (uint32_t k = env_u("FISSION_WARM", 0U); k > 0U; k--) {
            int rr = -1;
            if (!b || trjitt_fission_extract(b) != 0) { fprintf(stderr, "warming batch failed\n"); return 2; }
            for (int r = 0; r < 8 && rr != 0; r++) { if (trjitt_fission_reduce(b) != 0) break; rr = trjitt_fission_post(b); }
            if (rr != 0) { fprintf(stderr, "warming batch failed\n"); return 2; }
            if (k > 1U && trjitt_fission_rebind(b, w.snap, given, n) != 0) { fprintf(stderr, "cannot take up the next batch\n"); return 2; }
        }
        const size_t big = (size_t)256U << 20;
        uint8_t *flush = (uint8_t *)malloc(big);
        if (flush) { memset(flush, 1, big); for (size_t k = 0U; k < big; k += 64U) rng_state += flush[k] - 1U; free(flush); }
    }
    const uint64_t f0 = now_ns();
    if (!b) b = trjitt_fission_new(w.snap, given, n, &fo);
    else if (trjitt_fission_rebind(b, w.snap, given, n) != 0) b = NULL;
    if (!b) { fprintf(stderr, "cannot create the batch\n"); return 2; }
    const uint64_t f1 = now_ns();
    if (trjitt_fission_extract(b) != 0) { fprintf(stderr, "extraction failed\n"); return 2; }
    const uint64_t f2 = now_ns();
    size_t arena_len = 0U;
    const uint8_t *arena_before = trjitt_fission_arena(b, &arena_len);
    uint8_t *arena0 = (uint8_t *)malloc(arena_len + 8U);
    if (!arena0) return 2;
    memcpy(arena0, arena_before, arena_len);
    int rounds = 0, rc;
    uint64_t reduce_total = 0ULL, post_total = 0ULL;
    TrjittFissionStats st;
    do {
        if (trjitt_fission_reduce(b) != 0) { fprintf(stderr, "reduction failed\n"); return 2; }
        host.confirming = 1;
        rc = trjitt_fission_post(b);
        host.confirming = 0;
        trjitt_fission_stats(b, &st);
        reduce_total += st.reduce_ns; post_total += st.post_ns;
        rounds++;
    } while (rc == 1 && rounds < 64);
    if (fo.external_threads) { trjitt_fission_close(b); for (uint32_t t = 1U; t < fo.threads; t++) pthread_join(helper[t].th, NULL); }
    if (rc != 0) { fprintf(stderr, "post failed (%d)\n", rc); return 2; }
    const uint64_t f3 = now_ns();

    /* compare */
    const TrjittFissionTxResult *fr = trjitt_fission_results(b);
    size_t bad_tx = 0U, shown = 0U;
    for (size_t i = 0U; i < n; i++) {
        if (fr[i].err.kind == ref_out[i].err.kind && fr[i].err.ix_index == ref_out[i].err.ix_index &&
            fr[i].err.custom_code == ref_out[i].err.custom_code && fr[i].units_consumed == ref_out[i].units &&
            fr[i].fee_lamports == ref_out[i].fee) continue;
        bad_tx++;
        if (shown++ < 8U) {
            printf("  transaction %zu (%s%s%s, how %u path %u): error %u/%u/%u units %" PRIu64 " fee %" PRIu64 "; in order: %u/%u/%u units %" PRIu64 " fee %" PRIu64 "\n",
                   i, w.txs[i].is_buy ? "buy" : "sell", w.txs[i].snipe ? ", snipe" : "", w.txs[i].broke ? ", cannot pay" : "", fr[i].how, fr[i].path,
                   fr[i].err.kind, fr[i].err.ix_index, fr[i].err.custom_code, fr[i].units_consumed, fr[i].fee_lamports,
                   ref_out[i].err.kind, ref_out[i].err.ix_index, ref_out[i].err.custom_code, ref_out[i].units, ref_out[i].fee);
        }
    }
    for (uint32_t a = 1U; a < ATTACK_COUNT; a++) {
        size_t total = 0U, ok = 0U, taped = 0U, differ = 0U;
        for (size_t i = 0U; i < n; i++) {
            if (w.txs[i].attack != a) continue;
            total++; ok += (ref_out[i].err.kind == TRJITT_SIM_OK); taped += (fr[i].how == TRJITT_FISSION_HOW_PATH);
            differ += !(fr[i].err.kind == ref_out[i].err.kind && fr[i].err.ix_index == ref_out[i].err.ix_index &&
                        fr[i].err.custom_code == ref_out[i].err.custom_code && fr[i].units_consumed == ref_out[i].units && fr[i].fee_lamports == ref_out[i].fee);
        }
        if (total) printf("  attack: %-32s %6zu sent, %6zu succeed in order, %6zu on a recorded path, %zu differ\n", ATTACK_NAME[a], total, ok, taped, differ);
    }
    Map fm;
    const TrjittSimAccountUpdate *ch = NULL;
    const size_t n_ch = trjitt_fission_changed_accounts(b, &ch);
    if (map_init(&fm, n_ch + 1024U) != 0) return 2;
    for (size_t k = 0U; k < n_ch; k++) map_set(&fm, ch[k].pubkey, ch[k].lamports ? ch[k].owner : NULL, ch[k].lamports, ch[k].data, ch[k].data_len, ch[k].rent_epoch, ch[k].executable);
    size_t bad_acct = 0U, n_acct = 0U, n_bytes = 0U;
    Map seen;
    if (map_init(&seen, 8U * n + 1024U) != 0) return 2;
    shown = 0U;
    for (size_t i = 0U; i < n; i++) {
        const TrjittSimTx *tx = &w.sim_txs[i];
        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            const uint8_t *key = tx->static_accounts[a];
            if (map_get(&seen, key, 0)) continue;
            (void)map_get(&seen, key, 1);
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v));
            const int in_snap = trjitt_sim_snapshot_get_account(w.snap, key, &v) == 0;
            Acct init = { 0 };
            if (in_snap) { memcpy(init.owner, v.owner, 32U); init.lamports = v.lamports; init.len = v.data_len; init.data = (uint8_t *)(uintptr_t)v.data; }
            const Acct *r = map_get(&ref, key, 0), *f = map_get(&fm, key, 0);
            if (!r) r = &init;
            if (!f) f = &init;
            n_acct++;
            const int r_live = r->lamports != 0ULL, f_live = f->lamports != 0ULL;
            int same = (r_live == f_live);
            if (same && r_live) {
                same = r->lamports == f->lamports && r->len == f->len && memcmp(r->owner, f->owner, 32U) == 0 &&
                       (r->len == 0ULL || memcmp(r->data, f->data, (size_t)r->len) == 0);
                n_bytes += (size_t)r->len;
            }
            if (same) continue;
            bad_acct++;
            if (shown++ < 8U) {
                char b58[45];
                trjitt_sim_base58_encode32(key, b58);
                size_t at = 0U;
                while (r_live && f_live && at < r->len && at < f->len && r->data[at] == f->data[at]) at++;
                printf("  account %s (transaction %zu, index %u): lamports %" PRIu64 " / in order %" PRIu64 ", %" PRIu64 " / %" PRIu64 " bytes, first data difference at %zu\n",
                       b58, i, a, f->lamports, r->lamports, f->len, r->len, at);
            }
        }
    }

    const uint64_t e2e = f3 - f1;
    printf("fission:   %u threads, %" PRIu64 " families of %" PRIu64 " classes, %" PRIu64 " shared accounts (%" PRIu64 " bytes, %" PRIu64 " written), %" PRIu64 " shapes, %" PRIu64 " digests\n",
           fo.threads, st.n_families, st.n_classes, st.n_hot, st.hot_bytes, st.written_bytes, st.n_shapes, st.n_digests);
    printf("  phase 1  %9.3f ms: %.3f grouping, %.3f slicing, %.3f folding (of it %.3f checking members, %.3f deriving addresses, %.3f generating code; %" PRIu64 " rounds, %" PRIu64 " refolds) (%.2f us per transaction per thread)\n",
           (double)(f2 - f1) / 1e6, (double)st.group_ns / 1e6, (double)st.extract_ns / 1e6, (double)st.fold_ns / 1e6, (double)st.admit_ns / 1e6, (double)st.derive_ns / 1e6, (double)st.build_ns / 1e6, st.n_rounds, st.n_refolds,
           (double)(f2 - f1) * fo.threads / 1e3 / (double)n);
    printf("           %" PRIu64 " transactions sliced: %" PRIu64 " instructions, %.1f%% on symbolic values; %" PRIu64 " address derivations checked; %" PRIu64 " tapes and callees native, %" PRIu64 " bytes\n",
           st.n_slices, st.insns, st.insns ? 100.0 * (double)st.tainted_insns / (double)st.insns : 0.0, st.n_derivations, st.n_native, st.code_bytes);
    printf("  phase 2  %9.3f ms on one thread: %" PRIu64 " on their first path, %" PRIu64 " on another recorded path, %" PRIu64 " independent of shared bytes, %" PRIu64 " settled in phase 1 (%.3f ms there), %" PRIu64 " executed in full (%.3f ms)\n",
           (double)reduce_total / 1e6, st.n_path0, st.n_alt, st.n_noop, st.n_settled, (double)st.settle_ns / 1e6, st.n_fallback, (double)st.fallback_ns / 1e6);
    {
        const uint64_t taped = st.n_path0 + st.n_alt;
        const double tape_ns = (double)(st.reduce_ns - st.fallback_ns);
        printf("           %.1f ns per transaction on a recorded path (%.1f operations each, %" PRIu64 " calls re-run, %" PRIu64 " divisions native, %" PRIu64 " paths tried that did not hold)%s\n",
               taped ? tape_ns / (double)(taped + st.n_noop) : 0.0, taped ? (double)st.ops_evaluated / (double)taped : 0.0,
               st.calls_replayed, st.calls_native, st.guard_misses, st.fold_invalidated ? "; a full execution changed what folds relied on" : "");
    }
    printf("  phase 3  %9.3f ms (%d reduce/post round%s)\n", (double)post_total / 1e6, rounds, rounds == 1 ? "" : "s");
    for (uint32_t k = 1U; k < TRJITT_FISSION_BAIL_COUNT; k++) if (st.n_bail[k]) printf("  no recorded path: %" PRIu64 " transactions (%s)\n", st.n_bail[k], bail_name(k));
    printf("  end to end %.1f ms after setup (%.1f ms): %.0f swaps/s, %.2fx the in-order execution; the in-order critical section went from %.1f us to %.3f us per swap\n",
           (double)e2e / 1e6, (double)(f1 - f0) / 1e6, (double)n * 1e9 / (double)e2e, (double)seq_ns / (double)e2e,
           (double)seq_ns / 1e3 / (double)n, (double)reduce_total / 1e3 / (double)n);
    size_t bad_tag = 0U;
    if (fo.certify) {
        for (size_t i = 0U; i < n; i++) {
            const size_t by = (size_t)fr[i].tag - 1U;       /* whose run decided it */
            bad_tag += by >= n || ((fr[i].how == TRJITT_FISSION_HOW_FALLBACK || fo.certify == 2U) ? by != i : (fr[by].path != fr[i].path || fr[by].err.kind != fr[i].err.kind));
        }
        printf("  confirmed by the caller: %" PRIu64 " runs, %" PRIu64 " contradicted, %.3f ms; %" PRIu64 " calls in all; %zu results with a wrong tag\n", st.n_certified, st.n_contradicted, (double)st.certify_ns / 1e6, host.calls, bad_tag);
        if (host.doubt && !st.n_contradicted) { printf("  the denials went unnoticed\n"); bad_tag++; }
    }
    if (fo.native_division) {
        TrjittFissionCallee cl[16];
        const uint32_t nc = trjitt_fission_callees(b, cl, 16U);
        for (uint32_t c = 0U; c < nc && c < 16U; c++)
            printf("  callee at pc %" PRIu64 " of ELF %02x%02x%02x%02x..: %" PRIu64 " sites, %s\n", cl[c].entry_pc, cl[c].elf_sha256[0], cl[c].elf_sha256[1],
                   cl[c].elf_sha256[2], cl[c].elf_sha256[3], cl[c].sites, cl[c].intrinsic ? "proved to divide 128-bit numbers" : "re-run");
    }
    if (st.native_mismatches) printf("  NATIVE CODE AND INTERPRETATION DISAGREED %" PRIu64 " times\n", st.native_mismatches);
    if (st.claims_refuted) printf("  %" PRIu64 " native evaluations of a callee were contradicted by its own code\n", st.claims_refuted);
    printf("compared:  %zu transactions (error, instruction, custom code, compute units, fee): %zu differ; %zu accounts, %zu data bytes: %zu differ\n",
           n, bad_tx, n_acct, n_bytes, bad_acct);
    if (env_u("FISSION_SHAPES", 0U)) for (uint32_t s = 0U; s < trjitt_fission_shape_count(b); s++) trjitt_fission_dump_shape(b, s, stdout);
    if (getenv("FISSION_DUMP")) {
        const int drc = dump_reduce(getenv("FISSION_DUMP"), b, n, arena0, arena_len);
        printf("reduce problem written to %s: %s (%" PRIu64 " transactions were executed in full and are marked so)\n",
               getenv("FISSION_DUMP"), drc == 0 ? "ok" : "FAILED", st.n_fallback);
    }

    const int ok = (bad_tx == 0U && bad_acct == 0U && derived_bad == 0U && kept_bad == 0U && st.native_mismatches == 0ULL && bad_tag == 0U);
    printf("%s\n", ok ? "PASS" : "FAIL");
    trjitt_fission_free(b);
    return ok ? 0 : 1;
}
