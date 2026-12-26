/* SPDX-License-Identifier: Apache-2.0 */
/* The trjitt adapter: replays a fixture (README.md, "Format") in order on one thread.
 *
 *     trjitt_driver FIXTURE PROGRAMS OUT quick|full|interpret [ROUNDS] [--deps]
 *
 * It reads fixture.json, accounts.bin and slots.bin and never the oracle directory. OUT receives
 * receipts.bin and slots.txt in the oracle's layout, for verify_receipts.py. The clock covers the
 * calls that run a transaction, with loading of its accounts and the copy of those it may have
 * changed; compiling is timed apart; signatures, the account map and the digests are on no clock.
 * With ROUNDS the whole fixture is replayed that often and every round has to agree.
 *
 * With --deps it also writes deps.bin, for each transaction the earlier ones of its slot whose
 * changes it reads or overwrites. A dependency is found by taking the bytes that one transaction
 * changed out of the memory of the other and looking whether anything touches them.
 */
#define _GNU_SOURCE
#include "lean_svm_jit.h"
#include "trjitt_sim_engine.h"
#include "../../sim/trjitt_sim_crypto.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(c, ...) do { if (!(c)) { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); exit(1); } } while (0)

typedef struct Account {
    uint8_t   key[32], owner[32];
    uint64_t  lamports, len;
    uint8_t  *data;
    uint8_t   executable, used;
    /* as it was when the slot began, kept from the first change on */
    uint8_t   dirty, old_owner[32];
    uint64_t  old_lamports, old_len;
    uint8_t  *old_data;
    /* --deps: per 8 byte word, lamports first, 1 + the last transaction of the slot to change it */
    uint16_t *writer;
    uint64_t  words;
    uint16_t  shape_writer;            /* the same for owner, length and existence */
} Account;

static Account *table;
static size_t   table_cap = 1U << 16, table_n;

static uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static void wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

static uint8_t *load(const char *dir, const char *name, size_t *len) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    FILE *f = fopen(path, "rb");
    CHECK(f, "%s: cannot open", path);
    fseek(f, 0, SEEK_END);
    *len = (size_t)ftell(f);
    rewind(f);
    uint8_t *b = malloc(*len + 1U);
    CHECK(b && fread(b, 1, *len, f) == *len, "%s: cannot read", path);
    b[*len] = 0;
    fclose(f);
    return b;
}

static FILE *create(const char *dir, const char *name) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    FILE *f = fopen(path, "wb");
    CHECK(f, "%s: cannot create", path);
    return f;
}

static Account *account(const uint8_t key[32]) {
    size_t i = rd64(key) * 0x9E3779B97F4A7C15ULL >> 48;
    while (table[i].used) {
        if (memcmp(table[i].key, key, 32) == 0) return &table[i];
        i = (i + 1U) & (table_cap - 1U);
    }
    CHECK(++table_n < table_cap / 2U, "too many accounts");
    table[i].used = 1;
    memcpy(table[i].key, key, 32);
    return &table[i];
}

/* ---- transactions ------------------------------------------------------------------------- */

typedef struct Tx {
    TrjittSimTx        t;
    TrjittSimCompiledIx ix[64];
    TrjittSimAltLookup alt[8];
    uint8_t            keys[256][32];  /* all accounts, those of lookup tables behind the others */
    uint8_t            writable[256];
    uint32_t           n;
} Tx;

static uint32_t compact(const uint8_t **p) {
    uint32_t v = 0, s = 0;
    for (;;) {
        uint8_t b = *(*p)++;
        v |= (uint32_t)(b & 127U) << s;
        if (b < 128U) return v;
        s += 7;
    }
}

static void parse(const uint8_t *p, Tx *x) {
    memset(&x->t, 0, sizeof x->t);
    TrjittSimTx *t = &x->t;
    p += 64U * compact(&p);
    const int v0 = (*p & 0x80U) != 0;
    p += v0;
    t->num_required_signatures = *p++;
    t->num_readonly_signed = *p++;
    t->num_readonly_unsigned = *p++;
    const uint32_t n = compact(&p);
    t->static_accounts_len = (uint8_t)n;
    t->static_accounts = (const uint8_t (*)[32])p;
    for (uint32_t i = 0; i < n; i++, p += 32) {
        memcpy(x->keys[i], p, 32);
        x->writable[i] = i < t->num_required_signatures ? i < (uint32_t)t->num_required_signatures - t->num_readonly_signed
                                                        : i < n - t->num_readonly_unsigned;
    }
    memcpy(t->recent_blockhash, p, 32);
    p += 32;
    t->instructions_len = compact(&p);
    CHECK(t->instructions_len <= 64U, "too many instructions");
    for (uint32_t i = 0; i < t->instructions_len; i++) {
        TrjittSimCompiledIx *ix = &x->ix[i];
        ix->program_id_index = *p++;
        ix->accounts_len = compact(&p);
        ix->accounts = p;
        p += ix->accounts_len;
        ix->data_len = compact(&p);
        ix->data = p;
        p += ix->data_len;
    }
    t->instructions = x->ix;
    x->n = n;
    if (!v0) return;
    t->address_table_lookups_len = compact(&p);
    CHECK(t->address_table_lookups_len <= 8U, "too many lookup tables");
    for (uint32_t i = 0; i < t->address_table_lookups_len; i++) {
        TrjittSimAltLookup *a = &x->alt[i];
        memcpy(a->account_key, p, 32);
        p += 32;
        a->writable_count = compact(&p);
        a->writable_indexes = p;
        p += a->writable_count;
        a->readonly_count = compact(&p);
        a->readonly_indexes = p;
        p += a->readonly_count;
    }
    t->address_table_lookups = x->alt;
    for (int w = 1; w >= 0; w--) {
        for (uint32_t i = 0; i < t->address_table_lookups_len; i++) {
            const TrjittSimAltLookup *a = &x->alt[i];
            const uint8_t *list = account(a->account_key)->data + 56;
            const uint32_t m = w ? a->writable_count : a->readonly_count;
            for (uint32_t k = 0; k < m; k++, x->n++) {
                memcpy(x->keys[x->n], list + 32U * (w ? a->writable_indexes : a->readonly_indexes)[k], 32);
                x->writable[x->n] = (uint8_t)w;
            }
        }
    }
}

/* ---- receipts ------------------------------------------------------------------------------ */

/* bincode of Solana's TransactionError */
static uint32_t error_bytes(const TrjittSimErr *e, uint8_t out[15]) {
    static const uint8_t code[64] = {
        [TRJITT_SIM_IX_ERR_CUSTOM] = 25, [TRJITT_SIM_IX_ERR_INVALID_ARGUMENT] = 1, [TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA] = 2,
        [TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA] = 3, [TRJITT_SIM_IX_ERR_ACCOUNT_DATA_TOO_SMALL] = 4,
        [TRJITT_SIM_IX_ERR_INSUFFICIENT_FUNDS] = 5, [TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID] = 6,
        [TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG] = 7, [TRJITT_SIM_IX_ERR_ACCOUNT_ALREADY_INIT] = 8,
        [TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT] = 9, [TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION] = 10,
        [TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID] = 11, [TRJITT_SIM_IX_ERR_EXTERNAL_LAMPORT_SPEND] = 12,
        [TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED] = 13, [TRJITT_SIM_IX_ERR_READONLY_LAMPORT_CHANGE] = 14,
        [TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED] = 15, [TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS] = 19,
        [TRJITT_SIM_IX_ERR_UNSUPPORTED_PROGRAM] = 30, [TRJITT_SIM_IX_ERR_CALL_DEPTH] = 31,
        [TRJITT_SIM_IX_ERR_INVALID_REALLOC] = 36, [TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET] = 37,
        [TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION] = 38, [TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE] = 40,
        [TRJITT_SIM_IX_ERR_ILLEGAL_OWNER] = 49, [TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_OWNER] = 46,
        [TRJITT_SIM_IX_ERR_ARITHMETIC_OVERFLOW] = 47,
    };
    if (e->kind == TRJITT_SIM_OK) return 0;
    if (e->kind >= 64U || code[e->kind] == 0U) {      /* not a transaction outcome: a receipt nothing matches */
        out[0] = 0xff;
        wr32(out + 1, e->kind);
        return 5;
    }
    wr32(out, 8);
    out[4] = (uint8_t)e->ix_index;
    wr32(out + 5, code[e->kind]);
    if (e->kind != TRJITT_SIM_IX_ERR_CUSTOM) return 9;
    wr32(out + 9, e->custom_code);
    return 13;
}

/* The engine's interpreter in place of native code for every program frame. */
static int interpret(void *user, TrjittSimFrameInfo *f) {
    (void)user;
    TrjittNativeCtx *lane = f->ctx;
    if (trjitt_simd_exec_batch(f->program, &lane, 1, TRJITT_SIMD_BACKEND_AUTO, NULL) != 0) return -1;
    f->stack_dirty = (uint32_t)lane->stack_len;
    f->heap_dirty = (uint32_t)lane->heap_len;
    return 0;
}

/* ---- state --------------------------------------------------------------------------------- */

static int want_deps;

static int same(const Account *a, int exists, const uint8_t *owner, uint64_t lamports, const uint8_t *data, uint64_t len) {
    if (!exists) return a->lamports == 0U;
    return a->lamports == lamports && a->len == len && memcmp(a->owner, owner, 32) == 0 && (len == 0U || memcmp(a->data, data, len) == 0);
}

/* Give an account new contents; keep what it held when the slot began and who changed which word. */
static void change(Account *a, int exists, const uint8_t *owner, uint64_t lamports, const uint8_t *data, uint64_t len, uint32_t tx) {
    if (!exists) { owner = (const uint8_t[32]){0}; lamports = 0; len = 0; }
    if (!a->dirty) {
        a->dirty = 1;
        memcpy(a->old_owner, a->owner, 32);
        a->old_lamports = a->lamports;
        a->old_len = a->len;
        a->old_data = malloc(a->len + 1U);
        memcpy(a->old_data, a->data, a->len);
    }
    if (want_deps) {
        const uint64_t words = 1U + ((len > a->len ? len : a->len) + 7U) / 8U;
        if (words > a->words) {
            a->writer = realloc(a->writer, words * 2U);
            memset(a->writer + a->words, 0, (words - a->words) * 2U);
            a->words = words;
        }
        if (len != a->len || memcmp(owner, a->owner, 32) != 0 || (lamports == 0U) != (a->lamports == 0U)) a->shape_writer = (uint16_t)(tx + 1U);
        if (lamports != a->lamports) a->writer[0] = (uint16_t)(tx + 1U);
        for (uint64_t w = 0; 8U * w < len || 8U * w < a->len; w++) {
            uint64_t o = 0, n = 0;
            if (8U * w < a->len) memcpy(&o, a->data + 8U * w, a->len - 8U * w < 8U ? a->len - 8U * w : 8U);
            if (8U * w < len) memcpy(&n, data + 8U * w, len - 8U * w < 8U ? len - 8U * w : 8U);
            if (o != n) a->writer[1U + w] = (uint16_t)(tx + 1U);
        }
    }
    if (len > a->len || !a->data) a->data = realloc(a->data, len + 1U);
    memcpy(a->data, data, len);
    memcpy(a->owner, owner, 32);
    a->lamports = lamports;
    a->len = len;
}

static int by_key(const void *a, const void *b) { return memcmp((*(Account *const *)a)->key, (*(Account *const *)b)->key, 32); }

/* SHA-256 over the accounts that differ from the start of the slot, by address. */
static uint32_t end_slot(uint8_t out[32]) {
    Account **list = malloc(table_n * sizeof *list);
    uint32_t n = 0, changed = 0;
    for (size_t i = 0; i < table_cap; i++) if (table[i].dirty) list[n++] = &table[i];
    qsort(list, n, sizeof *list, by_key);
    SimSha256 h;
    sim_sha256_init(&h);
    for (uint32_t i = 0; i < n; i++) {
        Account *a = list[i];
        if (!same(a, a->old_lamports != 0U, a->old_owner, a->old_lamports, a->old_data, a->old_len)) {
            uint8_t row[80] = {0};
            memcpy(row, a->key, 32);
            if (a->lamports != 0U) { memcpy(row + 32, a->owner, 32); wr64(row + 64, a->lamports); wr64(row + 72, a->len); }
            sim_sha256_update(&h, row, sizeof row);
            if (a->lamports != 0U) sim_sha256_update(&h, a->data, a->len);
            changed++;
        }
        free(a->old_data);
        a->old_data = NULL;
        a->dirty = 0;
        if (a->writer) memset(a->writer, 0, a->words * 2U);
        a->shape_writer = 0;
    }
    sim_sha256_final(&h, out);
    free(list);
    return changed;
}

/* Which earlier transactions of the slot does `x` see? Asked once for each of them that is the
 * last to have changed some word of an account that `x` names. */
static void dependencies(TrjittSimWorker *w, const Tx *x, const TrjittSimOptions *opts, uint32_t tx, FILE *out) {
    static uint8_t found[65536], asked[65536];
    static TrjittSimHole holes[4096];
    memset(found, 0, tx + 1U);
    memset(asked, 0, tx + 1U);
    for (uint32_t i = 0; i < x->n; i++) {
        const Account *a = account(x->keys[i]);
        if (a->shape_writer) found[a->shape_writer] = 1;
        for (uint64_t k = 0; k < a->words; k++) asked[a->writer[k]] = a->writer[k] != 0U;
    }
    for (uint32_t t = 1; t <= tx; t++) {
        if (!asked[t] || found[t]) continue;
        size_t n = 0;
        for (uint32_t i = 0; i < x->n; i++) {
            const Account *a = account(x->keys[i]);
            const uint64_t end = 8U + a->len;
            for (uint64_t k = 0; k < a->words && 8U * k < end; k++) {
                if (a->writer[k] != t) continue;
                const uint32_t len = (uint32_t)(end - 8U * k < 8U ? end - 8U * k : 8U);
                if (n && holes[n - 1U].account == i && holes[n - 1U].off + holes[n - 1U].len == 8U * k) { holes[n - 1U].len += len; continue; }
                if (n < 4096U) holes[n++] = (TrjittSimHole){i, (uint32_t)(8U * k), len};
            }
        }
        TrjittSimResult r;
        memset(&r, 0, sizeof r);
        int saw = 1;
        /* what cannot be asked counts as seen */
        if (n && trjitt_sim_transaction_blind(w, &x->t, opts, holes, n, &r, &saw) != 0) saw = 1;
        trjitt_sim_result_clear(&r);
        found[t] = n == 0U || saw;
    }
    uint32_t n = 0;
    for (uint32_t t = 1; t <= tx; t++) n += found[t];
    fwrite(&(uint16_t){(uint16_t)n}, 2, 1, out);
    for (uint32_t t = 1; t <= tx; t++) if (found[t]) fwrite(&(uint16_t){(uint16_t)(t - 1U)}, 2, 1, out);
}

int main(int argc, char **argv) {
    CHECK(argc >= 5, "usage: trjitt_driver FIXTURE PROGRAMS OUT quick|full|interpret [ROUNDS] [--deps]");
    const char *fixture = argv[1], *programs = argv[2], *out = argv[3], *mode_name = argv[4];
    uint32_t rounds = 1;
    for (int i = 5; i < argc; i++) {
        if (strcmp(argv[i], "--deps") == 0) want_deps = 1;
        else rounds = (uint32_t)strtoul(argv[i], NULL, 10);
    }
    const int interp = strcmp(mode_name, "interpret") == 0;
    const uint32_t mode = interp ? TRJITT_SIM_MODE_INTERPRET : strcmp(mode_name, "full") == 0 ? LEAN_SVM_MODE_FULL : LEAN_SVM_MODE_QUICK;

    size_t json_len, accounts_len, slots_len;
    char *json = (char *)load(fixture, "fixture.json", &json_len);
    const uint8_t *accounts = load(fixture, "accounts.bin", &accounts_len);
    const uint8_t *slots = load(fixture, "slots.bin", &slots_len);
    CHECK(memcmp(accounts, "STORMACC", 8) == 0 && memcmp(slots, "STORMSLT", 8) == 0, "not a fixture");

    /* programs, compiled once and timed apart */
    TrjittSimProgramStore *store = trjitt_sim_program_store_new();
    struct { char b58[64]; TrjittSimProgram *p; } prog[32];
    uint32_t n_prog = 0;
    uint64_t compile_ns = 0;
    for (char *s = strstr(json, "\"address\": \""); s; s = strstr(s + 1, "\"address\": \"")) {
        char file[256];
        const char *f = strstr(s, "\"file\": \"");
        CHECK(f && n_prog < 32U && sscanf(s + 12, "%63[^\"]", prog[n_prog].b58) == 1 && sscanf(f + 9, "%255[^\"]", file) == 1, "fixture.json: programs");
        size_t len;
        uint8_t *elf = load(programs, file, &len);
        const uint64_t t = now_ns();
        CHECK(trjitt_sim_program_store_get(store, elf, len, mode, &prog[n_prog].p) == 0, "%s: rejected", file);
        compile_ns += now_ns() - t;
        free(elf);
        n_prog++;
    }

    FILE *deps = want_deps ? create(out, "deps.bin") : NULL;
    uint8_t *first = NULL;             /* the receipts of the first round */
    char    *digests = NULL;
    size_t   digests_len = 0;
    uint64_t n_tx = 0, units = 0;
    static Tx x;
    for (uint32_t round = 0; round < rounds; round++) {
        if (table) for (size_t i = 0; i < table_cap; i++) { free(table[i].data); free(table[i].writer); }
        free(table);
        table = calloc(table_cap, sizeof *table);
        table_n = 0;
        TrjittSimSnapshot *snap = trjitt_sim_snapshot_new_in_store(store, rd64(slots + 12), 1);
        const uint8_t *p = accounts + 12;
        for (uint32_t i = 0; i < rd32(accounts + 8); i++) {
            const uint8_t *k = p + 1, *data = p + 81;
            Account *a = account(k);
            a->executable = p[0];
            memcpy(a->owner, k + 32, 32);
            a->lamports = rd64(k + 64);
            a->len = rd64(k + 72);
            a->data = malloc(a->len + 1U);
            memcpy(a->data, data, a->len);
            char b58[45];
            trjitt_sim_base58_encode32(k, b58);
            if (strcmp(b58, "SysvarRent111111111111111111111111111111111") == 0) {
                TrjittSimRent r = {.lamports_per_byte_year = rd64(data), .burn_percent = data[16]};
                memcpy(&r.exemption_threshold, data + 8, 8);
                CHECK(trjitt_sim_snapshot_set_rent(snap, &r) == 0, "rent");
            } else if (strcmp(b58, "SysvarEpochSchedu1e111111111111111111111111") == 0) {
                TrjittSimEpochSchedule e = {rd64(data), rd64(data + 8), data[16], rd64(data + 17), rd64(data + 25)};
                CHECK(trjitt_sim_snapshot_set_epoch_schedule(snap, &e) == 0, "epoch schedule");
            } else {
                CHECK(trjitt_sim_snapshot_add_account(snap, k, a->owner, a->lamports, a->data, a->len, a->executable, UINT64_MAX) == 0, "%s", b58);
                for (uint32_t q = 0; q < n_prog; q++)
                    if (strcmp(prog[q].b58, b58) == 0) CHECK(trjitt_sim_snapshot_add_program_ref(snap, k, prog[q].p) == 0, "%s", b58);
                trjitt_sim_base58_encode32(a->owner, b58);
                if (strcmp(b58, "AddressLookupTab1e1111111111111111111111111") == 0)
                    CHECK(trjitt_sim_snapshot_add_alt(snap, k, (const uint8_t (*)[32])(data + 56), (uint32_t)(a->len - 56U) / 32U) == 0, "lookup table");
            }
            p = data + a->len;
        }

        char *text = NULL;
        size_t text_len = 0;
        FILE *slot_out = open_memstream(&text, &text_len);
        uint8_t *receipts = NULL;
        size_t cap = 0;
        uint64_t run_ns = 0, first_ns = 0, first_units = 0;
        n_tx = units = 0;
        TrjittSimWorker *w = NULL;
        p = slots + 12;
        for (uint32_t s = 0; s < rd32(slots + 8); s++) {
            TrjittSimClock clock = {rd64(p), (int64_t)rd64(p + 8), rd64(p + 16), rd64(p + 24), (int64_t)rd64(p + 32)};
            const uint8_t *hash = p + 40;
            const uint32_t n = rd32(p + 72);
            p += 76;
            TrjittSimSnapshot *next = s ? trjitt_sim_snapshot_derive_delta(snap, NULL, 0) : snap;
            CHECK(next && trjitt_sim_snapshot_set_clock(next, &clock) == 0 && trjitt_sim_snapshot_add_blockhash(next, hash) == 0 &&
                  trjitt_sim_snapshot_seal(next) == 0, "slot %u: snapshot", s);
            if (!w) {
                w = trjitt_sim_worker_new(next);
                if (interp) trjitt_sim_worker_set_exec_hooks(w, &(TrjittSimExecHooks){.run = interpret});
            } else {
                trjitt_sim_worker_bind_snapshot(w, next);
                trjitt_sim_snapshot_free(snap);
            }
            snap = next;
            uint64_t slot_units = 0;
            for (uint32_t i = 0; i < n; i++) {
                const uint8_t kind = p[0];
                const uint32_t len = p[1] | (uint32_t)p[2] << 8;
                parse(p + 3, &x);
                p += 3U + len;
                uint8_t (*keys)[32] = malloc(32U * x.n);
                uint32_t m = 0;
                for (uint32_t k = 0; k < x.n; k++) if (x.writable[k]) memcpy(keys[m++], x.keys[k], 32);
                TrjittSimOptions opts = {.requested_accounts = (const uint8_t (*)[32])keys, .requested_accounts_len = m};
                if (deps && round == 0U) dependencies(w, &x, &opts, i, deps);
                TrjittSimResult r;
                memset(&r, 0, sizeof r);
                const uint64_t t = now_ns();
                const int rc = trjitt_sim_transaction(w, &x.t, &opts, &r);
                run_ns += now_ns() - t;
                CHECK(rc == 0 && r.post_account_count == m, "slot %u transaction %u: the engine gave up (%u)", s, i, r.err.kind);

                if ((n_tx + 1U) * 40U > cap) receipts = realloc(receipts, cap = 2U * cap + 65536U);
                uint8_t *row = receipts + 40U * n_tx++;
                memset(row, 0, 40);
                row[0] = (uint8_t)error_bytes(&r.err, row + 1);
                wr64(row + 16, r.fee_lamports);
                wr64(row + 24, r.post_accounts[0].exists ? r.post_accounts[0].lamports : 0U);
                wr32(row + 32, (uint32_t)r.units_consumed);
                row[36] = kind;
                slot_units += r.units_consumed;

                /* A nonce advances even if the rest of its transaction fails. */
                const TrjittSimCompiledIx *ix = &x.ix[0];
                TrjittSimAccountPost *nonce = NULL;
                if (r.err.kind != TRJITT_SIM_OK && ix->data_len == 4U && rd32(ix->data) == 4U && ix->accounts_len == 3U &&
                    memcmp(x.keys[ix->program_id_index], (uint8_t[32]){0}, 32) == 0) {
                    for (uint32_t k = 0; k < m; k++) if (memcmp(keys[k], x.keys[ix->accounts[0]], 32) == 0) nonce = &r.post_accounts[k];
                    CHECK(nonce && nonce->data_len == 80U, "nonce");
                    SimSha256 h;
                    sim_sha256_init(&h);
                    sim_sha256_update(&h, (const uint8_t *)"DURABLE_NONCE", 13);
                    sim_sha256_update(&h, hash, 32);
                    sim_sha256_final(&h, nonce->data + 40);
                }

                TrjittSimAccountUpdate up[256];
                size_t n_up = 0;
                for (uint32_t k = 0; k < m; k++) {
                    const TrjittSimAccountPost *q = &r.post_accounts[k];
                    Account *a = account(keys[k]);
                    if (same(a, q->exists, q->owner, q->lamports, q->data, q->data_len)) continue;
                    change(a, q->exists, q->owner, q->lamports, q->data, q->data_len, i);
                    up[n_up++] = (TrjittSimAccountUpdate){a->key, a->owner, a->lamports, a->data, a->len, UINT64_MAX, a->executable};
                }
                next = trjitt_sim_snapshot_derive_delta(snap, up, n_up);
                CHECK(next && trjitt_sim_snapshot_seal(next) == 0, "snapshot");
                trjitt_sim_worker_bind_snapshot(w, next);
                trjitt_sim_snapshot_free(snap);
                snap = next;
                trjitt_sim_result_clear(&r);
                free(keys);
            }
            uint8_t digest[32];
            const uint32_t changed = end_slot(digest);
            fprintf(slot_out, "%" PRIu64 " %u %" PRIu64 " %u ", clock.slot, n, slot_units, changed);
            for (int k = 0; k < 32; k++) fprintf(slot_out, "%02x", digest[k]);
            fputc('\n', slot_out);
            units += slot_units;
            if (s == 0U) { first_ns = run_ns; first_units = units; }
        }
        fclose(slot_out);
        trjitt_sim_worker_free(w);
        trjitt_sim_snapshot_free(snap);
        printf("%s round %u: %" PRIu64 " transactions, %" PRIu64 " units, %.1f ms, %.0f tx/s; behind the first slot %.0f M units/s; compiled in %.0f ms before the clock\n",
               mode_name, round, n_tx, units, run_ns / 1e6, n_tx * 1e9 / run_ns, (units - first_units) * 1e3 / (run_ns - first_ns + 1U), compile_ns / 1e6);
        fflush(stdout);
        if (!first) {
            first = receipts;
            digests = text;
            digests_len = text_len;
        } else {
            CHECK(memcmp(first, receipts, 40U * n_tx) == 0 && digests_len == text_len && memcmp(digests, text, text_len) == 0, "round %u differs from the first", round);
            free(receipts);
            free(text);
        }
    }
    FILE *f = create(out, "receipts.bin");
    fwrite(first, 40, n_tx, f);
    fclose(f);
    f = create(out, "slots.txt");
    fwrite(digests, 1, digests_len, f);
    fclose(f);
    if (deps) fclose(deps);
    return 0;
}
