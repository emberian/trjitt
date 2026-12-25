/*
 * pool_fission_cert.c
 * A kept path as `trjitt_certify_fission_tape` takes it (`Trjitt/Decompile/FissionTapeCheck.lean`).
 *
 * The slicer that records a path is C and nothing about it is proved. The checker is: given the
 * programs, the shape of the transaction and the tape, it runs the programs symbolically
 * and accepts only a tape that does what they do, on every state the tape's guards let through.
 *
 * The certificate is a sequence of 64-bit words, bytes padded to words:
 *   version, compute-unit limit, heap size, result of the last instruction, stack height of the
 *   instructions, whether the return data is stored, its length, its program (32 bytes), the rent sysvar's
 *   17 bytes, accounts, instructions,
 *   windows, constants, operations, calls, programs with data
 *   per account      flags (1 the address is fixed, 2 executable, 4 signer, 8 writable, 16 a program
 *                    that is run), number of the program, data length, rent epoch, address, owner
 *   per instruction  account of the program, accounts, data length, varying parts; the accounts and the
 *                    data as bytes; offset and length per varying part
 *   per window   root as recorded, range (`FX_RANGE_VAL`), first and last address, written, and which
 *                it is of the RANGEs with these bounds and that recorded root, in the tape's order
 *   the constants; the operations, two words each
 *   per call     what it derives (0: a callee is run; 1, 2: an address, `FX_PDA_*`), seed bytes, argument registers it does not use,
 *                program, entry, r10, lowest own address, five registers, inputs, outputs,
 *                (address, width, value) per input, (address, width) per output; at an address from 1 to 5: what the callee leaves in that register
 *   the programs whose data ROLOAD reads
 * Programs are numbered as in the list of programs that goes with it.
 */
#include "pool_fission_internal.h"

#include <pthread.h>
#include <stdio.h>
#include <time.h>

typedef struct FxWords { uint64_t *p; size_t n, cap; int bad; } FxWords;
static void put(FxWords *w, uint64_t v) {
    if (w->n == w->cap) {
        const size_t cap = w->cap ? w->cap * 2U : 4096U;
        uint64_t *p = w->bad ? NULL : (uint64_t *)realloc(w->p, cap * 8U);
        if (!p) { w->bad = 1; w->n = 0U; return; }
        w->p = p; w->cap = cap;
    }
    w->p[w->n++] = v;
}

static void put_bytes(FxWords *w, const uint8_t *b, size_t n) {
    for (size_t i = 0U; i < n; i += 8U) { uint64_t v = 0ULL; memcpy(&v, b + i, (n - i < 8U) ? n - i : 8U); put(w, v); }
}

typedef struct FxElves { const uint8_t *elf[FX_CERT_PROGS], *sha[FX_CERT_PROGS]; uint64_t len[FX_CERT_PROGS]; uint32_t n; } FxElves;
/* The number of the program with this hash, or UINT64_MAX when the transaction names none. */
static uint64_t number(FxElves *e, const uint8_t want[32], const TrjittPathAccount *ac, uint32_t n_ac) {
    if (!want) return UINT64_MAX;
    for (uint32_t i = 0U; i < e->n; i++) if (memcmp(e->sha[i], want, 32U) == 0) return i;
    for (uint32_t a = 0U; a < n_ac && e->n < FX_CERT_PROGS; a++) {
        const uint8_t *sha = NULL;
        uint64_t len = 0ULL;
        const uint8_t *elf = ac[a].program ? trjitt_sim_program_elf(ac[a].program, &len, &sha) : NULL;
        if (!elf || memcmp(sha, want, 32U) != 0) continue;
        e->elf[e->n] = elf; e->len[e->n] = len; e->sha[e->n] = sha;
        return e->n++;
    }
    return UINT64_MAX;
}
/* The hash of a program that ran. */
static const uint8_t *sha_of(const FxCertRun *c, const TrjittSimdProgram *p) {
    for (uint32_t f = 0U; f < c->n_progs; f++) if (c->prog[f] == p) return c->elf_sha256[f];
    return NULL;
}

/* Under a name of its content, since stores number their paths alike. The caller renames it to what the checker says:
 * one that it dies of stays `.pending`. */
static void dump(char name[512], const char *dir, const FxElves *e, const FxWords *w) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (size_t i = 0U; i < w->n; i++) { h ^= w->p[i]; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 32; }
    snprintf(name, 512U, "%s/%016llx.pending", dir, (unsigned long long)h);
    FILE *f = fopen(name, "wb");
    if (!f) return;
    const uint64_t n = e->n, zero = 0ULL;
    fwrite(&n, 8U, 1U, f);
    for (uint32_t i = 0U; i < e->n; i++) {
        fwrite(&e->len[i], 8U, 1U, f); fwrite(e->elf[i], 1U, (size_t)e->len[i], f);
        fwrite(&zero, 1U, (size_t)(-e->len[i] & 7ULL), f);
    }
    fwrite(w->p, 8U, w->n, f);
    fclose(f);
}

/* ---- the programs as the checker has them ---- */

#define FX_PROVER_BYTES (64ULL << 20)       /* of ELF files: a loaded program takes about 2.6 times as much */
struct FxProver {
    struct { uint8_t sha[32]; uint64_t len, used; TrjittCertProgram *p; } e[FX_CERT_PROGS];
    uint32_t n;
    uint64_t clock, bytes;
};

FxProver *fx_prover_new(void) { return (FxProver *)calloc(1U, sizeof(FxProver)); }
void fx_prover_free(FxProver *v) {
    if (!v) return;
    for (uint32_t i = 0U; i < v->n; i++) trjitt_certify_program_free(v->e[i].p);
    free(v);
}

/* The program with this hash, loaded now or kept from an earlier path. Those used least lately make room, but none
 * that has been asked for since `since`: the path at hand needs it. NULL when it cannot be read. */
static TrjittCertProgram *loaded(FxProver *v, const uint8_t *elf, uint64_t len, const uint8_t sha[32], uint64_t since) {
    for (uint32_t i = 0U; i < v->n; i++) if (memcmp(v->e[i].sha, sha, 32U) == 0) { v->e[i].used = ++v->clock; return v->e[i].p; }
    while (v->n && (v->n == FX_CERT_PROGS || v->bytes + len > FX_PROVER_BYTES)) {
        uint32_t old = 0U;
        for (uint32_t i = 1U; i < v->n; i++) if (v->e[i].used < v->e[old].used) old = i;
        if (v->e[old].used > since) break;
        trjitt_certify_program_free(v->e[old].p);
        v->bytes -= v->e[old].len;
        v->e[old] = v->e[--v->n];
    }
    if (v->n == FX_CERT_PROGS) return NULL;
    TrjittCertProgram *p = trjitt_certify_program(elf, len);
    if (!p) return NULL;
    memcpy(v->e[v->n].sha, sha, 32U);
    v->e[v->n].len = len; v->e[v->n].used = ++v->clock; v->e[v->n].p = p;
    v->n++; v->bytes += len;
    return p;
}

static uint32_t programs_read(const FxTapeX *x) {
    uint32_t n = 0U;
    for (uint32_t i = 0U; i < x->n_ops; i++) if (x->ops[i].op == TRJITT_FX_ROLOAD && x->ops[i].imm >= n) n = x->ops[i].imm + 1U;
    return n;
}
/* Its constants, operations, calls, and the programs whose data it reads (`ro`: their hashes). */
static void put_tape(FxWords *w, const FxTapeX *x, FxElves *e, const uint8_t *const *ro, uint32_t n_ro, const TrjittPathAccount *ac, uint32_t n_ac) {
    for (uint32_t i = 0U; i < x->n_consts; i++) put(w, x->consts[i]);
    for (uint32_t i = 0U; i < x->n_ops; i++) { uint64_t o[2]; memcpy(o, &x->ops[i], 16U); put(w, o[0]); put(w, o[1]); }
    for (uint32_t i = 0U; i < x->n_calls; i++) {
        const FxTapeCall *t = &x->calls[i];
        const FxCall *k = (const FxCall *)t->ctx;      /* the first member of a call site */
        put(w, k->derive); put(w, k->seed_len); put(w, k->unread);
        put(w, k->derive ? 0ULL : number(e, k->elf_sha256, ac, n_ac)); put(w, k->entry_pc); put(w, k->r10); put(w, k->own_lo);
        for (uint32_t j = 0U; j < 5U; j++) put(w, t->reg[j]);
        put(w, t->n_in); put(w, t->n_out);
        for (uint32_t j = 0U; j < t->n_in; j++) { put(w, k->in[j].va); put(w, k->in[j].width); put(w, t->in[j]); }
        for (uint32_t j = 0U; j < t->n_out; j++) { put(w, k->out[j].va); put(w, k->out[j].width); }
    }
    for (uint32_t i = 0U; i < n_ro; i++) put(w, number(e, ro[i], ac, n_ac));
}

int32_t fx_cert_path(FxProver *v, const FxRawPath *rp, const FxTapeX *x, const TrjittSimTx *tx, const TrjittPathAccount *ac, const FxSym *sym, uint64_t **foot, uint64_t *n_foot) {
    const FxCertRun *c = rp->cert;
    const uint32_t n_ac = tx->static_accounts_len, n_sig = tx->num_required_signatures;
    if (!c || c->bad || !c->n_progs || x->n_params || rp->fee) return FX_CERT_OUTSIDE;
    FxWords w = { NULL, 0U, 0U, 0 };
    FxElves e = { .n = 0U };
    const uint32_t n_ro = programs_read(x), call = TRJITT_SIM_HOST_CALL_OF(tx->host_rules);
    const uint64_t first[7] = { 5ULL, rp->cu_limit, c->heap, c->r0, call ? call : 1ULL, call != 0U, rp->ret_len };
    const uint64_t head[7] = { n_ac, tx->instructions_len, c->n_wins, x->n_consts, x->n_ops, x->n_calls, n_ro };
    for (uint32_t i = 0U; i < 7U; i++) put(&w, first[i]);
    put_bytes(&w, rp->ret_program, 32U);
    put_bytes(&w, c->rent_sysvar, 17U);
    for (uint32_t i = 0U; i < 7U; i++) put(&w, head[i]);
    for (uint32_t a = 0U; a < n_ac; a++) {
        const uint8_t *sha = NULL;
        uint64_t len = 0ULL;
        if (ac[a].program) (void)trjitt_sim_program_elf(ac[a].program, &len, &sha);
        const uint64_t prog = number(&e, sha, ac, n_ac);
        const int wr = a < n_sig - tx->num_readonly_signed || (a >= n_sig && a < n_ac - tx->num_readonly_unsigned);
        put(&w, (sym->acct[a].key ? 0ULL : 1ULL) | (ac[a].executable ? 2ULL : 0ULL) | (a < n_sig ? 4ULL : 0ULL) | (wr ? 8ULL : 0ULL) | (prog != UINT64_MAX ? 16ULL : 0ULL));
        put(&w, prog); put(&w, ac[a].data_len); put(&w, c->rent[a]);
        put_bytes(&w, tx->static_accounts[a], 32U); put_bytes(&w, ac[a].owner, 32U);
    }
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *ix = &tx->instructions[k];
        const uint8_t *pm = sym->pmask[k];
        put(&w, ix->program_id_index); put(&w, ix->accounts_len); put(&w, ix->data_len);
        const size_t at = w.n;
        uint64_t parts = 0ULL;
        put(&w, 0ULL);
        put_bytes(&w, ix->accounts, ix->accounts_len); put_bytes(&w, ix->data, ix->data_len);
        for (uint32_t q = 0U; pm && q < ix->data_len;) {
            uint32_t m = 0U;
            while (q + m < ix->data_len && pm[q + m]) m++;
            if (m) { put(&w, q); put(&w, m); parts++; }
            q += m ? m : 1U;
        }
        if (!w.bad) w.p[at] = parts;
    }
    for (uint32_t i = 0U; i < c->n_wins; i++) {
        const FxCertWin *q = &c->win[i];
        uint32_t nth = 0U;
        for (uint32_t j = 0U; j < i; j++) {
            const FxCertWin *p = &c->win[j];
            if (p->root != q->root || p->range != q->range || p->lo == p->hi) continue;
            if (p->node == q->node) break;
            uint32_t k = 0U;
            while (!(c->win[k].root == q->root && c->win[k].range == q->range && c->win[k].lo != c->win[k].hi && c->win[k].node == p->node)) k++;
            nth += k == j;
        }
        put(&w, q->root); put(&w, q->range); put(&w, q->lo); put(&w, q->hi); put(&w, q->wrote); put(&w, nth);
    }
    const uint8_t *ro[FX_CERT_PROGS];
    for (uint32_t i = 0U; i < n_ro; i++) ro[i] = i < FX_CERT_PROGS ? sha_of(c, x->ro[i]) : NULL;
    put_tape(&w, x, &e, ro, n_ro, ac, n_ac);
    int32_t rc = FX_CERT_OUTSIDE;
    if (!w.bad) {
        const char *dir = getenv("TRJITT_FISSION_CERT_DUMP");
        char name[512], to[512];
        if (dir) dump(name, dir, &e, &w);
        TrjittCertProgram *ps[FX_CERT_PROGS];
        const uint64_t since = v->clock;
        uint32_t n = 0U;
        while (n < e.n && (ps[n] = loaded(v, e.elf[n], e.len[n], e.sha[n], since)) != NULL) n++;
        if (n == e.n) {
            const uint64_t cap = 6ULL + 8ULL * x->n_ops;       /* the most that an operation adds: a comparison, two needs */
            uint64_t *f = (uint64_t *)malloc((size_t)cap * 8U);
            const int64_t got = f ? trjitt_certify_footprint(ps, n, w.p, w.n, f, cap) : -1;
            rc = got > 0 ? 1 : (int32_t)got;
            if (got > 0 && (uint64_t)got <= cap) { *foot = f; *n_foot = (uint64_t)got; } else free(f);
        }
        if (dir) {
            const int stem = (int)(strrchr(name, '.') - name);
            snprintf(to, sizeof(to), "%.*s%s", stem, name, (rc == 1) ? ".cert" : ".refused.cert");
            (void)rename(name, to);
        }
    }
    free(w.p);
    return rc;
}

/* ---- functions that divide ---- */

/* One answer per function in the life of the process; the oldest make room. What a division costs is kept for good: call sites point to it. */
#define FX_ASKED 1024U
static struct { uint8_t sha[32]; uint64_t entry_pc; int divides; const FxExact *exact; } fx_asked[FX_ASKED];
static uint32_t fx_n_asked, fx_n_exact;
#define FX_COST_WORDS 4096U
static pthread_mutex_t fx_asked_mu = PTHREAD_MUTEX_INITIALIZER;

int fx_divides(const TrjittSimProgram *program, uint64_t entry_pc, const FxExact **exact) {
    *exact = NULL;
    const uint8_t *sha = NULL;
    uint64_t len = 0ULL;
    const uint8_t *elf = program ? trjitt_sim_program_elf(program, &len, &sha) : NULL;
    if (!elf || !sha) return 0;
    pthread_mutex_lock(&fx_asked_mu);
    const uint32_t held = (fx_n_asked < FX_ASKED) ? fx_n_asked : FX_ASKED;
    for (uint32_t i = 0U; i < held; i++) {
        if (fx_asked[i].entry_pc != entry_pc || memcmp(fx_asked[i].sha, sha, 32U) != 0) continue;
        const int known = fx_asked[i].divides;
        *exact = fx_asked[i].exact;
        pthread_mutex_unlock(&fx_asked_mu);
        return known;
    }
    /* the others wait: they are about to ask the same */
    TrjittIntrinsic f;
    TrjittCertProgram *p = trjitt_certify_program(elf, len);
    uint64_t *words = (uint64_t *)malloc(FX_COST_WORDS * 8U);
    const int32_t n = p ? trjitt_certify_intrinsic_cost(p, entry_pc, &f, words, words ? FX_COST_WORDS : 0U) : -1;
    const int yes = n >= 0 && f.kind == TRJITT_INTRINSIC_DIVMOD128 && !f.in_registers;
    trjitt_certify_program_free(p);
    if (yes && words && (uint32_t)n <= FX_COST_WORDS && f.max_insns <= 24000U && f.frames_below <= 2U && fx_n_exact < FX_ASKED) {
        *exact = fx_exact_new(words, (uint32_t)n);
        fx_n_exact += *exact != NULL;
    }
    free(words);
    const uint32_t at = fx_n_asked++ % FX_ASKED;
    memcpy(fx_asked[at].sha, sha, 32U);
    fx_asked[at].entry_pc = entry_pc; fx_asked[at].divides = yes; fx_asked[at].exact = *exact;
    pthread_mutex_unlock(&fx_asked_mu);
    return yes;
}

uint64_t *fx_lower_paths(FxProver *v, const FxTapeX *const *x, const uint8_t (*const *ro)[32], uint32_t n, const TrjittPathAccount *ac, uint32_t n_ac, uint64_t *n_words, char why[128],
                         FxCallee *of) {
    FxWords w = { NULL, 0U, 0U, 0 };
    FxElves e = { .n = 0U };
    if (why) why[0] = '\0';
    if (of) of->known = 0;
    put(&w, n);
    for (uint32_t i = 0U; i < n; i++) {
        const uint8_t *sha[FX_CERT_PROGS];
        const uint32_t n_ro = programs_read(x[i]);
        if (n_ro > FX_CERT_PROGS) { free(w.p); return NULL; }
        for (uint32_t j = 0U; j < n_ro; j++) sha[j] = ro[i][j];
        put(&w, x[i]->n_consts); put(&w, x[i]->n_ops); put(&w, x[i]->n_calls); put(&w, n_ro);
        put_tape(&w, x[i], &e, sha, n_ro, ac, n_ac);
    }
    uint64_t *out = NULL;
    TrjittCertProgram *ps[FX_CERT_PROGS];
    const uint64_t since = v->clock;
    uint32_t k = 0U;
    while (k < e.n && (ps[k] = loaded(v, e.elf[k], e.len[k], e.sha[k], since)) != NULL) k++;
    if (!w.bad && k == e.n) for (uint64_t cap = 1ULL << 16;;) {
        out = (uint64_t *)malloc((size_t)cap * 8U);
        const int64_t got = out ? trjitt_lower_tapes(ps, e.n, w.p, w.n, out, cap) : -1;
        if (got > 0 && (uint64_t)got > cap) { free(out); cap = (uint64_t)got; continue; }
        if (got > 0 && out[0] == 1ULL) { *n_words = (uint64_t)got; break; }
        if (got > 1 && why) snprintf(why, 128U, "%.*s", (int)((got - 1) * 8 > 127 ? 127 : (got - 1) * 8), (const char *)(out + 1));
        /* `ofCallee`, Trjitt/Decompile/TapeLower.lean */
        unsigned prog;
        unsigned long long pc;
        if (got > 1 && of && why && sscanf(why, "callee %u %llu:", &prog, &pc) == 2 && prog < e.n) { memcpy(of->elf_sha256, e.sha[prog], 32U); of->entry_pc = pc; of->known = 1; }
        free(out); out = NULL;
        break;
    }
    free(w.p);
    return out;
}
