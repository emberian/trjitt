/*
 * pool_fission_cert.c
 * A kept path as `trjitt_certify_fission_tape` takes it (`Trjitt/Decompile/FissionTapeCheck.lean`).
 *
 * The slicer that records a path is C and nothing about it is proved. The checker is: given the
 * programs, the state each of them was entered in and the tape, it runs the programs symbolically
 * and accepts only a tape that does what they do, on every state the tape's guards let through.
 *
 * The certificate is a sequence of 64-bit words:
 *   version, compute-unit limit, frames, windows, constants, operations, calls, programs with data
 *   per frame    program, r0..r10, units left, stack, heap and input sizes, spans, per span: offset,
 *                length, address in the tape's memory or -1 and the bytes (padded to words);
 *                then units left, exit code and r0 as the frame ended
 *   per window   root as recorded, range (`FX_RANGE_VAL`), first and last address, written, and which
 *                it is of the RANGEs with these bounds and that recorded root, in the tape's order
 *   the constants; the operations, two words each
 *   per call     program, entry, r10, lowest own address, five registers, inputs, outputs,
 *                (address, width, value) per input, (address, width) per output
 *   the programs whose data ROLOAD reads
 * Programs are numbered as in the list of ELF files that goes with it.
 */
#include "pool_fission_internal.h"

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

typedef struct FxElves { const uint8_t *elf[FX_CERT_FRAMES], *sha[FX_CERT_FRAMES]; uint64_t len[FX_CERT_FRAMES]; uint32_t n; } FxElves;
/* The number of the program with this hash, or UINT64_MAX when the transaction names none. */
static uint64_t number(FxElves *e, const uint8_t want[32], const TrjittPathAccount *ac, uint32_t n_ac) {
    if (!want) return UINT64_MAX;
    for (uint32_t i = 0U; i < e->n; i++) if (memcmp(e->sha[i], want, 32U) == 0) return i;
    for (uint32_t a = 0U; a < n_ac && e->n < FX_CERT_FRAMES; a++) {
        const uint8_t *sha = NULL;
        uint64_t len = 0ULL;
        const uint8_t *elf = ac[a].program ? trjitt_sim_program_elf(ac[a].program, &len, &sha) : NULL;
        if (!elf || memcmp(sha, want, 32U) != 0) continue;
        e->elf[e->n] = elf; e->len[e->n] = len; e->sha[e->n] = sha;
        return e->n++;
    }
    return UINT64_MAX;
}
/* The hash of a program one of the frames ran. */
static const uint8_t *sha_of(const FxCertRun *c, const TrjittSimdProgram *p) {
    for (uint32_t f = 0U; f < c->n_frames; f++) if (c->prog[f] == p) return c->elf_sha256[f];
    return NULL;
}

static void dump(const char *dir, uint32_t path, const FxElves *e, const FxWords *w) {
    char name[512];
    snprintf(name, sizeof(name), "%s/%u.cert", dir, path);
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

int32_t fx_cert_path(const FxCertRun *c, const FxTapeX *x, uint64_t cu_limit, const TrjittPathAccount *ac, uint32_t n_ac, uint32_t path) {
    if (!c || c->bad || !c->n_frames || x->n_params) return FX_CERT_OUTSIDE;
    FxWords w = { NULL, 0U, 0U, 0 };
    FxElves e = { .n = 0U };
    uint32_t n_ro = 0U;
    for (uint32_t i = 0U; i < x->n_ops; i++) if (x->ops[i].op == TRJITT_FX_ROLOAD && x->ops[i].imm >= n_ro) n_ro = x->ops[i].imm + 1U;
    const uint64_t head[8] = { 1ULL, cu_limit, c->n_frames, c->n_wins, x->n_consts, x->n_ops, x->n_calls, n_ro };
    for (uint32_t i = 0U; i < 8U; i++) put(&w, head[i]);
    size_t at = 0U;
    for (uint32_t f = 0U; f < c->n_frames; f++) {
        put(&w, number(&e, c->elf_sha256[f], ac, n_ac));
        uint64_t spans = c->words[at + 15U];
        size_t end = at + 16U;
        for (; spans; spans--) end += 3U + ((c->words[end + 2U] == UINT64_MAX) ? (size_t)((c->words[end + 1U] + 7ULL) >> 3) : 0U);
        end += 3U;
        for (; at < end; at++) put(&w, c->words[at]);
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
    for (uint32_t i = 0U; i < x->n_consts; i++) put(&w, x->consts[i]);
    for (uint32_t i = 0U; i < x->n_ops; i++) { uint64_t o[2]; memcpy(o, &x->ops[i], 16U); put(&w, o[0]); put(&w, o[1]); }
    for (uint32_t i = 0U; i < x->n_calls; i++) {
        const FxTapeCall *t = &x->calls[i];
        const FxCall *k = (const FxCall *)t->ctx;      /* the first member of a call site */
        put(&w, number(&e, k->elf_sha256, ac, n_ac)); put(&w, k->entry_pc); put(&w, k->r10); put(&w, k->own_lo);
        for (uint32_t j = 0U; j < 5U; j++) put(&w, t->reg[j]);
        put(&w, t->n_in); put(&w, t->n_out);
        for (uint32_t j = 0U; j < t->n_in; j++) { put(&w, k->in[j].va); put(&w, k->in[j].width); put(&w, t->in[j]); }
        for (uint32_t j = 0U; j < t->n_out; j++) { put(&w, k->out[j].va); put(&w, k->out[j].width); }
    }
    for (uint32_t i = 0U; i < n_ro; i++) put(&w, number(&e, sha_of(c, x->ro[i]), ac, n_ac));
    int32_t rc = FX_CERT_OUTSIDE;
    if (!w.bad) {
        const char *dir = getenv("TRJITT_FISSION_CERT_DUMP");
        if (dir) dump(dir, path, &e, &w);
        rc = trjitt_certify_fission_tape(e.elf, e.len, e.n, w.p, w.n);
    }
    free(w.p);
    return rc;
}
