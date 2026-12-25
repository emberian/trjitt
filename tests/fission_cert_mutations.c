/*
 * fission_cert_mutations.c
 * Real certificates, changed in one place, under `trjitt_certify_fission_tape`.
 *
 *   fission_cert_mutations CHANGES CERTIFICATE...
 *
 * The certificates are those `sim/pool_fission_cert.c` writes to TRJITT_FISSION_CERT_DUMP when a path is
 * recorded. Of each that is accepted, CHANGES are made one at a time, picked at random (CERT_SEED):
 *
 *   store   a STORE or STOREX is dropped, or goes one byte further, or stores a constant
 *   units   the constant or value given as the transaction's compute units is another one
 *   const   a constant of the tape has one bit changed
 *   guard   a GUARD is dropped
 *   range   a RANGE is dropped (its value stays)
 *   limit   the guard that compares the units with the transaction's limit is dropped
 *   derive  a derivation of an address searches where it should not (or the other way round), has a seed byte more or
 *           less, or another word among its seeds
 *   result  a function that the tape re-runs gives another of r1 .. r5 than the one its caller reads
 *   unread  one more argument is said not to be used by such a function
 *
 * A changed store, changed units or a tape without its limit are never right: accepting one is a failure. (But for a
 * store of 0 to the lamports of an account without data: that is one the transaction creates and closes again, which had
 * no lamports before either, and of such an account the theorem says nothing else.) A constant may
 * be of no consequence, a guard or range may follow from the others, a derivation may be one whose seeds the guards
 * fix, two registers may hold the same, and the recorder does not know every argument that is not used, so for those the test only counts.
 */
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { NOP = 0, LOAD = 2, OR = 10, LEU = 28, GUARD = 46, STORE = 47, OUT = 48, RANGE = 51, STOREX = 53 };
static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }

typedef struct { uint64_t *w; uint64_t n, consts, n_consts, ops, n_ops, calls, n_calls; } Cert;

/* Where the constants and operations are. */
static void find(Cert *c) {
    uint64_t at = 21U + 12U * c->w[14];
    for (uint64_t k = 0U; k < c->w[15]; k++) at += 4U + (c->w[at + 1U] + 7U) / 8U + (c->w[at + 2U] + 7U) / 8U + 2U * c->w[at + 3U];
    at += c->w[16] * 6U;
    c->consts = at; c->n_consts = c->w[17]; c->ops = at + c->n_consts; c->n_ops = c->w[18];
    c->calls = c->ops + 2U * c->n_ops; c->n_calls = c->w[19];
}

/* The guard on the limit: its operand is a LEU whose right side is the LOAD of the word after the clock. */
static int64_t limit_guard(const Cert *c) {
    for (uint64_t i = 0U; i < c->n_ops; i++) {
        const uint64_t g = c->w[c->ops + 2U * i], a = (g >> 16) & 0xFFFFU;
        if ((g & 255U) != GUARD || a < c->n_consts) continue;
        const uint64_t l = c->w[c->ops + 2U * (a - c->n_consts)], r = (l >> 32) & 0xFFFFU;
        if ((l & 255U) != LEU || r < c->n_consts) continue;
        const uint64_t *o = &c->w[c->ops + 2U * (r - c->n_consts)];
        if ((o[0] & 255U) == LOAD && (o[1] >> 32) == (127ULL << 24) + 40ULL) return (int64_t)i;
    }
    return -1;
}

/* A store of 0 to the lamports of an account without data. */
static int of_no_account(const Cert *c, uint64_t i) {
    const uint64_t *o = &c->w[c->ops + 2U * i], slot = o[1] >> 56, off = (o[1] >> 32) & 0xFFFFFFU, v = (o[0] >> 16) & 0xFFFFU;
    return (o[0] & 255U) == STORE && off == 0U && slot < c->w[14] && c->w[21U + 12U * slot + 2U] == 0U && v < c->n_consts && c->w[c->consts + v] == 0U;
}

/* A word of a derivation: which one it is, how many seed bytes, or an operand. Its index in `w`, or -1. */
static int64_t derivation(const Cert *c) {
    uint64_t at = c->calls, found[64], n = 0U;
    for (uint64_t k = 0U; k < c->n_calls; k++) {
        const uint64_t n_in = c->w[at + 12U], n_out = c->w[at + 13U];
        if (c->w[at] && n + 3U <= 64U) { found[n++] = at; found[n++] = at + 1U; found[n++] = at + 14U + 3U * (rnd() % n_in) + 2U; }
        at += 14U + 3U * n_in + 2U * n_out;
    }
    return n ? (int64_t)found[rnd() % n] : -1;
}

/* Of a function that is re-run: the number of a register it gives (`result`), or which arguments it does not use. Its index in `w`, or -1. */
static int64_t of_callee(const Cert *c, int result) {
    uint64_t at = c->calls, found[256], n = 0U;
    for (uint64_t k = 0U; k < c->n_calls; k++) {
        const uint64_t n_in = c->w[at + 12U], n_out = c->w[at + 13U];
        if (!c->w[at] && !result && n < 256U) found[n++] = at + 2U;
        for (uint64_t j = 0U; !c->w[at] && result && j < n_out; j++) if (c->w[at + 14U + 3U * n_in + 2U * j] <= 5U && n < 256U) found[n++] = at + 14U + 3U * n_in + 2U * j;
        at += 14U + 3U * n_in + 2U * n_out;
    }
    return n ? (int64_t)found[rnd() % n] : -1;
}

/* An operation of one of two kinds, or -1. */
static int64_t pick(const Cert *c, uint32_t a, uint32_t b) {
    uint64_t n = 0U;
    for (uint64_t i = 0U; i < c->n_ops; i++) { const uint32_t o = c->w[c->ops + 2U * i] & 255U; n += o == a || o == b; }
    if (!n) return -1;
    n = rnd() % n;
    for (uint64_t i = 0U;; i++) { const uint32_t o = c->w[c->ops + 2U * i] & 255U; if ((o == a || o == b) && n-- == 0U) return (int64_t)i; }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: fission_cert_mutations CHANGES CERTIFICATE...\n"); return 2; }
    static const char *const KIND[9] = {"store", "units", "const", "guard", "range", "limit", "derive", "result", "unread"};
    uint64_t made[9] = {0}, taken[9] = {0}, accepted = 0U, bad = 0U;
    seed = getenv("CERT_SEED") ? strtoull(getenv("CERT_SEED"), NULL, 10) | 1U : 1U;
    seed *= 0x9E3779B97F4A7C15ULL;
    const uint32_t changes = (uint32_t)strtoul(argv[1], NULL, 10);
    for (int a = 2; a < argc; a++) {
        FILE *f = fopen(argv[a], "rb");
        if (!f || fseek(f, 0, SEEK_END) != 0) { printf("cannot read %s\n", argv[a]); return 2; }
        const size_t size = (size_t)ftell(f);
        uint64_t *b = (uint64_t *)malloc(size + 8U);
        rewind(f);
        if (!b || fread(b, 1U, size, f) != size) { printf("cannot read %s\n", argv[a]); return 2; }
        fclose(f);
        TrjittCertProgram *ps[64];
        uint64_t at = 1U;
        const uint32_t n_elf = (uint32_t)b[0];
        if (n_elf > 64U) return 2;
        for (uint32_t i = 0U; i < n_elf; i++) { ps[i] = trjitt_certify_program((const uint8_t *)&b[at + 1U], b[at]); at += 1U + (b[at] + 7U) / 8U; }
        Cert c = {.w = b + at, .n = size / 8U - at};
        find(&c);
        uint32_t changes_of;
        if (trjitt_certify_fission_tape(ps, n_elf, c.w, c.n) != 1) { printf("%s: not certified\n", argv[a]); changes_of = 0U; }
        else { accepted++; changes_of = changes; }
        for (uint32_t m = 0U; m < changes_of; m++) {
            const uint32_t k = m % 9U;
            const int64_t i = k == 0U ? pick(&c, STORE, STOREX) : k == 1U ? pick(&c, OUT, OUT) : k == 2U ? (int64_t)(rnd() % c.n_consts) : k == 3U ? pick(&c, GUARD, GUARD) : k == 4U ? pick(&c, RANGE, RANGE) : k == 5U ? limit_guard(&c) : k == 6U ? derivation(&c) : of_callee(&c, k == 7U);
            if (i < 0) continue;
            uint64_t *const at_ = k >= 6U ? &c.w[i] : k == 2U ? &c.w[c.consts + (uint64_t)i] : &c.w[c.ops + 2U * (uint64_t)i], was[2] = {at_[0], at_[1]};
            const char *how = "";
            if (k == 0U && of_no_account(&c, (uint64_t)i)) continue;
            switch (k) {
                case 0:
                    switch (rnd() % 3U) {
                        case 0: at_[0] = NOP; at_[1] = 0U; how = " dropped"; break;
                        case 1: at_[1] += 1ULL << 32; how = " moved"; break;
                        default: at_[0] &= ~(0xFFFFULL << 16); how = " of a constant"; break;
                    }
                    break;
                case 1: at_[0] &= ~(0xFFFFULL << 16); how = " of a constant"; break;
                case 2: at_[0] ^= 1ULL << (rnd() % 64U); break;
                case 3: case 5: at_[0] = NOP; at_[1] = 0U; break;
                case 6: at_[0] = (at_[0] == 1U || at_[0] == 2U) ? 3U - at_[0] : at_[0] + ((rnd() & 1U) && at_[0] ? UINT64_MAX : 1U); break;
                case 7: at_[0] = 1U + (at_[0] + rnd() % 4U) % 5U; break;
                case 8: at_[0] |= 1ULL << (rnd() % 5U); break;
                default: at_[0] = OR | (at_[0] & 0xFFFF0000ULL) | (at_[0] & 0xFFFF0000ULL) << 16; break;     /* a | a */
            }
            if (at_[0] != was[0] || at_[1] != was[1]) {
                const int32_t rc = trjitt_certify_fission_tape(ps, n_elf, c.w, c.n);
                made[k]++; taken[k] += rc == 1;
                if (rc == 1 && (k < 2U || k == 5U)) { bad++; printf("%s: accepted with operation %" PRId64 " changed: %s%s\n", argv[a], i, KIND[k], how); }
            }
            at_[0] = was[0]; at_[1] = was[1];
        }
        for (uint32_t i = 0U; i < n_elf; i++) trjitt_certify_program_free(ps[i]);
        free(b);
    }
    printf("%" PRIu64 " certificates accepted;", accepted);
    for (uint32_t k = 0U; k < 9U; k++) printf(" %s: %" PRIu64 " of %" PRIu64 " changes refused%s", KIND[k], made[k] - taken[k], made[k], k < 8U ? "," : "\n");
    if (!accepted || !made[1]) { printf("FAILED: nothing was tested\n"); return 1; }
    printf("%s\n", bad ? "FAILED" : "PASS");
    return bad != 0U;
}
