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
 *
 * A changed store or changed units are never right: accepting one is a failure. A constant may be of no
 * consequence, and a guard or range may follow from the others, so for those the test only counts.
 */
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { NOP = 0, OR = 10, GUARD = 46, STORE = 47, OUT = 48, RANGE = 51, STOREX = 53 };
static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }

typedef struct { uint64_t *w; uint64_t n, consts, n_consts, ops, n_ops; } Cert;

/* Where the constants and operations are. */
static void find(Cert *c) {
    uint64_t at = 8U;
    for (uint64_t f = 0U; f < c->w[2]; f++) {
        uint64_t spans = c->w[at + 16U];
        at += 17U;
        for (; spans; spans--) at += 3U + (c->w[at + 2U] == UINT64_MAX ? (c->w[at + 1U] + 7U) / 8U : 0U);
        at += 3U;
    }
    at += c->w[3] * 6U;
    c->consts = at; c->n_consts = c->w[4]; c->ops = at + c->n_consts; c->n_ops = c->w[5];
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
    static const char *const KIND[5] = {"store", "units", "const", "guard", "range"};
    uint64_t made[5] = {0}, taken[5] = {0}, accepted = 0U, bad = 0U;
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
        const uint8_t *elf[64];
        uint64_t len[64], at = 1U;
        const uint32_t n_elf = (uint32_t)b[0];
        if (n_elf > 64U) return 2;
        for (uint32_t i = 0U; i < n_elf; i++) { len[i] = b[at]; elf[i] = (const uint8_t *)&b[at + 1U]; at += 1U + (len[i] + 7U) / 8U; }
        Cert c = {.w = b + at, .n = size / 8U - at};
        find(&c);
        if (trjitt_certify_fission_tape(elf, len, n_elf, c.w, c.n) != 1) { printf("%s: not certified\n", argv[a]); free(b); continue; }
        accepted++;
        for (uint32_t m = 0U; m < changes; m++) {
            const uint32_t k = m % 5U;
            const int64_t i = k == 0U ? pick(&c, STORE, STOREX) : k == 1U ? pick(&c, OUT, OUT) : k == 2U ? (int64_t)(rnd() % c.n_consts) : k == 3U ? pick(&c, GUARD, GUARD) : pick(&c, RANGE, RANGE);
            if (i < 0) continue;
            uint64_t *const at_ = k == 2U ? &c.w[c.consts + (uint64_t)i] : &c.w[c.ops + 2U * (uint64_t)i], was[2] = {at_[0], at_[1]};
            const char *how = "";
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
                case 3: at_[0] = NOP; at_[1] = 0U; break;
                default: at_[0] = OR | (at_[0] & 0xFFFF0000ULL) | (at_[0] & 0xFFFF0000ULL) << 16; break;     /* a | a */
            }
            if (at_[0] != was[0] || at_[1] != was[1]) {
                const int32_t rc = trjitt_certify_fission_tape(elf, len, n_elf, c.w, c.n);
                made[k]++; taken[k] += rc == 1;
                if (rc == 1 && k < 2U) { bad++; printf("%s: accepted with operation %" PRId64 " changed: %s%s\n", argv[a], i, KIND[k], how); }
            }
            at_[0] = was[0]; at_[1] = was[1];
        }
        free(b);
    }
    printf("%" PRIu64 " certificates accepted;", accepted);
    for (uint32_t k = 0U; k < 5U; k++) printf(" %s: %" PRIu64 " of %" PRIu64 " changes refused%s", KIND[k], made[k] - taken[k], made[k], k < 4U ? "," : "\n");
    if (!accepted || !made[1]) { printf("FAILED: nothing was tested\n"); return 1; }
    printf("%s\n", bad ? "FAILED" : "PASS");
    return bad != 0U;
}
