/*
 * tests/sim_test_util.h
 * Shared by the simulation-engine tests: a scripted sBPF program, the layout of its input, and
 * transactions built from account keys rather than indices.
 */
#ifndef SIM_TEST_UTIL_H
#define SIM_TEST_UTIL_H

#include "trjitt_sim_engine.h"

/* Every check in these tests is an `assert`, several with side effects. */
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__GNUC__)
#define T_UNUSED __attribute__((unused))
#else
#define T_UNUSED
#endif

static inline void wr16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static inline void wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static T_UNUSED uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct Key { uint8_t b[32]; } Key;
static T_UNUSED Key key_fill(uint8_t v) { Key k; memset(k.b, v, 32U); return k; }
/* A distinct key per number: tag byte, then the number. */
static T_UNUSED Key key_num(uint8_t tag, uint64_t n) {
    Key k = key_fill(tag);
    wr64(k.b + 8, n);
    return k;
}
static T_UNUSED int key_eq(Key a, Key b) { return memcmp(a.b, b.b, 32U) == 0; }

static const Key SYSTEM_ID = { { 0 } };
static T_UNUSED const Key COMPUTE_BUDGET = { {
    0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
    0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00 } };

/* ---- the script program (sBPF v3) ----------------------------------------------------------
 * Its instruction data is a list of operations, each three little-endian u64 `kind, a, b`:
 *   1  *(u64 *)a  = b
 *   2  *(u64 *)a += b
 *   3  sol_invoke_signed_c(instruction at a, account infos at b, count = *(u64 *)(a + 40), 0, 0)
 *   4  sol_memset_(a, byte, b), the byte in one more u64
 *   5  sol_set_return_data(a, 8)
 *   6  copy the b bytes (a multiple of 8) that follow in the script to a
 *   7  return data = the bitwise or of the b bytes (a multiple of 8) at a
 *   0  return a
 * An address is a guest address, so a script can do anything a program can do to its input. */
#define I(op, dst, src, off, imm) \
    (uint8_t)(op), (uint8_t)((src) << 4 | (dst)), (uint8_t)((off) & 0xFF), (uint8_t)(((off) >> 8) & 0xFF), \
    (uint8_t)((imm) & 0xFF), (uint8_t)(((uint32_t)(imm) >> 8) & 0xFF), \
    (uint8_t)(((uint32_t)(imm) >> 16) & 0xFF), (uint8_t)(((uint32_t)(imm) >> 24) & 0xFF)
static const uint8_t SCRIPT_CODE[] = {
    /*  0 */ I(0xbf, 6, 2, 0, 0),             /* mov64 r6, r2          */
    /*  1 */ I(0x79, 7, 6, 0, 0),             /* ldxdw r7, [r6+0]      */
    /*  2 */ I(0x79, 1, 6, 8, 0),             /* ldxdw r1, [r6+8]      */
    /*  3 */ I(0x79, 3, 6, 16, 0),            /* ldxdw r3, [r6+16]     */
    /*  4 */ I(0x07, 6, 0, 0, 24),            /* add64 r6, 24          */
    /*  5 */ I(0x55, 7, 0, 2, 1),             /* jne r7, 1 -> 8        */
    /*  6 */ I(0x7b, 1, 3, 0, 0),             /* stxdw [r1], r3        */
    /*  7 */ I(0x05, 0, 0, -7, 0),            /* ja 1                  */
    /*  8 */ I(0x55, 7, 0, 4, 2),             /* jne r7, 2 -> 13       */
    /*  9 */ I(0x79, 4, 1, 0, 0),
    /* 10 */ I(0x0f, 4, 3, 0, 0),
    /* 11 */ I(0x7b, 1, 4, 0, 0),
    /* 12 */ I(0x05, 0, 0, -12, 0),           /* ja 1                  */
    /* 13 */ I(0x55, 7, 0, 8, 6),             /* jne r7, 6 -> 22       */
    /* 14 */ I(0x15, 3, 0, 6, 0),             /* jeq r3, 0 -> 21       */
    /* 15 */ I(0x79, 4, 6, 0, 0),
    /* 16 */ I(0x7b, 1, 4, 0, 0),
    /* 17 */ I(0x07, 6, 0, 0, 8),
    /* 18 */ I(0x07, 1, 0, 0, 8),
    /* 19 */ I(0x07, 3, 0, 0, -8),
    /* 20 */ I(0x05, 0, 0, -7, 0),            /* ja 14                 */
    /* 21 */ I(0x05, 0, 0, -21, 0),           /* ja 1                  */
    /* 22 */ I(0x55, 7, 0, 6, 3),             /* jne r7, 3 -> 29       */
    /* 23 */ I(0xbf, 2, 3, 0, 0),
    /* 24 */ I(0x79, 3, 1, 40, 0),
    /* 25 */ I(0xb7, 4, 0, 0, 0),
    /* 26 */ I(0xb7, 5, 0, 0, 0),
    /* 27 */ I(0x85, 0, 0, 0, 0xa22b9c85),    /* sol_invoke_signed_c   */
    /* 28 */ I(0x05, 0, 0, -28, 0),           /* ja 1                  */
    /* 29 */ I(0x55, 7, 0, 3, 5),             /* jne r7, 5 -> 33       */
    /* 30 */ I(0xb7, 2, 0, 0, 8),
    /* 31 */ I(0x85, 0, 0, 0, 0xa226d3eb),    /* sol_set_return_data   */
    /* 32 */ I(0x05, 0, 0, -32, 0),           /* ja 1                  */
    /* 33 */ I(0x55, 7, 0, 4, 4),             /* jne r7, 4 -> 38       */
    /* 34 */ I(0x79, 2, 6, 0, 0),
    /* 35 */ I(0x07, 6, 0, 0, 8),
    /* 36 */ I(0x85, 0, 0, 0, 0x3770fb22),    /* sol_memset_           */
    /* 37 */ I(0x05, 0, 0, -37, 0),           /* ja 1                  */
    /* 38 */ I(0x55, 7, 0, 13, 7),            /* jne r7, 7 -> 52       */
    /* 39 */ I(0xb7, 4, 0, 0, 0),
    /* 40 */ I(0x15, 3, 0, 5, 0),             /* jeq r3, 0 -> 46       */
    /* 41 */ I(0x79, 5, 1, 0, 0),
    /* 42 */ I(0x4f, 4, 5, 0, 0),
    /* 43 */ I(0x07, 1, 0, 0, 8),
    /* 44 */ I(0x07, 3, 0, 0, -8),
    /* 45 */ I(0x05, 0, 0, -6, 0),            /* ja 40                 */
    /* 46 */ I(0x7b, 10, 4, -8, 0),
    /* 47 */ I(0xbf, 1, 10, 0, 0),
    /* 48 */ I(0x07, 1, 0, 0, -8),
    /* 49 */ I(0xb7, 2, 0, 0, 8),
    /* 50 */ I(0x85, 0, 0, 0, 0xa226d3eb),    /* sol_set_return_data   */
    /* 51 */ I(0x05, 0, 0, -51, 0),           /* ja 1                  */
    /* 52 */ I(0xbf, 0, 1, 0, 0),             /* mov64 r0, r1          */
    /* 53 */ I(0x95, 0, 0, 0, 0),
};

/* A v3 ELF with code at 0x100000000 and no read-only segment, as Agave's strict parser wants it. */
static T_UNUSED uint8_t *build_v3_elf(const uint8_t *code, size_t code_len, size_t *out_len) {
    size_t hdr_len = 64U + 56U, elf_len = hdr_len + code_len;
    uint8_t *e = (uint8_t *)calloc(1, elf_len);
    assert(e != NULL);
    memcpy(e, "\x7f" "ELF\x02\x01\x01", 7U);
    wr16(e + 16, 3U); wr16(e + 18, 247U); wr32(e + 20, 1U);
    wr64(e + 24, 0x100000000ULL); wr64(e + 32, 64ULL); wr32(e + 48, 3U);
    wr16(e + 52, 64U); wr16(e + 54, 56U); wr16(e + 56, 1U);
    wr32(e + 64, 1U); wr32(e + 68, 1U);
    wr64(e + 72, hdr_len); wr64(e + 80, 0x100000000ULL); wr64(e + 88, 0x100000000ULL);
    wr64(e + 96, code_len); wr64(e + 104, code_len);
    memcpy(e + hdr_len, code, code_len);
    *out_len = elf_len;
    return e;
}
static T_UNUSED uint8_t *build_script_elf(size_t *out_len) {
    return build_v3_elf(SCRIPT_CODE, sizeof(SCRIPT_CODE), out_len);
}

/* ---- scripts ---- */
typedef struct Script { uint8_t b[1536]; uint32_t len; } Script;
static T_UNUSED void s_word(Script *s, uint64_t v) {
    assert(s->len + 8U <= sizeof(s->b));
    wr64(s->b + s->len, v);
    s->len += 8U;
}
static T_UNUSED void s_op(Script *s, uint64_t kind, uint64_t a, uint64_t b) {
    s_word(s, kind); s_word(s, a); s_word(s, b);
}
static T_UNUSED void s_store(Script *s, uint64_t va, uint64_t v)   { s_op(s, 1U, va, v); }
static T_UNUSED void s_add(Script *s, uint64_t va, uint64_t v)     { s_op(s, 2U, va, v); }
static T_UNUSED void s_return(Script *s, uint64_t va)              { s_op(s, 5U, va, 0U); }
static T_UNUSED void s_scan(Script *s, uint64_t va, uint64_t n)    { s_op(s, 7U, va, n); }
static T_UNUSED void s_memset(Script *s, uint64_t va, uint8_t byte, uint64_t n) {
    s_op(s, 4U, va, n); s_word(s, byte);
}
static T_UNUSED void s_copy(Script *s, uint64_t va, const void *src, uint32_t n) {
    uint32_t padded = (n + 7U) & ~7U;
    s_op(s, 6U, va, padded);
    assert(s->len + padded <= sizeof(s->b));
    memset(s->b + s->len, 0, padded);
    memcpy(s->b + s->len, src, n);
    s->len += padded;
}
static T_UNUSED void s_end(Script *s) { s_op(s, 0U, 0U, 0U); }
static T_UNUSED void s_exit(Script *s, uint64_t r0) { s_op(s, 0U, r0, 0U); }

/* Guest address of account `i`'s serialized header, given the lengths of the accounts before it
 * (all distinct). Fields: +8 key, +40 owner, +72 lamports, +80 length, +88 data. */
static T_UNUSED uint64_t acct_va(const uint64_t *lens, uint32_t i) {
    uint64_t va = 0x400000008ULL;
    for (uint32_t k = 0U; k < i; k++) va += 88ULL + ((lens[k] + 7ULL) & ~7ULL) + 10240ULL + 8ULL;
    return va;
}
#define A_OWNER    40ULL
#define A_LAMPORTS 72ULL
#define A_LEN      80ULL
#define A_DATA     88ULL

/* Append a CPI of the program at input slot `prog_slot` with the accounts at `slots[0 .. n-1]`
 * (each passed on with its own rights) and `data`. `lens` are the lengths at entry, `cur_lens`
 * the lengths at the call. The structures are built at `heap_va`. */
static T_UNUSED void s_cpi(Script *s, uint64_t heap_va, const uint64_t *lens, const uint64_t *cur_lens,
                           uint32_t prog_slot, const uint8_t *slots, const uint8_t *flags, uint32_t n,
                           const uint8_t *data, uint32_t data_len) {
    uint8_t blob[1024];
    uint32_t metas = 48U, infos = metas + 16U * n, dat = infos + 56U * n;
    assert(dat + data_len <= sizeof(blob));
    memset(blob, 0, sizeof(blob));
    wr64(blob + 0,  acct_va(lens, prog_slot) + 8ULL);
    wr64(blob + 8,  heap_va + metas);
    wr64(blob + 16, n);
    wr64(blob + 24, heap_va + dat);
    wr64(blob + 32, data_len);
    wr64(blob + 40, n);
    for (uint32_t k = 0U; k < n; k++) {
        uint64_t h = acct_va(lens, slots[k]);
        uint8_t *m = blob + metas + 16U * k, *a = blob + infos + 56U * k;
        wr64(m, h + 8ULL);
        m[8] = flags[k] & 1U;           /* writable */
        m[9] = (flags[k] >> 1) & 1U;    /* signer */
        wr64(a + 0,  h + 8ULL);
        wr64(a + 8,  h + A_LAMPORTS);
        wr64(a + 16, cur_lens[slots[k]]);
        wr64(a + 24, h + A_DATA);
        wr64(a + 32, h + A_OWNER);
        wr64(a + 40, UINT64_MAX);
        a[48] = m[9];
        a[49] = m[8];
    }
    if (data_len) memcpy(blob + dat, data, data_len);
    s_copy(s, heap_va, blob, dat + data_len);
    s_op(s, 3U, heap_va, heap_va + infos);
}

/* ---- transactions by key ---- */
#define KF_W 1U
#define KF_S 2U
typedef struct TIx {
    Key      prog;
    uint32_t n;
    Key      keys[48];
    uint8_t  flags[48];
    uint32_t data_len;
    uint8_t  data[1536];
} TIx;

typedef struct TTx {
    TrjittSimTx         tx;
    TrjittSimCompiledIx ixs[64];
    uint8_t             idx[64][48];
    uint8_t             keys[64][32];
} TTx;

/* Compile instructions into a legacy message: payer first, then writable signers, read-only
 * signers, writable accounts, read-only accounts and programs. */
static T_UNUSED void compile_tx(TTx *t, Key payer, const TIx *ixs, uint32_t n_ixs) {
    Key     k[64];
    uint8_t fl[64];
    uint32_t n = 0U;
    memset(t, 0, sizeof(*t));
    k[n] = payer; fl[n++] = KF_W | KF_S;
    for (uint32_t i = 0U; i < n_ixs; i++) {
        for (uint32_t a = 0U; a <= ixs[i].n; a++) {
            Key     kk = (a < ixs[i].n) ? ixs[i].keys[a] : ixs[i].prog;
            uint8_t f  = (a < ixs[i].n) ? ixs[i].flags[a] : 0U;
            uint32_t j = 0U;
            while (j < n && !key_eq(k[j], kk)) j++;
            if (j == n) { assert(n < 64U); k[n] = kk; fl[n++] = f; }
            else        fl[j] |= f;
        }
    }
    uint32_t out = 0U;
    static const uint8_t order[4] = { KF_W | KF_S, KF_S, KF_W, 0U };
    for (uint32_t o = 0U; o < 4U; o++) {
        for (uint32_t j = 0U; j < n; j++) {
            if (fl[j] != order[o]) continue;
            memcpy(t->keys[out++], k[j].b, 32U);
            if (o <= 1U) t->tx.num_required_signatures++;
            if (o == 1U) t->tx.num_readonly_signed++;
            if (o == 3U) t->tx.num_readonly_unsigned++;
        }
    }
    for (uint32_t i = 0U; i < n_ixs; i++) {
        for (uint32_t a = 0U; a <= ixs[i].n; a++) {
            Key kk = (a < ixs[i].n) ? ixs[i].keys[a] : ixs[i].prog;
            uint8_t j = 0U;
            while (memcmp(t->keys[j], kk.b, 32U) != 0) j++;
            if (a < ixs[i].n) t->idx[i][a] = j;
            else              t->ixs[i].program_id_index = j;
        }
        t->ixs[i].accounts     = t->idx[i];
        t->ixs[i].accounts_len = ixs[i].n;
        t->ixs[i].data         = ixs[i].data;
        t->ixs[i].data_len     = ixs[i].data_len;
    }
    t->tx.static_accounts_len = (uint8_t)out;
    t->tx.static_accounts     = (const uint8_t (*)[32])t->keys;
    t->tx.instructions        = t->ixs;
    t->tx.instructions_len    = n_ixs;
}

static T_UNUSED void ix_acct(TIx *ix, Key k, uint8_t flags) {
    assert(ix->n < 48U);
    ix->keys[ix->n] = k;
    ix->flags[ix->n++] = flags;
}
static T_UNUSED void ix_script(TIx *ix, const Script *s) {
    memcpy(ix->data, s->b, s->len);
    ix->data_len = s->len;
}
/* System CreateAccount */
static T_UNUSED uint32_t create_account_data(uint8_t out[52], uint64_t lamports, uint64_t space, Key owner) {
    wr32(out, 0U);
    wr64(out + 4, lamports);
    wr64(out + 12, space);
    memcpy(out + 20, owner.b, 32U);
    return 52U;
}

static T_UNUSED void add_acct(TrjittSimSnapshot *s, Key k, Key owner, uint64_t lamports,
                              const uint8_t *data, uint64_t len) {
    assert(trjitt_sim_snapshot_add_account(s, k.b, owner.b, lamports, data, len, 0U, UINT64_MAX) == 0);
}

#endif
