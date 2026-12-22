/* cc -std=c11 -O2 -Iinclude tests/pubkey_deopt.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o pubkey_deopt && ./pubkey_deopt
 *
 * The 16-instruction comparison of two 32-byte keys where one key is not inside a
 * single region, so the 32-byte window guard misses. Either the key crosses into
 * the adjacent region and every load succeeds, or it runs past the end and the
 * program faults at the first word outside, even when an earlier word differs.
 * Each of the four XORs is tried with both operand orders. */
#include "trjitt_host.h"
#include <stdio.h>
#include <string.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Insn;
_Static_assert(sizeof(Insn) == 8, "unexpected sBPF instruction size");

static const struct { const char *name; uint32_t flags; } modes[] = {
    {"semantics", TRJITT_HOST_FLAG_EXEC_SEMANTICS}, {"Full", 0}, {"Quick", TRJITT_HOST_FLAG_QUICK},
    {"Lazy", TRJITT_HOST_FLAG_LAZY}, {"Compact", TRJITT_HOST_FLAG_COMPACT}};
enum { MODES = sizeof modes / sizeof *modes };

static Insn ldx(int d, int s, int o) { return (Insn){0x79, (uint8_t)(s << 4 | d), (int16_t)o, 0}; }
static Insn alu(int op, int d, int s) { return (Insn){(uint8_t)op, (uint8_t)(s << 4 | d), 0, 0}; }

/* The comparison; bit k of `swap` gives the k-th XOR its operands the other way round. */
static unsigned program(Insn *c, unsigned jne, unsigned swap) {
    unsigned n = 0;
    c[n++] = (Insn){0xb7, 0, 0, 5};
    c[n++] = (Insn){0xb7, 3, 0, 77};
    c[n++] = (Insn){0xb7, 4, 0, 88};
    int acc = 0;
    for (int k = 0; k < 4; k++) {
        /* The two registers the accumulator does not hold. */
        int a = k == 0 ? 3 : acc == 3 ? 4 : 3, b = k == 0 ? 4 : 5;
        c[n++] = ldx(a, 1, 8 * k);
        c[n++] = ldx(b, 2, 8 * k);
        int x = swap >> k & 1 ? b : a;
        c[n++] = alu(0xaf, x, a ^ b ^ x);
        if (k == 0) acc = x;
        else c[n++] = alu(0x4f, acc, x);
    }
    c[n++] = (Insn){jne ? 0x55 : 0x15, (uint8_t)acc, 1, 0};
    c[n++] = (Insn){0xb7, 0, 0, 9};
    c[n++] = (Insn){0x95, 0, 0, 0};
    return n;
}

int main(void) {
    unsigned failed[MODES] = {0}, runs = 0, shown = 0;
    for (unsigned jne = 0; jne < 2; jne++)
        for (unsigned swap = 0; swap < 16; swap++) {
            Insn code[24];
            unsigned n = program(code, jne, swap);
            TrjittHostProgram *p[MODES];
            for (unsigned m = 0; m < MODES; m++) {
                TrjittHostConfig cfg = {.max_call_depth = 64, .stack_frame_size = 4096,
                    .flags = modes[m].flags};
                if (trjitt_host_compile_with_config((const uint8_t *)code, 8 * n, 0, 3, &cfg, &p[m])) {
                    fprintf(stderr, "compile failed\n");
                    return 2;
                }
            }
            for (unsigned diff = 0; diff < 5; diff++)       /* first differing word; 4: none */
                for (unsigned key = 0; key < 2; key++)      /* the key that leaves its region */
                    for (unsigned words = 0; words < 5; words++)
                        for (unsigned next = 0; next < 2; next++) { /* the rest is in a region */
                            uint64_t a[4] = {1, 2, 3, 4}, b[4] = {1, 2, 3, 4}, want[4];
                            for (unsigned k = diff; k < 4; k++) b[k] ^= 0x80;
                            for (unsigned m = 0; m < MODES; m++) {
                                uint64_t base[2] = {UINT64_C(0x400010000), UINT64_C(0x400020000)};
                                uint64_t *data[2] = {a, b};
                                TrjittExtRegion r[4];
                                unsigned nr = 0;
                                for (unsigned i = 0; i < 2; i++) {
                                    unsigned w = i == key ? words : 4;
                                    if (w) r[nr] = (TrjittExtRegion){base[i], 8 * w, (uint8_t *)data[i],
                                        TRJITT_EXT_REGION_WRITABLE, nr}, nr++;
                                    if (w < 4 && next) r[nr] = (TrjittExtRegion){base[i] + 8 * w,
                                        8 * (4 - w), (uint8_t *)(data[i] + w), TRJITT_EXT_REGION_WRITABLE,
                                        nr}, nr++;
                                }
                                TrjittNativeCtx s = {.cu = 100, .ext_regions_ptr = r,
                                    .ext_regions_count = nr};
                                s.regs[1] = base[0];
                                s.regs[2] = base[1];
                                s.regs[10] = UINT64_C(0x200001000);
                                trjitt_host_exec(p[m], &s);
                                uint64_t got[4] = {s.exit_code, (uint64_t)s.cu,
                                    s.exit_code ? s.fault_vaddr : 0, s.exit_code ? 0 : s.regs[0]};
                                runs++;
                                if (!m) memcpy(want, got, sizeof want);
                                else if (memcmp(want, got, sizeof want)) {
                                    if (shown++ < 10)
                                        printf("%s, %s, xor order %x, first difference %u, key %c: %u words "
                                               "then %s: exit %llu cu %llu vaddr %llx r0 %llu, expected exit "
                                               "%llu cu %llu vaddr %llx r0 %llu\n", modes[m].name,
                                               jne ? "jne" : "jeq", swap, diff, "ab"[key], words,
                                               next ? "another region" : "nothing",
                                               (unsigned long long)got[0], (unsigned long long)got[1],
                                               (unsigned long long)got[2], (unsigned long long)got[3],
                                               (unsigned long long)want[0], (unsigned long long)want[1],
                                               (unsigned long long)want[2], (unsigned long long)want[3]);
                                    failed[m]++;
                                }
                            }
                        }
            for (unsigned m = 0; m < MODES; m++) trjitt_host_free(p[m]);
        }
    unsigned bad = 0;
    for (unsigned m = 1; m < MODES; m++)
        if (failed[m]) printf("%s: %u of %u runs differ\n", modes[m].name, failed[m], runs / MODES), bad = 1;
    if (!bad) printf("%u runs agree with the reference\n", runs);
    return bad;
}
