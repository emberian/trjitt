/* cc -std=c11 -O2 -Iinclude tests/fused_identity_latch.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o fused_identity_latch && ./fused_identity_latch
 *
 * An ALU op that changes nothing (`add`, `sub`, `or` or `xor` with immediate 0)
 * followed by a branch on its result against zero. The two fuse, the ALU op
 * needs no instruction, and the branch must still test the register: the flags
 * at that point belong to an earlier instruction. */
#include "trjitt_host.h"
#include <stdio.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Insn;
_Static_assert(sizeof(Insn) == 8, "unexpected sBPF instruction size");

static const struct { const char *name; uint32_t flags; } modes[] = {
    {"semantics", TRJITT_HOST_FLAG_EXEC_SEMANTICS}, {"Full", 0}, {"Quick", TRJITT_HOST_FLAG_QUICK},
    {"Lazy", TRJITT_HOST_FLAG_LAZY}, {"Compact", TRJITT_HOST_FLAG_COMPACT}};

int main(void) {
    static const struct { const char *name; uint8_t alu; } ops[] = {
        {"add64", 0x07}, {"sub64", 0x17}, {"or64", 0x47}, {"xor64", 0xa7}};
    static const struct { const char *name; uint8_t jcc; } conds[] = {{"jeq", 0x15}, {"jne", 0x55}};
    int failed = 0;
    for (unsigned o = 0; o < 4; o++)
        for (unsigned c = 0; c < 2; c++)
            for (unsigned v = 0; v < 2; v++) {
                Insn code[] = {
                    {0xb7, 0, 0, 5},            /* r0 = 5 */
                    {ops[o].alu, 1, 0, 0},      /* r1 op= 0 */
                    {conds[c].jcc, 1, 1, 0},    /* if r1 ==/!= 0 skip */
                    {0xb7, 0, 0, 9},            /* r0 = 9 */
                    {0x95, 0, 0, 0}};
                uint64_t want = 0;
                for (unsigned m = 0; m < sizeof modes / sizeof *modes; m++) {
                    TrjittHostConfig cfg = {.max_call_depth = 64, .stack_frame_size = 4096,
                        .flags = modes[m].flags};
                    TrjittHostProgram *p;
                    if (trjitt_host_compile_with_config((const uint8_t *)code, sizeof code, 0, 3,
                                                        &cfg, &p)) {
                        fprintf(stderr, "compile failed\n");
                        return 2;
                    }
                    TrjittNativeCtx s = {.cu = 100};
                    s.regs[1] = v;
                    s.regs[10] = UINT64_C(0x200001000);
                    trjitt_host_exec(p, &s);
                    if (!m) want = s.regs[0];
                    else if (s.regs[0] != want) {
                        printf("%s r1, 0; %s r1, 0 with r1 = %u, %s: r0 = %llu, expected %llu\n",
                               ops[o].name, conds[c].name, v, modes[m].name,
                               (unsigned long long)s.regs[0], (unsigned long long)want);
                        failed = 1;
                    }
                    trjitt_host_free(p);
                }
            }
    if (!failed) puts("identity latches agree with the reference");
    return failed;
}
