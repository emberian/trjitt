/* Programs that move r10 themselves, and programs entered in the middle of an lddw. */
#include "trjitt_host.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

#define STACK_VADDR UINT64_C(0x200000000)
#define CANARY      UINT64_C(0x1122334455667788)

static uint64_t seen_r10;

static int64_t note(TrjittNativeCtx *s) {
    seen_r10 = s->regs[10];
    s->regs[0] = 0;
    s->cu -= 1;
    return 0;
}

/* r10 goes 8 KiB below the stack or 4 GiB above it, a syscall runs there, r10 comes back, and the
   program stores into its frame and reads the value back. */
static void moved(uint32_t version, uint32_t flags, int32_t step, unsigned steps) {
    uint8_t text[8 * 16];
    size_t n = 0;
    const int moved_classes = version == 2;
#define OP(a, b, off, imm) do {                                                                 \
        const int16_t o_ = (off); const int32_t i_ = (imm);                                     \
        text[8 * n] = (a); text[8 * n + 1] = (b);                                               \
        memcpy(text + 8 * n + 2, &o_, 2); memcpy(text + 8 * n + 4, &i_, 4); n++;                \
    } while (0)
    for (unsigned i = 0; i < steps; i++) OP(0x07, 0x0a, 0, step);
    OP(0x85, 0, 0, 0xabcd);
    for (unsigned i = 0; i < steps; i++) OP(0x07, 0x0a, 0, -step);
    OP(moved_classes ? 0x9f : 0x7b, 0x1a, -8, 0);  /* [r10 - 8] = r1 */
    OP(moved_classes ? 0x9c : 0x79, 0xa0, -8, 0);  /* r0 = [r10 - 8] */
    OP(0x95, 0, 0, 0);
#undef OP
    uint8_t stack[3 * 4096];
    memset(stack, 0x5a, sizeof stack);
    TrjittHostConfig cfg = {.text_vaddr = UINT64_C(0x100000000), .max_call_depth = 64,
        .stack_frame_size = 4096, .flags = flags};
    TrjittHostProgram *p;
    assert(trjitt_host_compile_with_config(text, 8 * n, 0, version, &cfg, &p) == 0);
    TrjittNativeCtx s = {.cu = 100, .syscall_trampoline = note,
        .stack_ptr = stack + 4096, .stack_len = 4096, .stack_wptr = stack + 4096, .stack_wlen = 4096};
    s.regs[1] = CANARY;
    s.regs[10] = STACK_VADDR + 4096;
    seen_r10 = 0;
    const int64_t rc = trjitt_host_exec(p, &s);
    assert(rc == 0 && s.regs[0] == CANARY);
    assert(seen_r10 == STACK_VADDR + 4096 + (uint64_t)((int64_t)step * (int64_t)steps));
    assert(s.regs[10] == STACK_VADDR + 4096);
    assert(s.cu == 100 - (int64_t)n - 1);
    uint64_t word;
    memcpy(&word, stack + 2 * 4096 - 8, 8);
    assert(word == CANARY);
    memset(stack + 2 * 4096 - 8, 0x5a, 8);
    for (size_t i = 0; i < sizeof stack; i++) assert(stack[i] == 0x5a);
    trjitt_host_free(p);
}

/* lddw r0, 7; exit, entered at slot 1. It halts at once: out of compute, or at the slot. */
static void half(uint32_t flags, int64_t cu) {
    const uint8_t text[] = {
        0x18, 0, 0, 0, 7, 0, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0
    };
    TrjittHostConfig cfg = {.max_call_depth = 64, .stack_frame_size = 4096, .flags = flags};
    TrjittHostProgram *p;
    const int64_t made = trjitt_host_compile_with_config(text, sizeof text, 1, 3, &cfg, &p);
    assert(made == 0);
    TrjittNativeCtx s = {.cu = cu};
    s.regs[0] = CANARY;
    s.regs[10] = STACK_VADDR + 4096;
    const int64_t rc = trjitt_host_exec(p, &s);
    if (rc != (int64_t)s.exit_code || s.halt_pc != 1 || s.regs[0] != CANARY || s.cu != (cu > 0 ? cu - 1 : cu)) {
        fprintf(stderr, "flags %u cu %lld: rc %lld halt_pc %llu cu %lld\n", flags, (long long)cu,
                (long long)rc, (unsigned long long)s.halt_pc, (long long)s.cu);
        assert(0);
    }
    assert(cu > 0 ? s.fault_kind == TRJITT_FAULT_UNSUPPORTED_INSN : 1);
    assert((s.exit_code == 1) == (cu <= 0));
    trjitt_host_free(p);
}

int main(void) {
    const uint32_t modes[] = {0, TRJITT_HOST_FLAG_QUICK,
#if defined(__x86_64__)
        TRJITT_HOST_FLAG_LAZY,
#endif
    };
    for (unsigned m = 0; m < sizeof modes / sizeof modes[0]; m++) {
        for (uint32_t version = 1; version <= 2; version++) {
            moved(version, modes[m], -8192, 1);
            moved(version, modes[m], 0x7ffff000, 3);
        }
        half(modes[m], 0);
        half(modes[m], 1);
        half(modes[m], 50);
    }
    puts("moved frame pointers and entries at an empty slot passed");
}
