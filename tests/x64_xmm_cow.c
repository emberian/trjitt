/* Exercise the C callback hidden behind a singleton store miss. */
#include "trjitt_host.h"
#include <assert.h>
#include <stdio.h>

static unsigned calls;

static int64_t resolve(TrjittNativeCtx *s) {
    TrjittExtRegion *region = s->user_data;
    assert(s->fault_kind == TRJITT_FAULT_STORE_AV && s->fault_len == 8);
    assert(s->fault_vaddr == region->vm_addr && s->cu == 9);
    region->flags = TRJITT_EXT_REGION_WRITABLE;
    calls++;
#if defined(__x86_64__)
    /* These are volatile in the host ABI, including the packed PC/refund. */
    __asm__ volatile("pxor %%xmm5, %%xmm5\n\tpxor %%xmm6, %%xmm6"
                     ::: "xmm5", "xmm6");
#endif
    return 0;
}

int main(void) {
    const uint8_t text[] = {
        0x7b,0x21,0,0,0,0,0,0, /* [r1] = r2 */
        0xb7,0,0,0,42,0,0,0,   /* r0 = 42 */
        0x95,0,0,0,0,0,0,0
    };
    for (int quick = 0; quick <= 1; quick++) {
        uint64_t word = 0;
        TrjittExtRegion region = {UINT64_C(0x400010000), sizeof word,
            (uint8_t *)&word, TRJITT_EXT_REGION_COW, 0};
        TrjittHostConfig cfg = {.max_call_depth = 64, .stack_frame_size = 4096,
            .flags = quick ? TRJITT_HOST_FLAG_QUICK : 0};
        TrjittHostProgram *p;
        int64_t rc = trjitt_host_compile_with_config(text, sizeof text, 0, 3, &cfg, &p);
        assert(rc == 0);
        TrjittNativeCtx s = {.cu = 10, .syscall_trampoline = resolve, .user_data = &region,
            .ext_regions_ptr = &region, .ext_regions_count = 1};
        s.regs[1] = region.vm_addr;
        s.regs[2] = 123;
        s.regs[10] = UINT64_C(0x200001000);
        rc = trjitt_host_exec(p, &s);
        assert(rc == 0 && s.cu == 7 && s.regs[0] == 42 && word == 123);
        trjitt_host_free(p);
    }
    assert(calls == 2);
    puts("COW callback and CU refund passed for Quick and Full");
}
