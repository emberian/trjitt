/* A raw store inside a windowed region of a block may privatize a copy-on-write
 * account and move its host buffer. A window over the same account that was
 * resolved before the store must not be read afterwards. */
#include "trjitt_host.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint64_t shared_copy[2], private_copy[2];
static unsigned calls;

static int64_t privatize(TrjittNativeCtx *s) {
    TrjittExtRegion *region = s->user_data;
    assert(s->fault_kind == TRJITT_FAULT_STORE_AV);
    memcpy(private_copy, shared_copy, sizeof private_copy);
    region->host_ptr = (uint8_t *)private_copy;
    region->flags = TRJITT_EXT_REGION_WRITABLE;
    calls++;
    return 0;
}

static const struct { const char *name; uint32_t flags; } modes[] = {
    {"Full", 0}, {"Quick", TRJITT_HOST_FLAG_QUICK},
    {"Lazy", TRJITT_HOST_FLAG_LAZY}, {"Compact", TRJITT_HOST_FLAG_COMPACT}};

int main(void) {
    uint8_t text[] = {
        0x79,0x16,0,0,0,0,0,0,   /* r6 = [r1]     window over the account */
        0x79,0x37,0,0,0,0,0,0,   /* r7 = [r3]     window over the other account */
        0x7b,0x24,0,0,0,0,0,0,   /* [r4] = r2     raw store, r4 == r1 */
        0x79,0x10,0,0,0,0,0,0,   /* r0 = [r1]     must read r2 */
        0x79,0x38,8,0,0,0,0,0,   /* r8 = [r3+8] */
        0x95,0,0,0,0,0,0,0
    };
    int failed = 0;
    for (int run = 0; run < 8; run++) {
        const char *name = modes[run / 2].name;
        int immediate = run & 1;
        /* [r4] = r2, or [r4] = 123 as an immediate store. */
        const uint8_t store[2][8] = {{0x7b,0x24,0,0,0,0,0,0}, {0x7a,0x04,0,0,123,0,0,0}};
        memcpy(text + 16, store[immediate], 8);
        memset(private_copy, 0, sizeof private_copy);
        uint64_t other[2] = {5, 6};
        shared_copy[0] = 7;
        TrjittExtRegion regions[2] = {
            {UINT64_C(0x400010000), sizeof shared_copy, (uint8_t *)shared_copy,
             TRJITT_EXT_REGION_COW, 0},
            {UINT64_C(0x400020000), sizeof other, (uint8_t *)other,
             TRJITT_EXT_REGION_WRITABLE, 1}};
        TrjittHostConfig cfg = {.max_call_depth = 64, .stack_frame_size = 4096,
            .flags = modes[run / 2].flags};
        TrjittHostProgram *p;
        int64_t rc = trjitt_host_compile_with_config(text, sizeof text, 0, 3, &cfg, &p);
        assert(rc == 0);
        TrjittNativeCtx s = {.cu = 10, .syscall_trampoline = privatize, .user_data = regions,
            .ext_regions_ptr = regions, .ext_regions_count = 2};
        s.regs[1] = s.regs[4] = regions[0].vm_addr;
        s.regs[2] = 123;
        s.regs[3] = regions[1].vm_addr;
        s.regs[10] = UINT64_C(0x200001000);
        rc = trjitt_host_exec(p, &s);
        printf("%s, %s store: r0 = %llu, expected 123 (cu %lld, exit %u)\n", name,
               immediate ? "immediate" : "register",
               (unsigned long long)s.regs[0], (long long)s.cu, s.exit_code);
        failed |= rc != 0 || s.regs[0] != 123 || s.cu != 4 || private_copy[0] != 123;
        trjitt_host_free(p);
    }
    assert(calls == 8);
    return failed;
}
