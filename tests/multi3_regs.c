// SPDX-License-Identifier: Apache-2.0
// The shared x86-64 stub for a 128-bit multiply that returns in registers, against the formal semantics. The two
// bodies are __multi3 of two platform tools as mainnet programs hold them: the high word comes back in r1 or in r2.
#define main diff_fuzz_main
#define WRAPPER_DEPTH 64
#include "diff_fuzz_gate.c"
#undef main

static const uint64_t HIGH_IN_R1[43] = {
    0xf0082a7bull, 0x12bfull, 0x2000000267ull, 0x2000000277ull, 0x37bfull, 0x2000000767ull,
    0x2000000777ull, 0xf0001a7bull, 0x2000000177ull, 0x70bfull, 0x202full, 0x172full,
    0x35bfull, 0x2000000577ull, 0x56bfull, 0x262full, 0x69bfull, 0x790full,
    0x1000002b7ull, 0x1000008b7ull, 0x169adull, 0x8b7ull, 0x96bfull, 0x2000000667ull,
    0x7bfull, 0x670full, 0x107adull, 0x2b7ull, 0x2000000977ull, 0x2000000867ull,
    0x984full, 0xf008a079ull, 0x32full, 0xf000a079ull, 0x42full, 0x340full,
    0x152full, 0x450full, 0x850full, 0x250full, 0x70bfull, 0x51bfull,
    0x95ull,
};
#define LAST_MOVE 41
static const uint64_t HIGH_IN_R2 = 0x52bfull;

static uint64_t rng = UINT64_C(88172645463325252);
static uint64_t next_word(void) {
    rng ^= rng << 13; rng ^= rng >> 7;
    return rng ^= rng << 17;
}

// a, its upper word, b, its upper word. The first cases fix each of the two carries.
static void operands(uint64_t *a, unsigned k) {
    for (int i = 0; i < 4; i++) a[i] = next_word() >> (next_word() & 63);
    switch (k % 8) {
    case 0: a[0] = a[2] = UINT64_MAX; break;                               // both carries
    case 1: a[0] = UINT64_C(0xb0c11fdecb91ce37); a[2] = UINT64_C(0xd76d4330f1446bea); break;  // the cross carry alone
    case 2: a[0] = UINT64_C(0x1ffffffff); a[2] = UINT64_C(0x1ffffffff); break;  // the low carry alone
    case 3: a[0] = 0; break;
    case 4: a[1] = a[3] = 0; break;
    case 5: a[1] = a[3] = UINT64_MAX; break;
    default: break;
    }
}

static int carries(const uint64_t *a) {
    uint64_t al = (uint32_t)a[0], ah = a[0] >> 32, bl = (uint32_t)a[2], bh = a[2] >> 32;
    uint64_t x = bh * al, cross = x + bl * ah;
    return (cross < x) | (a[0] * a[2] < bl * al) << 1;
}

int main(void) {
    static WrapperGateWorld ref, got;
    unsigned checked = 0, ok = 0, ooc = 0, depth_faults = 0, seen[4] = {0};
    for (int b = 0; b < 2; b++) for (int ver = 0; ver < 4; ver += 3)
        for (int depth = 0; depth < 64; depth = depth ? depth + 1 : 60) {
            static FuzzProg p;
            memset(&p, 0, sizeof p);
            p.sbpf_ver = ver; p.max_depth = 64; p.text_vaddr = MM_RODATA_LEGACY;
            for (int j = 0; j < depth; j++) {
                emit_raw(&p, 0x85, 0, 1, 0, 1);
                emit_raw(&p, 0x95, 0, 0, 0, 0);
            }
            // The comparison sees r0 and the memory only: keep the other registers that the call returns.
            emit_raw(&p, 0x85, 0, 1, 0, 6);
            for (int j = 1; j <= 5; j++) emit_raw(&p, 0x7b, 10, j, (int16_t)(-8 * j), 0);
            emit_raw(&p, 0x95, 0, 0, 0, 0);
            if (p.n_slots + 43 > sizeof(p.code) / 8) { fprintf(stderr, "no room\n"); return 2; }
            uint64_t body[43];
            memcpy(body, HIGH_IN_R1, sizeof body);
            if (b) body[LAST_MOVE] = HIGH_IN_R2;
            memcpy(p.code + 8 * p.n_slots, body, sizeof body);
            p.n_slots += 43;
            TrjittHostProgram *progs[3] = {0};
            for (int m = 0; m < 3; m++) {
                TrjittHostConfig cfg = {.text_vaddr = p.text_vaddr, .max_call_depth = 64, .stack_frame_size = FRAME_SIZE, .flags = ALL_MODES[m].flag};
                int rc = trjitt_host_compile_with_config(p.code, p.n_slots * 8ULL, 0, ver, &cfg, &progs[m]);
                if (rc) { fprintf(stderr, "compile %d body=%d ver=%d mode=%d\n", rc, b, ver, m); return 3; }
            }
            const int entry = depth + 1;
            static const int left[] = {-1, 0, 1, 20, 40, 41, 42, 43, 44, 46, 48, 49, 200, 200, 200, 200, 200};
            for (unsigned j = 0; j < 32 * (sizeof left / sizeof *left); j++) {
                uint64_t args[10];
                for (int z = 0; z < 10; z++) args[z] = next_word();
                operands(args + 1, j % 32);
                const int cu = entry + left[j / 32];
                init_wrapper_gate_world(&ref, ver, cu, 0);
                memcpy(ref.hctx.native.regs, args, sizeof args);
                int64_t rc = 0;
                if (!exec_checked(progs[0], &ref.hctx.native, &rc)) { fprintf(stderr, "reference rc=%ld\n", (long)rc); return 4; }
                for (int m = 1; m < 3; m++) {
                    init_wrapper_gate_world(&got, ver, cu, 0);
                    memcpy(got.hctx.native.regs, args, sizeof args);
                    DiffKind dif = exec_checked(progs[m], &got.hctx.native, &rc) ? compare_wrapper_worlds(&ref, &got) : DIFF_HOST;
                    if (dif != DIFF_NONE) {
                        fprintf(stderr, "body=%d ver=%d depth=%d mode=%d left=%d case=%u diff=%x exit=%u/%u cu=%ld/%ld\n", b, ver, depth, m, left[j / 32],
                            j % 32, dif, ref.hctx.native.exit_code, got.hctx.native.exit_code, (long)ref.hctx.native.cu, (long)got.hctx.native.cu);
                        return 5;
                    }
                    checked++;
                    if (got.hctx.native.exit_code == TRJITT_HOST_EXIT_OK) { ok++; seen[carries(args + 1)]++; }
                    ooc += got.hctx.native.exit_code == TRJITT_HOST_EXIT_OOC;
                    depth_faults += got.hctx.native.exit_code == TRJITT_HOST_EXIT_CALL_DEPTH;
                }
            }
            for (int m = 0; m < 3; m++) trjitt_host_free(progs[m]);
        }
    printf("multi3_regs: %u runs agree with the formal semantics (ok=%u ooc=%u depth=%u, by carries %u %u %u %u)\n",
        checked, ok, ooc, depth_faults, seen[0], seen[1], seen[2], seen[3]);
    return ok && ooc && depth_faults && seen[0] && seen[1] && seen[2] && seen[3] ? 0 : 6;
}
