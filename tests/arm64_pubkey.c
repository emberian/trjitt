/* SPDX-License-Identifier: Apache-2.0
 * tests/arm64_pubkey.c
 * The comparison of two keys at once (`pubkeyEqBranch`) in ARM64 images, run natively against the interpreter: equal and different keys, `jeq` and `jne`, both keys in one region
 * each, a key across two regions that touch, a fault at each of the eight loads, and every number of units from 0 to more than the program needs. Three things stand in front of the
 * comparison in its block: arithmetic, a macro the cold stepper has no word for, and memory accesses. Runs on ARM64 macOS and Linux.
 *   tests/run_lean.sh tests/Arm64Pubkey.lean pubkey.bin
 *   cc -O2 -Iinclude tests/arm64_pubkey.c -o arm64_pubkey && ./arm64_pubkey pubkey.bin
 */
#if !defined(__aarch64__)
int main(void) { return 0; }
#else
#include "trjitt_host.h"
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

static sigjmp_buf back;
static void caught(int s) { siglongjmp(back, s); }
static int64_t no_call(TrjittNativeCtx *c) { c->exit_code = 7; return 7; }

static uint64_t get(FILE *f) {
    uint64_t x;
    if (fread(&x, 8, 1, f) != 1) { fprintf(stderr, "the file ends early\n"); exit(2); }
    return x;
}

static void *load(void *old, FILE *f) {
    size_t n = get(f), size = 1 << 20;
    if (old) munmap(old, size);
    static uint8_t bytes[1 << 20];
    if (n > size || fread(bytes, 1, n, f) != n) { fprintf(stderr, "no image\n"); exit(2); }
#if defined(__APPLE__)
    void *m = mmap(NULL, size, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(m, bytes, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, n);
#else
    void *m = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    memcpy(m, bytes, n);
    mprotect(m, size, PROT_READ | PROT_EXEC);
    __builtin___clear_cache((char *)m, (char *)m + n);
#endif
    return m;
}

int main(int argc, char **argv) {
    FILE *f = argc > 1 ? fopen(argv[1], "rb") : NULL;
    if (!f) { fprintf(stderr, "arm64_pubkey <file of tests/Arm64Pubkey.lean>\n"); return 2; }
    struct sigaction sa = {.sa_handler = caught, .sa_flags = SA_NODEFER};
    int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGALRM};
    for (unsigned i = 0; i < 5; i++) sigaction(sigs[i], &sa, NULL);
    static uint8_t stack[4096];
    void *code = NULL;
    uint64_t tag;
    int image = -1;
    long runs = 0, bad = 0, halts[8] = {0}, worse[64] = {0};
    while (fread(&tag, 8, 1, f) == 1) {
        if (tag == 1) { code = load(code, f); image++; continue; }
        uint64_t n = get(f), data[4][4];
        TrjittExtRegion r[4];
        for (uint64_t i = 0; i < n; i++) {
            uint64_t va = get(f), words = get(f);
            for (int k = 0; k < 4; k++) data[i][k] = get(f);
            r[i] = (TrjittExtRegion){va, 8 * words, (uint8_t *)data[i], TRJITT_EXT_REGION_WRITABLE, i};
        }
        static TrjittNativeCtx c;
        memset(&c, 0, sizeof c);
        for (int i = 0; i < 11; i++) c.regs[i] = get(f);
        c.cu = (int64_t)get(f);
        uint64_t units = (uint64_t)c.cu, code_want = get(f), pc = get(f), cu = get(f), r0 = get(f);
        c.stack_ptr = c.stack_wptr = stack;
        c.stack_len = c.stack_wlen = sizeof stack;
        c.rodata_vaddr = UINT64_C(0x100000000);
        c.ext_regions_ptr = r;
        c.ext_regions_count = n;
        c.syscall_trampoline = no_call;
        c.exit_code = 99;
        runs++;
        halts[code_want & 7]++;
        int sig = sigsetjmp(back, 1);
        if (!sig) { alarm(2); ((trjitt_fn_t)code)(&c); }
        alarm(0);
        if (sig || c.exit_code != code_want || c.halt_pc != pc || (uint64_t)c.cu != cu || (!code_want && c.regs[0] != r0)) {
            bad++;
            if (worse[image & 63]++ < 3)
                printf("image %d, %" PRIu64 " units, %" PRIu64 " regions: signal %d exit %u pc %" PRIu64 " cu %" PRId64 " r0 %" PRIx64 ", expected exit %" PRIu64 " pc %" PRIu64 " cu %" PRId64
                       " r0 %" PRIx64 "\n", image, units, n, sig, c.exit_code, c.halt_pc, c.cu, c.regs[0], code_want, pc, (int64_t)cu, r0);
        }
    }
    printf("%d images, %ld runs, %ld wrong; expected halts:", image + 1, runs, bad);
    for (int i = 0; i < 8; i++) if (halts[i]) printf(" %d: %ld", i, halts[i]);
    puts("");
    return bad != 0;
}
#endif
