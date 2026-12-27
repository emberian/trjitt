/* SPDX-License-Identifier: Apache-2.0
 * tests/arm64_multi3.c
 * Direct calls of certified __multi3 bodies in ARM64 images, run natively against the interpreter: exit code, halt PC and meter at every number of units from 0 to more than the
 * program needs, so the shared routine both answers and refuses, and the result and both stack frames where the program ends.
 *   tests/run_lean.sh tests/Arm64Multi3.lean multi3.bin
 *   cc -O2 -Iinclude tests/arm64_multi3.c -o arm64_multi3 && ./arm64_multi3 multi3.bin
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
static uint8_t stack[64 * 4096];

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

static uint64_t digest(void) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (int i = 0; i < 1024; i++) {
        uint64_t x;
        memcpy(&x, stack + 8 * i, 8);
        h = (h ^ x) * UINT64_C(1099511628211);
    }
    return h;
}

int main(int argc, char **argv) {
    FILE *f = argc > 1 ? fopen(argv[1], "rb") : NULL;
    if (!f) { fprintf(stderr, "arm64_multi3 <file of tests/Arm64Multi3.lean>\n"); return 2; }
    struct sigaction sa = {.sa_handler = caught, .sa_flags = SA_NODEFER};
    int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGALRM};
    for (unsigned i = 0; i < 5; i++) sigaction(sigs[i], &sa, NULL);
    void *code = NULL;
    uint64_t tag;
    int image = -1, shown = 0;
    long runs = 0, bad = 0, ok = 0, stacks = 0;
    while (fread(&tag, 8, 1, f) == 1) {
        if (tag == 1) { code = load(code, f); image++; continue; }
        static TrjittNativeCtx c;
        memset(&c, 0, sizeof c);
        memset(stack, 0, 2 * 4096);
        for (int i = 0; i < 11; i++) c.regs[i] = get(f);
        c.cu = (int64_t)get(f);
        uint64_t units = (uint64_t)c.cu, want = get(f), pc = get(f), cu = get(f), r0 = get(f), sum = get(f);
        c.stack_ptr = c.stack_wptr = stack;
        c.stack_len = c.stack_wlen = sizeof stack;
        c.rodata_vaddr = UINT64_C(0x100000000);
        c.syscall_trampoline = no_call;
        c.exit_code = 99;
        runs++;
        ok += want == 0;
        stacks += sum != 0;
        int sig = sigsetjmp(back, 1);
        if (!sig) { alarm(2); ((trjitt_fn_t)code)(&c); }
        alarm(0);
        if (sig || c.exit_code != want || c.halt_pc != pc || (uint64_t)c.cu != cu || (!want && c.regs[0] != r0) || (sum && digest() != sum)) {
            bad++;
            if (shown++ < 12)
                printf("image %d, %" PRIu64 " units: signal %d exit %u pc %" PRIu64 " cu %" PRId64 " r0 %" PRIx64 ", expected exit %" PRIu64 " pc %" PRIu64 " cu %" PRId64 " r0 %" PRIx64 "%s\n",
                       image, units, sig, c.exit_code, c.halt_pc, c.cu, c.regs[0], want, pc, (int64_t)cu, r0, sum && digest() != sum ? ", another stack" : "");
        }
    }
    printf("%d images, %ld runs, %ld ended, %ld stacks compared, %ld wrong\n", image + 1, runs, ok, stacks, bad);
    return bad != 0 || !ok || !stacks;
}
#endif
