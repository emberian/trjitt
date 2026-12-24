/* SPDX-License-Identifier: Apache-2.0 */
/* A process may end while the library still compiles in the background: from `main` or by `exit` on another thread, with tiered and
 * asynchronous handles in every stage. It has to end with the code it gave, and not by a signal.
 *   exit_while_compiling [RUNS]      (default 60 processes, four at a time)
 * Each is this program again with a number, which says when it leaves and how. Run from the repository root, with corpus/mainnet. */
#define _GNU_SOURCE
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { LEFT = 42 };
static const char *const FILES[] = {"spl_token.so", "spl_token_2022.so", "raydium_cpmm.so", "orca_whirlpool.so", "pump_fun.so"};

static void nap(unsigned us) { nanosleep(&(struct timespec){.tv_sec = us / 1000000U, .tv_nsec = (long)(us % 1000000U) * 1000L}, NULL); }
static void *leaves(void *us) { nap((unsigned)(uintptr_t)us); exit(LEFT); }

static int child(unsigned k) {
    const unsigned wait_us = (k * 7919U) % 150000U; int made = 0;
    pthread_t t; if (k % 2U && pthread_create(&t, NULL, leaves, (void *)(uintptr_t)(20000U + wait_us))) return 3;
    for (size_t i = 0; i < sizeof(FILES) / sizeof(*FILES); i++) {
        char path[128]; snprintf(path, sizeof(path), "corpus/mainnet/%s", FILES[i]);
        FILE *f = fopen(path, "rb"); if (!f) continue;
        fseek(f, 0, SEEK_END); const size_t n = (size_t)ftell(f); rewind(f);
        uint8_t *b = malloc(n); if (!b || fread(b, 1, n, f) != n) return 3;
        fclose(f);
        LeanSvmCompiledProgram *p = NULL;
        if (lean_svm_jit_compile_program_with_mode(b, n, LEAN_SVM_MODE_TIERED, &p)) return 4;
        made++;
        /* after a second call a program is compiled again in the background */
        for (int j = 0; j < 3; j++) { TrjittNativeCtx x = {.cu = 4}; trjitt_host_exec_program(p, &x); }
    }
    /* a small text whose handle has no code yet */
    static const uint8_t text[] = {0xb7, 0, 0, 0, 42, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0};
    TrjittHostConfig c = {.max_call_depth = 64, .flags = TRJITT_HOST_FLAG_ASYNC}; TrjittHostProgram *h = NULL;
    if (trjitt_host_compile_async(text, sizeof(text), 0, 3, &c, &h)) return 5;
    if (!made) return 6;
    if (k % 2U) for (;;) pause();
    nap(wait_us);
    return LEFT;
}

int main(int argc, char **argv) {
    if (argc > 2 && !strcmp(argv[1], "--child")) return child((unsigned)atoi(argv[2]));
    const unsigned runs = argc > 1 ? (unsigned)atoi(argv[1]) : 60U; unsigned started = 0, live = 0, bad = 0;
    while (started < runs || live) {
        if (started < runs && live < 4U) {
            char k[16]; snprintf(k, sizeof(k), "%u", started);
            const pid_t p = fork();
            if (p < 0) { perror("fork"); return 1; }
            if (!p) { execl(argv[0], argv[0], "--child", k, (char *)NULL); _exit(7); }
            started++; live++; continue;
        }
        int st = 0; if (wait(&st) < 0) { perror("wait"); return 1; }
        live--;
        if (WIFSIGNALED(st)) { bad++; fprintf(stderr, "a process ended by signal %d (%s)\n", WTERMSIG(st), strsignal(WTERMSIG(st))); }
        else if (WEXITSTATUS(st) != LEFT) { bad++; fprintf(stderr, "a process returned %d and not %d\n", WEXITSTATUS(st), LEFT); }
    }
    printf("%u processes left while the library compiled, %u of them badly\n", runs, bad);
    return bad != 0;
}
