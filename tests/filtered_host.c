/* SPDX-License-Identifier: Apache-2.0 */
/* A host may load the library and then put a system call filter on its process: mmap only readable and writable, or without access. Making a
 * worker, which recording a path does, has to get by with that. The filter kills, so a mapping made too late ends the child. Linux. */
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include "trjitt_sim_engine.h"

static int filter(void) {
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_mmap, 0, 4),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[2])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, PROT_READ | PROT_WRITE, 2, 0),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, PROT_NONE, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog p = { sizeof f / sizeof *f, f };
    return prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &p);
}

/* What a child under the filter comes to: its exit code, or minus the signal that ended it. */
static int under_filter(int (*run)(TrjittSimSnapshot *), TrjittSimSnapshot *snap) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid == 0) _exit(filter() ? 77 : run(snap));
    int st = 0;
    if (pid < 0 || waitpid(pid, &st, 0) != pid) return 99;
    return WIFSIGNALED(st) ? -WTERMSIG(st) : WEXITSTATUS(st);
}
static int late(TrjittSimSnapshot *snap) { (void)snap; return mmap(NULL, 4096, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) == MAP_FAILED; }
static int worker(TrjittSimSnapshot *snap) {
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    if (w) trjitt_sim_worker_free(w);
    return !w;
}

int main(void) {
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1, 100);
    if (!snap) return 1;
    int l = under_filter(late, snap), w = under_filter(worker, snap);
    if (l == 77) { puts("filtered_host: this system installs no filter"); return 77; }
    printf("filtered_host: a late read-only mapping ends with %d (wanted %d), a worker with %d (wanted 0)\n", l, -SIGSYS, w);
    return l != -SIGSYS || w != 0;
}
