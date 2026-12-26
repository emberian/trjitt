/* For LD_PRELOAD under the two `stopped.rs`: a machine without memory for more code. It is so from the moment
 * `trjitt_test_no_memory` is set, or behind the first TRJITT_NO_MEMORY_AFTER mappings that become executable. */
#include <errno.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

int trjitt_test_no_memory;
static int made;
int mprotect(void *p, size_t n, int prot) {
    const char *after = getenv("TRJITT_NO_MEMORY_AFTER");
    if (after && (prot & PROT_EXEC) && __atomic_fetch_add(&made, 1, __ATOMIC_RELAXED) >= atoi(after)) trjitt_test_no_memory = 1;
    if (trjitt_test_no_memory) { errno = ENOMEM; return -1; }
    return (int)syscall(SYS_mprotect, p, n, prot);
}
