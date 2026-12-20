// Single-threaded adapter for the Firedancer ELF loader, verifier and interpreter.
// Compile the upstream VM unchanged. Supply replay callbacks in its syscall table.
#include "flamenco/vm/fd_vm_private.h"
#include "flamenco/runtime/tests/fd_dump_pb.h"
#include "trjitt_host.h"
#include <assert.h>
#ifdef NDEBUG
#error Replay requires the adapter checks
#endif
#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>

extern int apply_event(void *, uint32_t, uint64_t *, int64_t *);

static fd_vm_t vm;
static void *context;
static TrjittExtRegion *inputs;

static void map_inputs(fd_vm_input_region_t *dest, TrjittExtRegion const *src, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        assert(src[i].len <= UINT_MAX);
        // Only recorded syscall effects may change mappings. Do not grant
        // implicit account growth into spare address space on guest stores.
        dest[i] = (fd_vm_input_region_t){
            .vaddr_offset = src[i].vm_addr - FD_VM_MEM_MAP_INPUT_REGION_START,
            .haddr = (ulong)src[i].host_ptr,
            .region_sz = (uint)src[i].len,
            .address_space_reserved = src[i].len,
            .is_writable = src[i].flags & TRJITT_EXT_REGION_WRITABLE,
            .acc_region_meta_idx = ULONG_MAX
        };
    }
}

void *fd_prepare(TrjittExtRegion *r, size_t n) {
    assert(n >= 3 && n - 2 <= UINT_MAX);
    fd_vm_input_region_t *regions = calloc(n - 2, sizeof(*regions));
    assert(regions);
    map_inputs(regions, r + 2, n - 2);
    return regions;
}

static int replay(fd_vm_t *v, uint key) {
    assert(v == &vm && v->cu <= INT64_MAX);
    int64_t cu = (int64_t)v->cu;
    int rc = apply_event(context, key, v->reg, &cu);
    v->cu = (ulong)cu;
    if (rc & 2) {
        map_inputs(v->input_mem_regions, inputs, v->input_mem_regions_cnt);
        v->region_ld_sz[FD_VM_INPUT_REGION] = v->region_st_sz[FD_VM_INPUT_REGION] = 0;
    }
    return rc & 1 ? FD_VM_SYSCALL_ERR_ABORT : FD_VM_SUCCESS;
}

#define CALLBACK(key, name, fn, gate) \
    static int replay_##fn(void *v, ulong a, ulong b, ulong c, ulong d, ulong e) { \
        return replay(v, key); \
    }
FD_SBPF_SYSCALLS(CALLBACK)
#define SLOT(key, name, fn, gate) [FD_SBPF_SYSCALL_SLOT(key)] = { key, gate, replay_##fn, name },
fd_vm_syscall_t const fd_vm_syscall_tbl[FD_SBPF_SYSCALL_SLOT_CNT] = {
    FD_SBPF_SYSCALLS(SLOT)
};

static uint gates(ulong version) {
    return version >= FD_SBPF_V3 ? FD_SBPF_SYSCALL_ALL
                                 : FD_SBPF_SYSCALL_ALL & ~FD_SBPF_SYSCALL_MULTI3;
}

static void init_vm(fd_sbpf_program_t const *p, ulong heap, ulong cu, ulong *regs,
                    fd_vm_input_region_t *regions, uint n) {
    assert(fd_vm_init(&vm, NULL, heap, cu, p->rodata, p->rodata_sz, p->text,
        p->info.text_cnt, p->info.text_off, p->info.text_sz, p->entry_pc, p->calldests,
        p->info.sbpf_version, NULL, NULL, regions, n, NULL, 0, 0, regs));
    vm.syscall_set = gates(p->info.sbpf_version);
}

static void *allocate(ulong size) {
    void *mem;
    assert(!posix_memalign(&mem, fd_sbpf_program_align(), size));
    return mem;
}

void *fd_load(uchar const *elf, ulong len, ulong *metadata) {
    fd_sbpf_loader_config_t cfg = { .sbpf_max_version = FD_SBPF_V3 };
    fd_sbpf_elf_info_t info;
    int rc = fd_sbpf_elf_peek(&info, elf, len, &cfg);
    if (rc) { fprintf(stderr, "fd_sbpf_elf_peek %d\n", rc); abort(); }
    fd_sbpf_program_t *p = fd_sbpf_program_new(allocate(fd_sbpf_program_footprint(&info)),
                                              &info, allocate(info.load_buf_sz));
    assert(p);
    // Passing non-null scratch selects legacy relocation into a full ELF buffer.
    void *scratch = fd_sbpf_loader_is_legacy_lenient(&info) ? allocate(len) : NULL;
    rc = fd_sbpf_program_load(p, elf, len, gates(info.sbpf_version), &cfg, scratch, scratch ? len : 0);
    free(scratch);
    if (rc) { fprintf(stderr, "fd_sbpf_program_load %d\n", rc); abort(); }
    assert(fd_vm_join(fd_vm_new(&vm)) == &vm);
    ulong regs[FD_VM_REG_CNT] = {0};
    init_vm(p, 0, 0, regs, NULL, 0);
    rc = fd_vm_validate(&vm);
    if (rc) { fprintf(stderr, "fd_vm_validate %d\n", rc); abort(); }
    metadata[0] = p->entry_pc;
    metadata[1] = p->info.text_cnt;
    metadata[2] = p->info.sbpf_version;
    return p;
}

void fd_unload(fd_sbpf_program_t *p) {
    void *rodata = p->rodata;
    free(fd_sbpf_program_delete(p));
    free(rodata);
}

int64_t fd_execute(fd_sbpf_program_t const *p, void *state, TrjittExtRegion *r,
                   size_t n, ulong *regs, int64_t *cu, void *regions) {
    context = state;
    inputs = r + 2;
    init_vm(p, r[1].len, *cu, regs, regions, (uint)(n - 2));
    assert(vm.reg[10] == regs[10] && r[0].len == FD_VM_STACK_MAX);
    // Install the harness's pre-zeroed backing store in the VM translation
    // cache. Both clean bounds are at capacity, so lazy growth is unnecessary.
    vm.stack_clean = r[0].len;
    vm.heap_clean = r[1].len;
    for (uint i = 0; i < 2; ++i) {
        uint j = FD_VM_STACK_REGION + i;
        vm.region_haddr[j] = (ulong)r[i].host_ptr;
        vm.region_ld_sz[j] = vm.region_st_sz[j] = (uint)r[i].len;
    }
    int rc = fd_vm_exec_notrace(&vm);
    regs[0] = vm.reg[0];
    *cu = (int64_t)vm.cu;
    switch (rc) {
        case FD_VM_SUCCESS: return TRJITT_HOST_EXIT_OK;
        case FD_VM_ERR_EBPF_SYSCALL_ERROR: return TRJITT_HOST_EXIT_SYSCALL_ABORT;
        case FD_VM_ERR_EBPF_EXCEEDED_MAX_INSTRUCTIONS: return TRJITT_HOST_EXIT_OOC;
        case FD_VM_ERR_EBPF_ACCESS_VIOLATION: return TRJITT_HOST_EXIT_ACCESS_VIOL;
        default: fprintf(stderr, "fd_vm_exec_notrace %d pc %lu\n", rc, vm.pc); abort();
    }
}

// No validator logging subsystem or protobuf capture in this process.
void fd_dump_vm_syscall_to_protobuf(fd_vm_t const *v, char const *name) { abort(); }
long fd_log_wallclock(void) { return 0; }
char const *fd_log_private_0(char const *fmt, ...) {
    static char buf[1024];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(buf, sizeof buf, fmt, ap);
    va_end(ap);
    return buf;
}
void fd_log_private_1(int l, long t, char const *file, int line, char const *fn, char const *msg) {
    fprintf(stderr, "%s:%d %s: %s\n", file, line, fn, msg);
}
void fd_log_private_2(int l, long t, char const *file, int line, char const *fn, char const *msg) {
    fd_log_private_1(l, t, file, line, fn, msg);
    abort();
}
