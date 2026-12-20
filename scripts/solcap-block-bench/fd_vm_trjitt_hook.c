#include "ballet/murmur3/fd_murmur3.h"
#include "flamenco/progcache/fd_progcache_rec.h"
#include "flamenco/vm/fd_vm_private.h"
#include "trjitt_host.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

/* Use the same linear fork and program revision as the loader. Each process
   consumes just one chain (or one repeated block), so competing deployments
   at the same slot on different forks cannot occur. No record pointers live
   past a call. Programs stay pinned through process exit, including CPIs. */
typedef struct item {
  struct item *next;
  fd_pubkey_t prog;
  ulong deploy, feature, size, offset, entry, version;
  uint gates;
  TrjittHostProgram *program;
} item;
static item *cache[256];
static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static ulong compiled, calls;

static TrjittHostProgram *lookup(fd_vm_t *v, fd_progcache_rec_t const *rec) {
  uint bucket = rec->pair.prog.uc[0];
  pthread_mutex_lock(&mutex);
  calls++;
  for (item *i = cache[bucket]; i; i = i->next) {
    if (fd_pubkey_eq(&i->prog, &rec->pair.prog) &&
        i->deploy == rec->deploy_slot && i->feature == rec->feature_slot &&
        i->size == v->text_sz && i->offset == v->text_off &&
        i->entry == v->entry_pc && i->version == v->sbpf_version &&
        i->gates == v->syscall_set) {
      pthread_mutex_unlock(&mutex);
      return i->program;
    }
  }
  item *i = malloc(sizeof(item));
  if (!i)
    abort();
  *i = (item){cache[bucket],    rec->pair.prog,
              rec->deploy_slot, rec->feature_slot,
              v->text_sz,       v->text_off,
              v->entry_pc,      v->sbpf_version,
              v->syscall_set,   NULL};
  uint keys[FD_SBPF_SYSCALL_SLOT_CNT], n = 0;
  for (uint k = 0; k < FD_SBPF_SYSCALL_SLOT_CNT; k++) {
    fd_vm_syscall_t const *s = fd_vm_syscall_tbl + k;
    if (s->gate & v->syscall_set)
      keys[n++] = s->key;
  }
  uint *pairs = malloc(2 * (1 + v->text_cnt) * sizeof(uint));
  if (!pairs)
    abort();
  ulong m = 0;
  if (v->sbpf_version < 3) {
    pairs[m++] = 0x71e3cf81U;
    pairs[m++] = (uint)v->entry_pc;
    if (v->calldests)
      for (uint pc = 0; pc < v->text_cnt; pc++) {
        if (fd_sbpf_calldests_test(v->calldests, pc)) {
          pairs[m++] = fd_pchash(pc);
          pairs[m++] = pc;
        }
      }
  }
  TrjittHostConfig cfg = {
      FD_VM_MEM_MAP_PROGRAM_REGION_START + v->text_off, 64, 4096, 0, 0, 0};
  char const *mode = getenv("TRJITT_OPT_PRESET");
  if (!mode)
    abort();
  if (!strcmp(mode, "quick"))
    cfg.flags = TRJITT_HOST_FLAG_QUICK;
  else if (!strcmp(mode, "compact"))
    cfg.flags = TRJITT_HOST_FLAG_COMPACT;
  else if (!strcmp(mode, "lazy"))
    cfg.flags = TRJITT_HOST_FLAG_LAZY;
  else if (strcmp(mode, "full"))
    abort();
  long rc = trjitt_host_compile_with_registries(
      (uchar const *)v->text, i->size, i->entry, (uint)i->version, &cfg, keys,
      n, pairs, m / 2, &i->program);
  free(pairs);
  if (rc) {
    fprintf(stderr, "compile failure %ld text %lu version %lu\n", rc, i->size,
            i->version);
    exit(2);
  }
  cache[bucket] = i;
  compiled++;

  pthread_mutex_unlock(&mutex);
  return i->program;
}

typedef struct {
  fd_vm_t *vm;
  TrjittExtRegion regions[1000];
} invocation;
static void refresh(TrjittNativeCtx *c) {
  invocation *a = c->user_data;
  fd_vm_t *v = a->vm;
  uint n = v->input_mem_regions_cnt;
  if (!n || n > 1000)
    abort();
  for (uint j = 0; j < n; j++) {
    fd_vm_input_region_t const *r = v->input_mem_regions + j;
    uint flags = r->is_writable ? TRJITT_EXT_REGION_WRITABLE : 0U;
    if (flags && r->address_space_reserved > r->region_sz)
      flags |= TRJITT_EXT_REGION_GROWABLE;
    if (flags && v->acc_region_metas && r->acc_region_meta_idx != ULONG_MAX) {
      uchar *t = v->acc_region_metas[r->acc_region_meta_idx].touched;
      if (t && !*t)
        flags = TRJITT_EXT_REGION_COW;
    }
    a->regions[j] =
        (TrjittExtRegion){FD_VM_MEM_MAP_INPUT_REGION_START + r->vaddr_offset,
                          r->region_sz, (uchar *)r->haddr, flags, j};
  }
  TrjittExtRegion *r = a->regions;
  if (r->vm_addr != FD_VM_MEM_MAP_INPUT_REGION_START)
    abort();
  c->input_ptr = c->input_wptr = r->host_ptr;
  c->input_len = r->len;
  c->input_wlen = (r->flags & TRJITT_EXT_REGION_WRITABLE) ? r->len : 0;
  c->ext_regions_ptr = r + 1;
  c->ext_regions_count = n - 1;
}

static int64_t callback(TrjittNativeCtx *c) {
  fd_vm_t *v = ((invocation *)c->user_data)->vm;
  v->cu = (ulong)c->cu;
  if (c->fault_kind == TRJITT_FAULT_STORE_AV ||
      c->fault_kind == TRJITT_FAULT_LOAD_AV) {
    if (c->fault_vaddr >> 32 != 4 ||
        !fd_vm_find_input_mem_region(
            v, (uint)c->fault_vaddr, c->fault_len,
            (uchar)(c->fault_kind == TRJITT_FAULT_STORE_AV), 0))
      return c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
    refresh(c);
    c->fault_vaddr = c->fault_len = c->fault_kind = c->exit_code = 0;
    return 0;
  }
  fd_vm_syscall_t const *s = fd_vm_syscall_query(c->syscall_id, v->syscall_set);
  if (!s)
    abort();
  memcpy(v->reg, c->regs, sizeof c->regs);
  int err = s->func(v, v->reg[1], v->reg[2], v->reg[3], v->reg[4], v->reg[5]);
  c->regs[0] = v->reg[0];
  c->cu = err == FD_VM_SYSCALL_ERR_COMPUTE_BUDGET_EXCEEDED
              ? 0
              : (long)fd_ulong_min(v->cu, (ulong)c->cu);
  if (err)
    return c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
  refresh(c);
  return 0;
}

int solcap_exec(fd_vm_t *v, fd_progcache_rec_t const *rec);
int solcap_exec(fd_vm_t *v, fd_progcache_rec_t const *rec) {
  TrjittHostProgram *p = lookup(v, rec);
  fd_vm_mem_init_full(v);
  invocation a;
  a.vm = v;
  TrjittNativeCtx c = {.cu = (long)v->cu,
                       .syscall_trampoline = callback,
                       .user_data = &a,
                       .rodata_ptr = (uchar *)v->rodata,
                       .rodata_len = v->rodata_sz,
                       .rodata_vaddr = v->sbpf_version >= 3
                                           ? 0UL
                                           : FD_VM_MEM_MAP_PROGRAM_REGION_START,
                       .stack_ptr = v->stack,
                       .stack_wptr = v->stack,
                       .stack_len = FD_VM_STACK_MAX,
                       .stack_wlen = FD_VM_STACK_MAX,
                       .heap_ptr = v->heap,
                       .heap_wptr = v->heap,
                       .heap_len = v->heap_max,
                       .heap_wlen = v->heap_max};
  memcpy(c.regs, v->reg, sizeof c.regs);
  refresh(&c);
  long rc = trjitt_host_exec(p, &c);
  memcpy(v->reg, c.regs, sizeof c.regs);
  v->cu = c.cu > 0 ? (ulong)c.cu : 0;
  v->pc = c.halt_pc;
  switch (rc) {
  case TRJITT_HOST_EXIT_OK:
    return FD_VM_SUCCESS;
  case TRJITT_HOST_EXIT_OOC:
    v->cu = 0;
    return FD_VM_ERR_EBPF_EXCEEDED_MAX_INSTRUCTIONS;
  case TRJITT_HOST_EXIT_DIV_ZERO:
    return c.fault_kind == TRJITT_FAULT_DIV_OVERFLOW
               ? FD_VM_ERR_EBPF_DIVIDE_OVERFLOW
               : FD_VM_ERR_EBPF_DIVIDE_BY_ZERO;
  case TRJITT_HOST_EXIT_ACCESS_VIOL:
    v->segv_vaddr = c.fault_vaddr;
    v->segv_access_len = c.fault_len;
    v->segv_access_type = c.fault_kind == TRJITT_FAULT_STORE_AV
                              ? FD_VM_ACCESS_TYPE_ST
                              : FD_VM_ACCESS_TYPE_LD;
    return fd_vm_generate_access_violation(v->segv_vaddr, v->sbpf_version);
  case TRJITT_HOST_EXIT_CALL_DEPTH:
    return FD_VM_ERR_EBPF_CALL_DEPTH_EXCEEDED;
  case TRJITT_HOST_EXIT_INVALID_CALL:
    return FD_VM_ERR_EBPF_CALL_OUTSIDE_TEXT_SEGMENT;
  case TRJITT_HOST_EXIT_OVERRUN:
    return FD_VM_ERR_EBPF_EXECUTION_OVERRUN;
  case TRJITT_HOST_EXIT_SYSCALL_ABORT:
    return FD_VM_ERR_EBPF_SYSCALL_ERROR;
  default:
    abort();
  }
}
__attribute__((destructor)) static void report(void) {
  ulong code_bytes = 0;
  for (uint j = 0; j < 256; j++)
    for (item *i = cache[j]; i; i = i->next)
      code_bytes += trjitt_host_code_len(i->program);
  fprintf(stderr, "native calls %lu compiles %lu bytes %lu\n", calls, compiled,
          code_bytes);
}
