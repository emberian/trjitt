/* Controlled SVMPROD1 benchmark only. Three immutable programs, fixed-size
   accounts and successful transfers. The normal loader and nested CPI both
   reach the same link-time VM hook. */
#include "fd_svm_mini.h"
#include "../context/fd_exec_instr_ctx.h"
#include "../../vm/fd_vm_private.h"
#include "../../../disco/fd_txn_p.h"
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include <sys/mman.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK 1000UL
#define COUNT (20UL * BLOCK)
#define LOCAL (64UL * 9UL)
static fd_acc_t accounts[LOCAL + 9];
static uchar shard[LOCAL + 9];
static fd_txn_p_t txs[COUNT];
static ulong cu[COUNT];
static LeanSvmCompiledProgram *jit[3];
static _Thread_local ulong calls;

static void map_input(TrjittNativeCtx *ctx, fd_vm_t *vm, TrjittExtRegion *extra) {
  fd_vm_input_region_t *r = vm->input_mem_regions;
  FD_TEST(vm->input_mem_regions_cnt && vm->input_mem_regions_cnt <= 32 && !r->vaddr_offset &&
          r->is_writable);
  ctx->input_ptr = ctx->input_wptr = (uchar *)r->haddr;
  ctx->input_len = ctx->input_wlen = r->region_sz;
  ctx->ext_regions_ptr = extra;
  ctx->ext_regions_count = vm->input_mem_regions_cnt - 1U;
  for (uint i = 1; i < vm->input_mem_regions_cnt; i++) {
    /* The interpreter marks these on the first store. Direct JIT
       stores bypass that path. In this fixed successful workload every
       writable account data region is written (pool or token pair). */
    if (r[i].is_writable && r[i].acc_region_meta_idx != ULONG_MAX) {
      uchar *touched = vm->acc_region_metas[r[i].acc_region_meta_idx].touched;
      if (touched)
        *touched = 1;
    }
    extra[i - 1] = (TrjittExtRegion){FD_VM_MEM_MAP_INPUT_REGION_START + r[i].vaddr_offset,
                                     r[i].region_sz, (uchar *)r[i].haddr,
                                     r[i].is_writable ? TRJITT_EXT_REGION_WRITABLE : 0U, i + 3U};
  }
}

static int64_t dispatch(TrjittNativeCtx *ctx) {
  fd_vm_t *vm = ctx->user_data;
  fd_vm_syscall_t const *s = fd_vm_syscall_query(ctx->syscall_id, vm->syscall_set);
  FD_TEST(s && ctx->cu >= 0);
  vm->cu = (ulong)ctx->cu;
  memcpy(vm->reg, ctx->regs, sizeof(ctx->regs));
  int err = s->func(vm, vm->reg[1], vm->reg[2], vm->reg[3], vm->reg[4], vm->reg[5]);
  ctx->cu = (long)vm->cu;
  if (err)
    ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
  else
    ctx->regs[0] = vm->reg[0];
  /* CPI may have replaced an account backing. */
  if (ctx->syscall_id == 0xa22b9eabU || ctx->syscall_id == 0xd7449092U)
    map_input(ctx, vm, (TrjittExtRegion *)ctx->ext_regions_ptr);
  else
    trjitt_host_regions_unchanged(ctx);
  return ctx->exit_code;
}

int __real_fd_vm_exec_notrace(fd_vm_t *);
int __wrap_fd_vm_exec_notrace(fd_vm_t *vm) {
  calls++;
  if (!jit[0])
    return __real_fd_vm_exec_notrace(vm);
  fd_pubkey_t const *key = NULL;
  FD_TEST(!fd_exec_instr_ctx_get_last_program_key(vm->instr_ctx, &key));
  uint id = 0;
  while (id < 3 && memcmp(key, accounts[LOCAL + 3 + 2 * id].pubkey, 32))
    id++;
  FD_TEST(id < 3);
  fd_vm_mem_init_full(vm);
  TrjittExtRegion ext[31];
  TrjittNativeCtx ctx = {.cu = (long)vm->cu,
                         .syscall_trampoline = dispatch,
                         .user_data = vm,
                         .stack_ptr = vm->stack,
                         .stack_wptr = vm->stack,
                         .stack_len = vm->stack_clean,
                         .stack_wlen = vm->stack_clean,
                         .heap_ptr = vm->heap,
                         .heap_wptr = vm->heap,
                         .heap_len = vm->heap_clean,
                         .heap_wlen = vm->heap_clean};
  memcpy(ctx.regs, vm->reg, sizeof(ctx.regs));
  map_input(&ctx, vm, ext);
  long rc = trjitt_host_exec_program(jit[id], &ctx);
  if (rc)
    FD_LOG_ERR(("program %u native exit %ld CU %ld", id, rc, ctx.cu));
  vm->cu = (ulong)ctx.cu;
  vm->reg[0] = ctx.regs[0];
  return FD_VM_SUCCESS;
}

static void read_exact(FILE *f, void *buf, ulong n) { FD_TEST(fread(buf, 1, n, f) == n); }
static ulong word(FILE *f) {
  ulong n;
  read_exact(f, &n, 8);
  return n;
}
static void load(char const *path, int mode) {
  FILE *f = fopen(path, "rb");
  FD_TEST(f);
  char magic[8];
  read_exact(f, magic, 8);
  FD_TEST(!memcmp(magic, "SVMPROD1", 8) && word(f) == LOCAL + 9);
  for (ulong i = 0; i < LOCAL + 9; i++) {
    fd_acc_t *a = &accounts[i];
    shard[i] = (uchar)fgetc(f);
    FD_TEST(i < LOCAL ? shard[i] == i / 9 : shard[i] == 255);
    a->executable = (uchar)fgetc(f);
    read_exact(f, a->pubkey, 32);
    read_exact(f, a->owner, 32);
    a->lamports = word(f);
    ulong n = word(f);
    FD_TEST(n <= 10485760);
    a->data_len = (uint)n;
    a->data = malloc(n + 1);
    read_exact(f, a->data, n);
  }
  for (ulong i = 0; i < COUNT; i++) {
    ulong n = word(f);
    FD_TEST(n <= sizeof(txs[i].payload));
    read_exact(f, txs[i].payload, n);
    txs[i].payload_sz = (ushort)n;
    FD_TEST(fd_txn_parse(txs[i].payload, n, TXN(&txs[i]), NULL));
  }
  FD_TEST(fgetc(f) == EOF);
  fclose(f);
  if (mode >= 0)
    for (uint i = 0; i < 3; i++) {
      fd_acc_t *a = &accounts[LOCAL + 4 + 2 * i];
      FD_TEST(a->data_len > 45 && !lean_svm_jit_compile_program_with_mode(
                                      a->data + 45, a->data_len - 45UL, (uint)mode, &jit[i]));
    }
}

typedef struct {
  fd_svm_mini_t *mini;
  ulong bank, id, count;
} Tile;
static Tile tiles[8];
static ulong threads;
static pthread_barrier_t barrier;

/* Distinct anonymous, lazily paged workspaces for independent execution banks. */
static void setup(Tile *tile, ulong id) {
  fd_svm_mini_limits_t limits[1];
  fd_svm_mini_limits_default(limits);
  limits->max_accounts = 32768;
  limits->max_live_slots = 32;
  limits->max_txn_per_slot = 1024;
  ulong data = fd_svm_mini_wksp_data_max(limits);
  ulong parts = fd_wksp_part_max_est(data, 64UL << 10);
  ulong size = fd_ulong_align_up(fd_wksp_footprint(parts, data), 4096);
  void *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  FD_TEST(mem != MAP_FAILED);
  char name[32];
  snprintf(name, sizeof name, "producer%lu", id);
  fd_wksp_t *wksp = fd_wksp_join(fd_wksp_new(mem, name, 1U, parts, data));
  FD_TEST(wksp && !fd_shmem_join_anonymous(name, FD_SHMEM_JOIN_MODE_READ_WRITE, wksp, mem, 4096,
                                           size / 4096));
  tile->id = id;
  tile->mini = fd_svm_mini_create(wksp, limits);
  fd_svm_mini_params_t params[1];
  fd_svm_mini_params_default(params);
  params->slots_per_epoch = 432000;
  tile->bank = fd_svm_mini_reset(tile->mini, params);
  for (ulong i = 0; i < LOCAL + 9; i++)
    if (shard[i] == 255 || shard[i] % threads == id)
      fd_svm_mini_put_account_rooted(tile->mini, &accounts[i]);
}

static void execute(Tile *tile, fd_bank_t *bank, ulong g, int warm) {
  fd_runtime_t *rt = tile->mini->runtime;
  fd_txn_in_t in = {.txn = &txs[g], .index_in_slot = g % BLOCK};
  fd_txn_out_t out;
  fd_runtime_prepare_and_execute_txn(rt, bank, &in, &out);
  if (!out.err.is_committable || out.err.txn_err || out.err.is_noop)
    FD_LOG_ERR(("tx %lu failed txn=%d exec=%d custom=%u", g, out.err.txn_err, out.err.exec_err,
                out.err.custom_err));
  if (warm) {
    out.err.is_committable = 0;
    fd_runtime_cancel_txn(rt, bank, &in, &out);
    return;
  }
  cu[g] = out.details.compute_budget.compute_unit_limit - out.details.compute_budget.compute_meter;
  fd_runtime_commit_txn(rt, bank, &in, &out);
  FD_TEST(out.err.is_committable && !out.err.txn_err);
}

static void *worker(void *arg) {
  Tile *tile = arg;
  for (ulong block = 0; block < 20; block++) {
    tile->bank = fd_svm_mini_attach_child(tile->mini, tile->bank, block + 2);
    fd_bank_t *bank = fd_svm_mini_bank(tile->mini, tile->bank);
    if (!block) {
      for (ulong i = tile->id; i < 64; i += threads)
        execute(tile, bank, i, 1);
      calls = 0;
    }
    pthread_barrier_wait(&barrier);
    pthread_barrier_wait(&barrier);
    for (ulong t = tile->id; t < BLOCK; t += threads)
      execute(tile, bank, block * BLOCK + t, 0);
    pthread_barrier_wait(&barrier);
    // Wait for the timer before starting slot-boundary work.
    pthread_barrier_wait(&barrier);
    if (block < 19)
      fd_svm_mini_freeze(tile->mini, tile->bank);
  }
  tile->count = calls;
  return NULL;
}

static long now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000L + t.tv_nsec;
}
static int cmp(void const *a, void const *b) {
  double x = *(double const *)a, y = *(double const *)b;
  return (x > y) - (x < y);
}
static void digest(uchar const *h) {
  for (uint i = 0; i < 32; i++)
    printf("%02x", h[i]);
}

int main(int argc, char **argv) {
  fd_boot(&argc, &argv);
  FD_TEST(argc == 4);
  threads = strtoul(argv[2], NULL, 10);
  FD_TEST(threads == 1 || threads == 8);
  int mode = atoi(argv[3]);
  FD_TEST(mode == -1 || mode == 1 || mode == 2 || mode == 4);
  load(argv[1], mode);
  pthread_t workers[8];
  FD_TEST(!pthread_barrier_init(&barrier, NULL, (uint)threads + 1U));
  for (ulong i = 0; i < threads; i++)
    setup(tiles + i, i);
  pthread_attr_t attr;
  FD_TEST(!pthread_attr_init(&attr) && !pthread_attr_setstacksize(&attr, 64UL << 20));
  for (ulong i = 0; i < threads; i++)
    FD_TEST(!pthread_create(workers + i, &attr, worker, tiles + i));
  pthread_attr_destroy(&attr);
  double ms[20], total = 0;
  for (uint i = 0; i < 20; i++) {
    pthread_barrier_wait(&barrier);
    long start = now();
    pthread_barrier_wait(&barrier);
    pthread_barrier_wait(&barrier);
    ms[i] = (double)(now() - start) * 1e-6;
    pthread_barrier_wait(&barrier);
    total += ms[i];
  }
  ulong count = 0, units = 0;
  for (ulong i = 0; i < threads; i++) {
    pthread_join(workers[i], NULL);
    count += tiles[i].count;
  }
  pthread_barrier_destroy(&barrier);
  FD_TEST(count);
  for (ulong i = 0; i < COUNT; i++)
    units += cu[i];
  fd_sha256_t state[1];
  fd_sha256_init(state);
  for (ulong i = 0; i < LOCAL; i++) {
    Tile *tile = tiles + shard[i] % threads;
    fd_accdb_t *db = tile->mini->runtime->accdb;
    fd_acc_t a =
        fd_accdb_read_one(db, fd_svm_mini_fork_id(tile->mini, tile->bank), accounts[i].pubkey);
    FD_TEST(a.data_len == accounts[i].data_len);
    fd_sha256_append(state, a.pubkey, 32);
    fd_sha256_append(state, a.owner, 32);
    fd_sha256_append(state, &a.lamports, 8);
    if (a.data_len)
      fd_sha256_append(state, a.data, a.data_len);
    fd_accdb_unread_one(db, &a);
  }
  printf("blocks");
  for (uint i = 0; i < 20; i++)
    printf(",%.6f", ms[i]);
  puts("");
  qsort(ms, 20, sizeof(double), cmp);
  printf("producer,%.3f,%.1f,%.3f,%.3f,%lu,", total, 20000000. / total, (ms[9] + ms[10]) / 2.,
         ms[18], units);
  uchar h[32];
  fd_sha256_fini(state, h);
  digest(h);
  printf(",");
  fd_sha256_hash(cu, sizeof cu, h);
  digest(h);
  printf(",%lu\n", count);
  for (uint i = 0; i < 3; i++)
    if (jit[i])
      lean_svm_jit_free_program(jit[i]);
  fd_halt();
  return 0;
}
