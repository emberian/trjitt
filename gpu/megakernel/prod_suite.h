// Each slot has one live submission, including dependency construction,
// ingress and commit receipts. The verification pass is untimed.
#include <sys/wait.h>
#include <unistd.h>

enum {
  MAX_EDGES = 3 * N,
  HEADER = 13027 + 16 * PAIRS,
  ENTRY = HEADER + 6,
  STATUS_OFFSET = (270 * N + 8) * 4
};
typedef struct {
  Inputs in;
  uint32_t edges[MAX_EDGES];
} Packet;

// Chain conflicting writers and retain outstanding readers until the next
// write. All earlier hazards are then represented by paths. A reader of
// the optional liquidity guard has at most one outgoing WAR edge.
static unsigned plan(Packet *p) {
  unsigned last[ACCOUNTS] = {0}, readers[ACCOUNTS] = {0}, link[N];
  unsigned heads[N] = {0}, to[MAX_EDGES], next[MAX_EDGES], used = 0;
  for (unsigned i = 0; i < N; i++) {
    Wire *t = &p->in.tx[i];
    t->tickets = t->kind == SWAP; // independent PDA prerequisite
    unsigned deps[] = {PAYERS + t->src % USERS,
                       t->src,
                       t->dst,
                       t->kind == SWAP ? t->pool : t->src2,
                       t->dst2,
                       t->oracle};
    unsigned writes = t->kind == TWO ? 5 : t->kind == SWAP ? 4 : 3;
    for (unsigned k = 0; k < 6; k++) {
      if (k >= writes && k < 5)
        continue;
      unsigned key = deps[k];
      if (key == UINT32_MAX)
        continue;
      CHECK(key < ACCOUNTS);
      unsigned prev = last[key];
      // A first writer still owes tickets to all preceding readers.
      unsigned pending = k < 5 ? readers[key] : 0;
      for (unsigned j = prev ? prev : pending; j;) {
        unsigned from = j - 1;
        if (!heads[from] || to[heads[from] - 1] != i) {
          CHECK(used < MAX_EDGES);
          to[used] = i;
          next[used] = heads[from];
          heads[from] = ++used;
          t->tickets++;
        }
        j = j == prev ? pending : link[from];
      }
      if (k == 5) {
        link[i] = readers[key];
        readers[key] = i + 1;
      } else {
        last[key] = i + 1;
        readers[key] = 0;
      }
    }
    t->initial = t->tickets;
  }
  unsigned n = 0;
  for (unsigned i = 0; i < N; i++) {
    Wire *t = &p->in.tx[i];
    t->begin = n;
    for (unsigned h = heads[i]; h; h = next[h - 1])
      p->edges[n++] = to[h - 1];
    t->edges = n - t->begin;
  }
  CHECK(n == used);
  return sizeof(Inputs) + 4 * n;
}

// Untimed reachability check for the compact DAG. Within one pair the
// fee payer serializes all writes. The only cross-pair hazard is a read
// of a classic token balance, which must be ordered both ways.
static void check_plan(const Inputs *inputs) {
  Packet p;
  p.in = *inputs;
  plan(&p);
  enum { WORDS_PER_ROW = (N + 63) / 64 };
  uint64_t before[N][WORDS_PER_ROW] = {{0}};
  unsigned incoming[N] = {0};
  for (unsigned i = 0; i < N; i++) {
    Wire a = p.in.tx[i];
    CHECK(a.tickets == incoming[i] + (a.kind == SWAP));
    for (unsigned j = 0; j < i; j++) {
      Wire b = p.in.tx[j];
      if (a.src % USERS == b.src % USERS || a.oracle == b.src ||
          b.oracle == a.src)
        CHECK(before[i][j / 64] & (1ull << (j % 64)));
    }
    before[i][i / 64] |= 1ull << (i % 64);
    for (unsigned e = 0; e < a.edges; e++) {
      unsigned j = p.edges[a.begin + e];
      CHECK(i < j && j < N);
      incoming[j]++;
      for (unsigned k = 0; k < WORDS_PER_ROW; k++)
        before[j][k] |= before[i][k];
    }
  }
}

// Already linked sBPF text plus a dense market quote table. G1 reads
// quotes across the whole image, including the final word. The second
// invoke executes only on the two-hop path.
static const Slot router_code[] = {
    {0x79, 0x16, 56, 0},
    {0x79, 0x17, 64, 0},
    {0x79, 0x18, 72, 0},
    {0x15, 8, 10, 0}, // reject a drained guard account
    {0x0f, 0x87, 0, 0},
    {0x7b, 0x71, 41, 0},
    {0xbf, 0x12, 0, 0},
    {0x07, 2, 0, 80},
    {0xb7, 3, 0, 3},
    {0x85, 0, 0, (int32_t)0xa22b9c85u},
    {0x55, 0, 2, 0},
    {0x15, 6, 1, 0},
    {0x85, 0, 0, (int32_t)0xa22b9c85u},
    {0x95, 0, 0, 0},
    {0xb7, 0, 0, 9},
    {0x95, 0, 0, 0}};
static void *make_image(size_t bytes, int cold) {
  CHECK(bytes >= sizeof router_code && bytes % 8 == 0);
  uint64_t *image = malloc(bytes);
  CHECK(image);
  memcpy(image, router_code, sizeof router_code);
  if (!cold) {
    Slot pass = {0xbf, 0x77, 0, 0}; // guard only, no market surcharge
    memcpy(image + 4, &pass, 8);
  }
  for (unsigned i = 0; i < (bytes - sizeof router_code) / 8; i++)
    image[sizeof router_code / 8 + i] = lookup(i);
  return image;
}
static void install(Buffer programs, const void *image, size_t bytes) {
  uint8_t *program = (uint8_t *)programs.map + ENTRY * 8;
  // UpgradeableLoaderState::ProgramData, slot 1, no upgrade authority.
  uint8_t header[45] = {3, 0, 0, 0, 1};
  memcpy(program - 45, header, sizeof header);
  memcpy(program, image, bytes);
  uint64_t directory[] = {ENTRY, ENTRY + sizeof router_code / 8};
  memcpy(programs.map + 2 * 13025, directory, sizeof directory);
  __sync_synchronize();
}

static double hwm(void) {
  FILE *f = fopen("/proc/self/status", "r");
  CHECK(f);
  char line[256];
  unsigned long kb = 0;
  while (fgets(line, sizeof line, f))
    if (sscanf(line, "VmHWM: %lu", &kb) == 1)
      break;
  fclose(f);
  CHECK(kb);
  return kb / 1024.;
}
static size_t allocation(Buffer b) {
  VkMemoryRequirements r;
  vkGetBufferMemoryRequirements(device, b.handle, &r);
  return r.size;
}
static void report(double times[], unsigned count, double elapsed, double vram,
                   unsigned low, unsigned high) {
  double first = times[0];
  qsort(times, count, sizeof *times, compare);
  printf("first_ms=%.5f median=%.5f p95=%.5f p99=%.5f max=%.5f wall_ms=%.5f "
         "TPS=%.2f blocks/s=%.3f VmHWM=%.3f VRAM=%.3f wire=%u..%u\n",
         first, (times[(count - 1) / 2] + times[count / 2]) / 2,
         times[(95 * count - 1) / 100], times[(99 * count - 1) / 100],
         times[count - 1], elapsed, count * N * 1000. / elapsed,
         count * 1000. / elapsed, hwm(), vram, low, high);
}
static void check_state(State *actual, State *model, unsigned slots) {
  uint8_t a[32], b[32];
  CHECK(SHA256((uint8_t *)actual, sizeof *actual, a));
  CHECK(SHA256((uint8_t *)model, sizeof *model, b));
  CHECK(!memcmp(actual, model, sizeof *model) && !memcmp(a, b, 32));
  verify_supply(actual, slots * N);
}
static void verify(Inputs *stream, Receipts *got, State *snap, unsigned count,
                   int full, enum Workload work) {
  State state;
  initial_state(&state);
  unsigned failures = 0;
  for (unsigned k = 0; k < count; k++) {
    check_plan(stream + k);
    Receipts ref = {0};
    reference_block(&state, stream + k, &ref);
    verify_supply(&state, (k + 1) * N);
    unsigned stride = work == W2 ? 37 : 12;
    for (unsigned i = 0; i < N; i++) {
      failures += ref.status[i] != 1;
      if (ref.status[i] != got[k].status[i] ||
          memcmp(ref.delta + i * stride, got[k].delta + i * stride,
                 stride * 4)) {
        unsigned j = 0;
        while (j < stride &&
               ref.delta[i * stride + j] == got[k].delta[i * stride + j])
          j++;
        fprintf(stderr,
                "slot=%u tx=%u status+1=%u expected=%u first differing "
                "word=%u/%u\n",
                k, i, got[k].status[i], ref.status[i], j, stride);
        exit(2);
      }
    }
    if (full || k + 1 == count)
      check_state(snap + (full ? k : 0), &state, k + 1);
  }
  CHECK(failures == (work == ROLLBACK ? 50 * count : 0));
  verify_root(snap + (full ? count - 1 : 0), work, count);
  printf("mismatches=0/%u failures=%u\n", count * N, failures);
}

typedef struct {
  enum Workload work;
  unsigned count, bytes;
  int full;
} Test;
static void production(Test test, const char *elf, const char *shader) {
  unsigned count = test.count;
  int full = test.full, cold = test.work == DEPLOY, swap = test.work == W2;
  size_t bytes = cold ? test.bytes : sizeof router_code;
  Inputs *stream = calloc(count, sizeof *stream);
  Receipts *got = calloc(count, sizeof *got);
  State *snap = calloc(full > 0 ? count : 1, sizeof *snap);
  CHECK(stream && got && snap);
  for (unsigned k = 0; k < count; k++)
    make_inputs(stream + k, test.work, k, (bytes - sizeof router_code) / 8);
  init_curve();
  fixture_keys();
  initial_state(snap);
  double times[SLOTS];
  printf("work=%s count=%u mode=%s max_rounds=%u\n",
         ((const char *[]){"G1", "W1", "W1-rollback", "W2"})[test.work], count,
         full < 0 ? "C"
         : full   ? "DMA"
                  : "BAR",
         swap ? ROUNDS : 0);
  if (full < 0) {
    double start = millis(CLOCK_MONOTONIC);
    for (unsigned k = 0; k < count; k++) {
      double t = millis(CLOCK_MONOTONIC);
      reference_block(snap, stream + k, got + k);
      times[k] = millis(CLOCK_MONOTONIC) - t;
    }
    report(times, count, millis(CLOCK_MONOTONIC) - start, 0, 0, 0);
    verify_root(snap, test.work, count);
    close_curve();
    free(stream);
    free(got);
    free(snap);
    return;
  }

  initialize(32);
  probe();
  if (!bar)
    fprintf(stderr, "note: Resizable BAR not detected on %s; using host-visible fallback\n",
            props.deviceName);
  grid = pipeline(shader, 32);
  Buffer base = load_programs(elf);
  Buffer programs = alloc_buffer(ENTRY * 8 + bytes, usage, mapped);
  size_t receiptBytes = (swap ? 38 : 13) * 4 * N;
  Buffer accounts = alloc_buffer(STATUS_OFFSET + receiptBytes, usage, local);
  Buffer wire = alloc_buffer(sizeof(Packet), usage, full ? local : mapped);
  Buffer tx = full ? alloc_buffer(wire.size, usage, cached) : wire;
  Buffer upload = alloc_buffer(sizeof(State), usage, cached);
  Buffer result = alloc_buffer(sizeof(State) + receiptBytes, usage, cached);
  bind(0, programs);
  bind(1, accounts);
  bind(2, wire);
  memcpy(upload.map, snap, sizeof(State));
  begin();
  copy(base, programs);
  copy(upload, accounts);
  sync_all();
  finish_commands();
  release(base);
  for (unsigned i = 0; i < PAIRS; i++) {
    uint8_t msg[128] = {0};
    pda_message(msg, i);
    msg[95] = 128;
    msg[126] = 2;
    msg[127] = 248;
    memcpy(programs.map + 2 * 13027 + 32 * i, msg, 128);
  }
  double vram =
      (allocation(programs) + allocation(accounts) + allocation(wire)) /
      1048576.;
  Packet packet;
  void *image = make_image(bytes, cold);
  unsigned low = UINT32_MAX, high = 0;
  double deploy = millis(CLOCK_MONOTONIC);
  install(programs, image, bytes);
  double start = millis(CLOCK_MONOTONIC);
  for (unsigned k = 0; k < count; k++) {
    double t = millis(CLOCK_MONOTONIC);
    packet.in = stream[k];
    unsigned length = plan(&packet);
    CHECK(length <= 80 * N);
    if (length < low)
      low = length;
    if (length > high)
      high = length;
    memcpy(tx.map, &packet, length);
    if (full)
      memcpy(upload.map, &snap[k ? k - 1 : 0], sizeof(State));
    begin();
    if (full) {
      copy(upload, accounts);
      VkBufferCopy region = {0, 0, length};
      vkCmdCopyBuffer(cmd, tx.handle, wire.handle, 1, &region);
    }
    vkCmdFillBuffer(cmd, accounts.handle, 256 * N * 4, VK_WHOLE_SIZE, 0);
    sync_all();
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, grid);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                            &set, 0, NULL);
    dispatch(N, (Batch){.phase = swap ? SWAP : 0}, 0);
    sync_all();
    VkBufferCopy regions[] = {{STATUS_OFFSET, 0, receiptBytes},
                              {0, receiptBytes, sizeof(State)}};
    vkCmdCopyBuffer(cmd, accounts.handle, result.handle, full ? 2 : 1, regions);
    finish_commands();
    memcpy(&got[k], result.map, receiptBytes);
    if (full)
      memcpy(snap + k, result.map + receiptBytes / 4, sizeof(State));
    times[k] = millis(CLOCK_MONOTONIC) - t;
  }
  double end = millis(CLOCK_MONOTONIC);
  if (cold)
    printf("program_bytes=%zu upload_ms=%.6f block_ms=%.6f total_ms=%.6f "
           "slot_pct=%.5f\n",
           bytes, start - deploy, end - start, end - deploy,
           (end - deploy) / 4);
  report(times, count, end - start, vram, low, high);
  // Agave calibration applies only to streams checked against its root.
  if (count == SLOTS && (test.work == W1 || swap)) {
    unsigned cu = swap ? 959200777 : 56444000;
    printf("Agave_CU=%u equivalent_GCU/s=%.5f\n", cu, cu / 1e6 / (end - start));
  }
  if (!full) {
    begin();
    copy(accounts, upload);
    finish_commands();
    memcpy(snap, upload.map, sizeof *snap);
  }
  verify(stream, got, snap, count, full, test.work);
  if (cold) {
    // Check the entire payload, including unreferenced quotes, after timing.
    Buffer check = alloc_buffer(bytes, usage, cached);
    VkBufferCopy imageBytes = {ENTRY * 8, 0, bytes};
    begin();
    vkCmdCopyBuffer(cmd, programs.handle, check.handle, 1, &imageBytes);
    finish_commands();
    CHECK(!memcmp(check.map, image, bytes));
    release(check);
  }
  if (full)
    release(tx);
  release(wire);
  release(result);
  release(upload);
  release(accounts);
  release(programs);
  free(image);
  free(stream);
  free(snap);
  free(got);
  vkDestroyPipeline(device, grid, NULL);
  shutdown_context();
  close_curve();
}

// Independent watermarks, including a CPU-only process without Vulkan.
static void run_suite(const char *elf, const char *shader) {
  Test tests[] = {
      {DEPLOY, 1, 28696, 0}, {DEPLOY, 1, 2892224, 0}, {W1, SLOTS, 0, 0},
      {W1, SLOTS, 0, 1},     {ROLLBACK, SLOTS, 0, 0}, {ROLLBACK, SLOTS, 0, 1},
      {W2, 1, 0, -1},        {W2, 1, 0, 0},           {W2, 1, 0, 1},
      {W2, SLOTS, 0, -1},    {W2, SLOTS, 0, 0},       {W2, SLOTS, 0, 1}};
  for (unsigned i = 0; i < sizeof tests / sizeof *tests; i++) {
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
      production(tests[i], elf, shader);
      _exit(0);
    }
    int status;
    CHECK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) &&
          WEXITSTATUS(status) == 0);
  }
}
