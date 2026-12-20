// Reuse the size-controlled Vulkan 1.3 context, three SSBO bindings,
// 16-byte push range, timestamp pool and memory helpers.
#define main independent_vm_benchmark
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "../trjitt_gpu_runner.c"
#pragma GCC diagnostic pop
#undef main
#include <openssl/bn.h>
#include <openssl/sha.h>

enum { ROUTER, TOKEN, DERIVE, PDA, GROUPS = 120, MAX_N = 4096 };
#define NEW 0x80000000u
typedef struct {
  uint32_t prog, src, dst, amount, fail, begin, edges, tickets, seed, initial,
      order, oracle, depth, reserved[3];
} Wire;
typedef struct {
  uint32_t data[64];
} Account;
typedef struct {
  uint32_t first, count, phase;
} Batch;
typedef struct {
  Wire tx[MAX_N]; // Edges immediately follow the first n records on upload.
  uint32_t edges[6 * MAX_N], ne;
  Batch batch[6 * MAX_N];
  unsigned nb;
} Block;
_Static_assert(sizeof(Wire) == 64, "wire stride");
static VkPipeline grid, host;
static unsigned reps;
static int bar;
static const unsigned cached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                               VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                               VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
static const unsigned mapped = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                               VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                               VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
static const unsigned local = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
static const unsigned usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                              VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                              VK_BUFFER_USAGE_TRANSFER_DST_BIT;

static void probe(void) {
  VkPhysicalDeviceMemoryProperties m;
  vkGetPhysicalDeviceMemoryProperties(gpu, &m);
  VkPhysicalDeviceSubgroupProperties sg = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES};
  VkPhysicalDeviceProperties2 info = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &sg};
  vkGetPhysicalDeviceProperties2(gpu, &info);
  CHECK(sg.supportedOperations & VK_SUBGROUP_FEATURE_SHUFFLE_BIT);
  VkDeviceSize total = 0, visible = 0;
  for (unsigned i = 0; i < m.memoryHeapCount; i++)
    if (m.memoryHeaps[i].flags & VK_MEMORY_HEAP_DEVICE_LOCAL_BIT)
      if (m.memoryHeaps[i].size > total)
        total = m.memoryHeaps[i].size;
  for (unsigned i = 0; i < m.memoryTypeCount; i++) {
    VkMemoryType t = m.memoryTypes[i];
    if ((t.propertyFlags & mapped) == mapped &&
        m.memoryHeaps[t.heapIndex].size > visible)
      visible = m.memoryHeaps[t.heapIndex].size;
  }
  bar = visible && visible >= total && !getenv("STAGING");
  printf(
      "local=%lu coherent_visible_local=%lu direct=%d groups=%d samples=%u\n",
      total, visible, bar, GROUPS, reps);
}

static void bind(unsigned i, Buffer b) {
  VkDescriptorBufferInfo info = {b.handle, 0, b.size};
  VkWriteDescriptorSet w = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                            .dstSet = set,
                            .dstBinding = i,
                            .descriptorCount = 1,
                            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                            .pBufferInfo = &info};
  vkUpdateDescriptorSets(device, 1, &w, 0, NULL);
}

static void sync_all(void) {
  barrier(VK_PIPELINE_STAGE_ALL_COMMANDS_BIT, VK_ACCESS_MEMORY_WRITE_BIT,
          VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
          VK_ACCESS_MEMORY_READ_BIT | VK_ACCESS_MEMORY_WRITE_BIT);
}
static void finish_commands(void) {
  VK(vkEndCommandBuffer(cmd));
  submit();
}

static Buffer load_programs(const char *path) {
  size_t bytes;
  uint8_t *elf = read_file(path, &bytes);
  CHECK(bytes == 108600);
  // The pinned Transfer paths need relative calls and one logging relocation.
  // r1 addresses a fixed SolInstruction. Transfer data starts at +40.
  // Load the flag, amount and quote and write back the quoted amount.
  // r2 points at the three account infos. No extra signer seeds.
  Slot router[] = {
      {0x79, 0x16, 56, 0},
      {0x79, 0x17, 64, 0},
      {0x79, 0x18, 72, 0},
      {0x57, 8, 0, 1},
      {0x0f, 0x87, 0, 0},
      {0x7b, 0x71, 41, 0},
      {0xbf, 0x12, 0, 0},
      {0x07, 2, 0, 80},
      {0xb7, 3, 0, 3},
      {0x85, 0, 0, (int32_t)0xa22b9c85u},
      {0x55, 0, 4, 0},
      {0x15, 6, 3, 0},
      {0x55, 6, 1, 2},
      {0x79, 0, 0, 0}, // Deliberately trap on a null load after CPI.
      {0xb7, 0, 0, 9},
      {0x95, 0, 0, 0}};
  // One seed slice, followed by seed bytes, program ID and outputs.
  Slot derive[] = {
      {0xb7, 2, 0, 1},    {0xbf, 0x13, 0, 0},       {0x07, 3, 0, 24},
      {0xbf, 0x14, 0, 0}, {0x07, 4, 0, 56},         {0xbf, 0x15, 0, 0},
      {0x07, 5, 0, 88},   {0x85, 0, 0, 0x48504a38}, {0x95, 0, 0, 0}};
  _Static_assert(sizeof router == 16 * 8 && sizeof derive == 9 * 8,
                 "arena offsets");
  Buffer src =
      alloc_buffer(13025 * 8, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, cached);
  Slot *slots = (Slot *)src.map;
  memset(slots, 0, src.size);
  memcpy(slots, elf + 0x120, 0x190d0);
  // Preserve the two log-table loads on the insufficient-funds path.
  memcpy(slots + 12998, elf + 0x198f8, 8);
  uint32_t address;
  memcpy(&address, elf + 0x19c38 + 4, 4);
  write64(slots + 12999, 0x100000000ull + address);
  memcpy(slots + 13000, router, sizeof router);
  memcpy(slots + 13016, derive, sizeof derive);
  free(elf);
  Buffer dst = alloc_buffer(src.size, usage, local);
  begin();
  copy(src, dst);
  sync_all();
  finish_commands();
  release(src);
  bind(0, dst);
  return dst;
}

// Independent SHA and Edwards decompression predicate via OpenSSL.
static void derive(uint32_t seed, uint32_t *out) {
  uint8_t msg[58], hash[32];
  memcpy(msg, &seed, 4);
  memset(msg + 5, 0x42, 32);
  memcpy(msg + 37, "ProgramDerivedAddress", 21);
  BN_CTX *ctx = BN_CTX_new();
  CHECK(ctx);
  BN_CTX_start(ctx);
  BIGNUM *p = BN_CTX_get(ctx), *y = BN_CTX_get(ctx), *u = BN_CTX_get(ctx),
         *v = BN_CTX_get(ctx), *d = BN_CTX_get(ctx);
  CHECK(d && BN_set_bit(p, 255) && BN_sub_word(p, 19) &&
        BN_set_word(d, 121666) && BN_mod_inverse(d, d, p, ctx) &&
        BN_mul_word(d, 121665));
  for (int b = 255; b > 0; b--) {
    msg[4] = b;
    CHECK(SHA256(msg, sizeof msg, hash));
    hash[31] &= 127;
    CHECK(BN_lebin2bn(hash, 32, y) && BN_mod_sqr(y, y, p, ctx) &&
          BN_mod_sub(u, y, BN_value_one(), p, ctx) &&
          BN_mod_mul(v, y, d, p, ctx) &&
          BN_mod_sub(v, BN_value_one(), v, p, ctx) &&
          BN_mod_mul(u, u, v, p, ctx));
    int k = BN_kronecker(u, p, ctx);
    CHECK(k >= -1);
    if (k == -1) {
      CHECK(SHA256(msg, sizeof msg, (unsigned char *)out));
      out[8] = b;
      break;
    }
    CHECK(b > 1);
  }
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
}
static uint64_t balance(Account *a) {
  uint64_t x;
  memcpy(&x, a->data + 16, 8);
  return x;
}
static unsigned consensus(Account *a, Wire t) {
  if (t.prog == DERIVE) {
    derive(t.seed, a[t.src].data + 42);
    return 0;
  }
  if (t.depth > 4)
    return 4;
  uint64_t amount = t.amount + (balance(a + t.oracle) & 1);
  uint64_t x = balance(a + t.src), y = balance(a + t.dst);
  if (x < amount)
    return 1;
  if (t.fail)
    return t.fail == 2 ? 3 : 9;
  CHECK(y <= UINT64_MAX - amount);
  write64(a[t.src].data + 16, x - amount);
  write64(a[t.dst].data + 16, y + amount);
  return 0;
}

static void generate(Block *b, unsigned n) {
  for (unsigned i = 0; i < n; i++) {
    // Two contended sources and cross-pool reads, mixed with disjoint pairs.
    unsigned hot = i % 32 == 0;
    Wire t = {.prog = i % 64 == 7 ? DERIVE : ROUTER,
              .src = hot ? (i / 32 % 2) * 64 : 2 * i,
              .dst = 2 * i + 1,
              .amount = i % 19 == 2 ? 20000000 : 1 + i % 23,
              .fail = i % 47 == 5 ? 2 : i % 13 == 3,
              .oracle = i % 32 == 1
                            ? 0
                            : (hot ? 64 - ((i / 32 % 2) * 64) : 2 * n - 1)};
    // Last pair is a PDA so the unused destination can serve as a fixed quote.
    if (i == n - 1)
      t.prog = DERIVE;
    b->tx[i] = t;
  }
}

// Build outgoing lists directly, walking backwards. Each account has
// separate lists of later readers and writers. Read/read pairs cost no
// traversal. A target touched through several keys gets only one ticket.
static void prepare(Block *b, unsigned n, int baseline) {
  unsigned head[2 * MAX_N][2] = {0}, link[3 * MAX_N + 1], seen[MAX_N] = {0};
  b->ne = b->nb = 0;
  for (unsigned i = 0; i < n; i++)
    b->tx[i].tickets = 0;
  for (unsigned i = n; i-- > 0;) {
    Wire *t = &b->tx[i];
    unsigned keys[] = {t->src, t->dst, t->oracle},
             arity = t->prog == DERIVE ? 1 : 3;
    t->begin = b->ne;
    for (unsigned k = 0; k < arity; k++) {
      unsigned *h = head[keys[k]];
      for (unsigned kind = 0; kind < (k == 2 ? 1 : 2); kind++) {
        for (unsigned m = h[kind]; m; m = link[m]) {
          unsigned j = (m - 1) / 3;
          if (seen[j] == i + 1)
            continue;
          seen[j] = i + 1;
          CHECK(b->ne < 6 * MAX_N);
          b->edges[b->ne++] = j;
          b->tx[j].tickets++;
        }
      }
    }
    for (unsigned k = 0; k < arity; k++) {
      unsigned *h = &head[keys[k]][k == 2], m = 3 * i + k + 1;
      link[m] = *h;
      *h = m;
    }
    t->edges = b->ne - t->begin;
  }
  for (unsigned i = 0; i < n; i++)
    b->tx[i].initial = b->tx[i].tickets;
  if (!baseline)
    return;
  unsigned level[MAX_N] = {0}, counts[MAX_N][2] = {0}, pos[MAX_N][2], max = 0;
  for (unsigned i = 0; i < n; i++) {
    Wire t = b->tx[i];
    counts[level[i]][t.prog / 2]++;
    if (max < level[i])
      max = level[i];
    for (unsigned e = 0; e < t.edges; e++) {
      unsigned j = b->edges[t.begin + e];
      if (level[j] <= level[i])
        level[j] = level[i] + 1;
    }
  }
  unsigned k = 0;
  for (unsigned l = 0; l <= max; l++)
    for (unsigned p = 0; p <= DERIVE; p += 2) {
      unsigned count = counts[l][p / 2];
      if (!count)
        continue;
      pos[l][p / 2] = k;
      b->batch[b->nb++] = (Batch){k, count, NEW | p};
      b->batch[b->nb++] = (Batch){k, count, p == DERIVE ? PDA : TOKEN};
      b->batch[b->nb++] = (Batch){k, count, p};
      k += count;
    }
  for (unsigned i = 0; i < n; i++)
    b->tx[pos[level[i]][b->tx[i].prog / 2]++].order = i;
  CHECK(k == n);
}

// Independent quadratic check, outside the timed path.
static int writes(Wire a, unsigned k) {
  return a.src == k || (a.prog == ROUTER && a.dst == k);
}
static int touches(Wire a, unsigned k) {
  return writes(a, k) || (a.prog == ROUTER && a.oracle == k);
}
static void check_graph(const Block *b, unsigned n) {
  unsigned seen[MAX_N] = {0}, incoming[MAX_N] = {0};
  for (unsigned i = 0; i < n; i++) {
    Wire a = b->tx[i];
    CHECK(a.initial == incoming[i] && a.tickets == incoming[i]);
    for (unsigned e = 0; e < a.edges; e++) {
      unsigned j = b->edges[a.begin + e];
      CHECK(i < j && j < n && seen[j] != i + 1);
      incoming[j]++;
      seen[j] = i + 1;
    }
    for (unsigned j = i + 1; j < n; j++) {
      Wire t = b->tx[j];
      int hazard =
          touches(t, a.src) ||
          (a.prog == ROUTER && (touches(t, a.dst) || writes(t, a.oracle)));
      CHECK(hazard == (seen[j] == i + 1));
    }
  }
}

static void dispatch(unsigned n, Batch b, int baseline) {
  uint32_t cfg[] = {n, b.first, b.count, b.phase};
  vkCmdPushConstants(cmd, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof cfg,
                     cfg);
  unsigned groups = b.phase == PDA ? b.count : (b.count + 31) / 32;
  vkCmdDispatch(cmd, baseline ? groups : GROUPS, 1, 1);
}

enum { RESIDENT, BARRIERS, FULL, DEEP };
static void bench(unsigned n, unsigned slots, unsigned mode) {
  Block *b = calloc(1, sizeof *b);
  CHECK(b);
  generate(b, n);
  prepare(b, n, mode == BARRIERS);
  check_graph(b, n);
  size_t bytes = 2 * n * sizeof(Account), wireBytes = 64 * n + 4 * b->ne;
  Account *init = calloc(2 * n, sizeof *init), *ref = malloc(bytes);
  uint32_t *expected = malloc(4 * n * slots);
  CHECK(init && ref && expected);
  for (unsigned i = 0; i < 2 * n; i++) {
    memset(init[i].data, 0x11, 32);
    memset(init[i].data + 8, 0x22, 32);
    write64(init[i].data + 16, 10000000 + i);
    ((uint8_t *)init[i].data)[108] = 1;
  }
  memcpy(ref, init, bytes);
  unsigned hist[10] = {0};
  uint8_t *stream = malloc(slots * wireBytes);
  CHECK(stream);
  for (unsigned k = 0; k < slots; k++) {
    for (unsigned i = 0; i < n; i++) {
      Wire *t = b->tx + i;
      t->seed = k * n + i;
      t->depth = mode == DEEP ? (i % 8 == 1 ? 5 : 4) : 1;
      if (t->amount < 100)
        t->amount = 1 + (i + 7 * k) % 23;
      unsigned code = consensus(ref, *t);
      hist[code]++;
      expected[k * n + i] = code + 1;
    }
    memcpy(stream + k * wireBytes, b->tx, 64 * n);
    memcpy(stream + k * wireBytes + 64 * n, b->edges, 4 * b->ne);
  }
  printf("n=%u slots=%u mode=%u edges=%u wire=%zu dispatches=%u ok=%u funds=%u "
         "trap=%u caller=%u depth_limit=%u\n",
         n, slots, mode, b->ne, wireBytes, mode == BARRIERS ? b->nb : slots,
         hist[0], hist[1], hist[3], hist[9], hist[4]);
  Buffer accounts = alloc_buffer(((270 + slots) * n + 8) * 4, usage, local);
  Buffer wire = alloc_buffer(slots * wireBytes, usage, bar ? mapped : local);
  Buffer staging = bar ? wire
                       : alloc_buffer(slots * wireBytes,
                                      VK_BUFFER_USAGE_TRANSFER_SRC_BIT, cached);
  Buffer upload = alloc_buffer(bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, cached);
  Buffer result = alloc_buffer(bytes + slots * n * 4,
                               VK_BUFFER_USAGE_TRANSFER_DST_BIT, cached);
  bind(1, accounts);
  bind(2, wire);
  memcpy(upload.map, init, bytes);
  double wall[101], gpuTime[101], kernel[101];
  uint8_t a[32], z[32];
  CHECK(SHA256((uint8_t *)ref, bytes, a));
  for (unsigned pass = 0; pass <= reps; pass++) {
    if (mode != FULL) {
      begin();
      copy(upload, accounts);
      sync_all();
      finish_commands();
    }
    double start = millis(CLOCK_MONOTONIC);
    // For live inputs include dependency construction and packing. The
    // historical trace already contains the per-slot adjacency lists.
    if (slots == 1) {
      prepare(b, n, mode == BARRIERS);
      memcpy(staging.map, b->tx, n * sizeof(Wire));
      memcpy(staging.map + 16 * n, b->edges, b->ne * 4);
    } else
      memcpy(staging.map, stream, slots * wireBytes);
    if (mode == FULL)
      memcpy(upload.map, init, bytes);
    begin();
    vkCmdResetQueryPool(cmd, queries, 0, 4);
    stamp(0);
    if (mode == FULL)
      copy(upload, accounts);
    if (!bar)
      copy(staging, wire);
    // Status is retained across the entire replay. Only queue cells and
    // cursors are cleared between blocks. No account leaves the device.
    vkCmdFillBuffer(cmd, accounts.handle, 256 * n * 4, VK_WHOLE_SIZE, 0);
    sync_all();
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE,
                      mode == BARRIERS ? host : grid);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                            &set, 0, NULL);
    stamp(1);
    if (mode == BARRIERS) {
      for (unsigned j = 0; j < b->nb; j++) {
        if (j)
          sync_all();
        dispatch(n, b->batch[j], 1);
      }
    } else
      for (unsigned k = 0; k < slots; k++) {
        if (k) {
          sync_all();
          vkCmdFillBuffer(cmd, accounts.handle, 256 * n * 4, (14 * n + 8) * 4,
                          0);
          sync_all();
        }
        dispatch(n, (Batch){k * wireBytes / 4, k, 0}, 0);
      }
    stamp(2);
    sync_all();
    VkBufferCopy acc = {0, 0, bytes};
    if (mode == FULL)
      vkCmdCopyBuffer(cmd, accounts.handle, result.handle, 1, &acc);
    stamp(3);
    VkBufferCopy statuses = {(270 * n + 8) * 4, bytes, 4 * n * slots};
    vkCmdCopyBuffer(cmd, accounts.handle, result.handle, 1, &statuses);
    finish_commands();
    double elapsed = millis(CLOCK_MONOTONIC) - start;
    uint64_t ts[4];
    VK(vkGetQueryPoolResults(device, queries, 0, 4, sizeof ts, ts, 8,
                             VK_QUERY_RESULT_64_BIT |
                                 VK_QUERY_RESULT_WAIT_BIT));
    double total =
        ((ts[3] - ts[0]) & stampMask) * 1e-6 * props.limits.timestampPeriod;
    double compute =
        ((ts[2] - ts[1]) & stampMask) * 1e-6 * props.limits.timestampPeriod;
    if (mode != FULL) {
      begin();
      VkBufferCopy acc = {0, 0, bytes};
      vkCmdCopyBuffer(cmd, accounts.handle, result.handle, 1, &acc);
      finish_commands();
    }
    for (unsigned i = 0; i < slots * n; i++) {
      unsigned got = result.map[bytes / 4 + i];
      if (got != expected[i]) {
        fprintf(stderr, "status+1 tx=%u got=%u expected=%u\n", i, got,
                expected[i]);
        exit(2);
      }
    }
    for (unsigned i = 0; i < bytes / 4; i++)
      if (result.map[i] != ((uint32_t *)ref)[i]) {
        fprintf(stderr, "account=%u word=%u got=%08x expected=%08x\n", i / 64,
                i % 64, result.map[i], ((uint32_t *)ref)[i]);
        exit(2);
      }
    CHECK(SHA256((uint8_t *)result.map, bytes, z) && !memcmp(z, a, 32));
    if (pass) {
      wall[pass - 1] = elapsed;
      gpuTime[pass - 1] = total;
      kernel[pass - 1] = compute;
    }
  }
  double ms = median(wall, reps);
  printf("compute_ms=%.6f device_ms=%.6f wall_ms=%.6f blocks/s=%.3f tx/s=%.1f "
         "root=",
         median(kernel, reps), median(gpuTime, reps), ms, 1000. * slots / ms,
         1000. * slots * n / ms);
  for (unsigned j = 0; j < 32; j++)
    printf("%02x", z[j]);
  puts("");
  if (!bar)
    release(staging);
  release(upload);
  release(result);
  release(accounts);
  release(wire);
  free(stream);
  free(expected);
  free(init);
  free(ref);
  free(b);
}

int main(int argc, char **argv) {
  CHECK(argc == 5);
  reps = atoi(argv[4]);
  CHECK(reps >= 1 && reps <= 101 && reps % 2);
  setbuf(stdout, NULL);
  initialize(32);
  probe();
  Buffer arena = load_programs(argv[1]);
  grid = pipeline(argv[2], 32);
  host = pipeline(argv[3], 32);
  for (unsigned n = 1024; n <= MAX_N; n *= 4)
    for (unsigned mode = 0; mode <= FULL; mode++)
      bench(n, 1, mode);
  bench(1024, 32, RESIDENT);
  bench(1024, 1, DEEP);
  vkDestroyPipeline(device, grid, NULL);
  vkDestroyPipeline(device, host, NULL);
  release(arena);
  vkDestroyDescriptorPool(device, descriptors, NULL);
  vkDestroyDescriptorSetLayout(device, setLayout, NULL);
  vkDestroyPipelineLayout(device, layout, NULL);
  vkDestroyQueryPool(device, queries, NULL);
  vkDestroyCommandPool(device, pool, NULL);
  vkDestroyDevice(device, NULL);
  vkDestroyInstance(instance, NULL);
}
