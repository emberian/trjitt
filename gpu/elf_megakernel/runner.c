// Linux, little endian. The shared runner supplies the Vulkan 1.3 context,
// required Wave32, three descriptors and a 16-byte push constant range.
#define main isolated_benchmark
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "../trjitt_gpu_runner.c"
#pragma GCC diagnostic pop
#undef main
#include <openssl/bn.h>
#include <openssl/sha.h>

#include "../megakernel/prod_reference.h"
#include "elf_loader.h"
#include "frame.h"

enum {
  WR = 1 << 24,
  SIG = 2 << 24,
  WORLD = ACCOUNTS + 5,
  TILE = 16384 + 4 * 32, // room for four partially occupied bucket tails
  MAX_TX = 16384
};
typedef struct {
  uint8_t key[32], owner[32];
  uint64_t lamports;
  uint32_t len, executable;
  uint8_t data[320];
} Stored;
typedef struct {
  uint32_t program, n, payer, len, status, cu, result, trace, meta[40];
  uint8_t data[88];
  uint32_t growth, heap;
} Tx;
_Static_assert(sizeof(Stored) == 400 && sizeof(Tx) == TX_WORDS * 4,
               "shader layout");

#include "arena.h"
#include "dag.h"
static const unsigned mapped = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                               VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                               VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
static const unsigned usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                              VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                              VK_BUFFER_USAGE_TRANSFER_DST_BIT;
static const uint8_t ids[][32] = {
    {6,  221, 246, 225, 215, 101, 161, 147, 217, 203, 225,
     70, 206, 235, 121, 172, 28,  180, 133, 237, 95,  91,
     55, 145, 58,  140, 245, 133, 126, 255, 0,   169},
    {6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
     188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
     13,  39,  254, 189, 249, 40,  216, 161, 139, 252}};
static double now(void) { return millis(CLOCK_MONOTONIC); }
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
static void bind(unsigned slot, Buffer b) {
  VkDescriptorBufferInfo info = {b.handle, 0, b.size};
  VkWriteDescriptorSet w = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                            .dstSet = set,
                            .dstBinding = slot,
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

static int direct;
static void install(Buffer cache, const char *router) {
  Decode *tmp = calloc(1, sizeof *tmp);
  CHECK(tmp);
  // Live-cache trials start with mapped, resident storage. Keep a switch
  // for measuring first-touch page costs in a newly created cache.
  if (!getenv("FIRST_TOUCH")) {
    for (size_t j = 0; j < sizeof *tmp; j += 4096)
      ((volatile unsigned char *)tmp)[j] = 0;
    for (size_t j = 0; j < cache.size / 4; j += 1024)
      cache.map[j] = 0;
  }
  unsigned offset = 32768;
  const char *paths[] = {"../../corpus/mainnet/spl_token.so",
                         "../../corpus/mainnet/spl_token_2022.so",
                         router,
                         "../../corpus/mainnet/jupiter_v6.so",
                         "../../corpus/mainnet/lean_proof_market.so",
                         "../../corpus/mainnet/orca_whirlpool.so"};
  for (unsigned i = 0; i < 6; i++) {
    size_t n;
    uint8_t *elf = read_file(paths[i], &n);
    if (direct && i < 3)
      CHECK(((Elf64_Ehdr *)elf)->e_flags == 0);
    double times[21];
    unsigned end = 0;
    for (unsigned j = 0; j < 21; j++) {
      double start = now();
      end = upload_program(cache, i, offset, tmp, elf, n,
                           i < 2    ? ids[i]
                           : i == 2 ? router_id
                                    : NULL);
      times[j] = now() - start;
    }
    printf("program=%u bytes=%zu installed=%u first=%.4f ms ", i, n,
           end - offset, times[0]);
    printf("repeat_p50=%.4f ms\n", median(times + 1, 20));
    offset = end;
    free(elf);
  }
  free(tmp);
}

static void world(Stored *a) {
  State s;
  initial_state(&s);
  for (unsigned i = 0; i < ACCOUNTS; i++) {
    memcpy(a[i].key, keys[i], 32);
    unsigned type = i / USERS;
    if (i >= PAYERS) {
      a[i].lamports = balance(&s.a[i]);
      continue;
    }
    memcpy(a[i].owner, i >= POOLS ? router_id : ids[type != 0], 32);
    a[i].len = (unsigned[]){165, 170, 182, 128}[type];
    a[i].lamports = (unsigned[]){1488440, 1513840, 1574800, 10000000}[type];
    memcpy(a[i].data, &s.a[i], a[i].len);
  }
  uint8_t admin[32];
  fixture_key(admin, 0x80, 0);
  for (unsigned i = 0; i < 3; i++) {
    Stored *m = a + ACCOUNTS + i;
    memcpy(m->key, mints[i], 32);
    memcpy(m->owner, ids[i != 0], 32);
    m->len = i == 2 ? 278 : 82;
    m->lamports = (128 + m->len) * 6960ull;
    m->data[0] = 1;
    memcpy(m->data + 4, admin, 32);
    write64(m->data + 36, INITIAL * USERS);
    m->data[44] = 6;
    m->data[45] = 1;
    if (i == 2) {
      m->data[165] = 1;
      m->data[166] = 1;
      m->data[168] = 108;
      memcpy(m->data + 170, admin, 32);
      memcpy(m->data + 202, admin, 32);
      for (unsigned j = 242; j <= 260; j += 18) {
        write64(m->data + j + 8, 5000);
        m->data[j + 16] = 100;
      }
    }
  }
  for (unsigned i = 0; i < 2; i++) {
    Stored *p = a + ACCOUNTS + 3 + i;
    memcpy(p->key, ids[i], 32);
    p->executable = 1;
  }
}
static unsigned kind(unsigned g) {
  unsigned k = g % 20;
  return k < 7 ? CLASSIC : k < 11 ? PLAIN : k < 14 ? FEE : TWO;
}
static Tx packet(unsigned g, unsigned shard, int fail) {
  unsigned k = kind(g), b = shard * WORLD, src = b + 2 * (g % PAIRS),
           payer = b + PAYERS + 2 * (g % PAIRS);
  unsigned m = b + ACCOUNTS;
  uint64_t amt = 1000 + 137 * g % 50000, second = 2500 + 97 * g % 40000;
  Tx t = {.heap = 32768, .payer = payer, .status = ~0u};
  if (k == TWO) {
    t.program = 2;
    t.n = 9;
    t.len = 18;
    unsigned f = src + 2 * USERS;
    uint32_t meta[] = {WR | src,         m,     WR | (src + 1),
                       WR | f,           m + 2, WR | (f + 1),
                       SIG | WR | payer, m + 3, m + 4};
    memcpy(t.meta, meta, sizeof meta);
    write64(t.data, amt);
    write64(t.data + 8, second + ((uint64_t)fail * 3 << 32));
    t.data[16] = t.data[17] = 6;
  } else {
    t.program = k != CLASSIC;
    t.n = 4;
    t.len = 10;
    src += k * USERS;
    uint32_t meta[] = {WR | src, m + k, WR | (src + 1), SIG | WR | payer};
    memcpy(t.meta, meta, sizeof meta);
    t.data[0] = 12;
    write64(t.data + 1, amt);
    t.data[9] = 6;
  }
  return t;
}

static VkPipeline service, setup;

static unsigned rounds = 6;
static int queued;
static uint32_t options;
static void dispatch(Buffer scratch, VkPipeline pipeline, unsigned first,
                     unsigned n, unsigned budget) {
  uint32_t config[] = {first, n, options, budget};
  vkCmdFillBuffer(cmd, scratch.handle, 0, 4, 0);
  sync_all();

  vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                          &set, 0, NULL);
  unsigned end = queued ? 5 * rounds : setup ? 3 * rounds + 3 : 1;
  for (unsigned i = 0; i < end; i++) {
    unsigned step = queued ? i % 5 : i % 3;
    int svc = queued ? step == 3 : i != 0 && step == 0;
    int finish = setup && step == 2;
    int retire = queued && step == 4;
    config[0] = first | ((i > 1 && step == 1) ? 1u << 31 : 0);
    config[3] = budget | (finish                 ? 1u << 31
                          : retire               ? 1u << 30
                          : queued && i && !step ? 1u << 29
                                                 : 0);
    VkPipeline current = svc ? service : setup && step != 1 ? setup : pipeline;
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, current);
    vkCmdPushConstants(cmd, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, config);
    vkCmdDispatch(cmd, svc ? n : (n + 31) / 32, 1, 1);
    sync_all();
  }
}

static void oracle(Stored *a, Tx t, int fail) {
  a[t.payer].lamports -= 5000;
  if (fail)
    return;
  for (unsigned i = 0; i < (t.program == 2 ? 2 : 1); i++) {
    Stored *src = a + (t.meta[3 * i] & (WR - 1)), *dst = src + 1;
    uint64_t amount = read_amount(t.data + (t.program == 2 ? 8 * i : 1));
    Account x, y;
    memcpy(&x, src->data, sizeof x);
    memcpy(&y, dst->data, sizeof y);
    CHECK(transfer(&x, &y, amount, src->len == 182));
    memcpy(src->data, &x, sizeof x);
    memcpy(dst->data, &y, sizeof y);
  }
}
static void check_world(Stored *a, enum Workload work, unsigned blocks) {
  State s = {0};
  for (unsigned i = 0; i < ACCOUNTS; i++) {
    if (i >= PAYERS)
      write64(s.a[i].data + 16, a[i].lamports);
    else
      memcpy(&s.a[i], a[i].data, a[i].len);
  }
  State reference;
  initial_state(&reference);
  for (unsigned i = 0; i < blocks; i++) {
    Inputs input;
    Receipts receipts;
    make_inputs(&input, work, i, 0);
    reference_block(&reference, &input, &receipts);
  }
  CHECK(!memcmp(&reference, &s, sizeof s));
  verify_root(&s, work, blocks);
  if (work == W1 && blocks == SLOTS)
    CHECK(verify_supply(&s, blocks * N) == 2126900);
}

static void bench(Buffer cache, VkPipeline pipeline, int bucket, unsigned n,
                  unsigned blocks, int rollback, int wide) {
  if (queued)
    bucket = 0;
  unsigned worlds = wide ? (n + PAIRS - 1) / PAIRS : 1;
  unsigned width = wide ? n : PAIRS;
  unsigned padded = bucket ? (wide ? n + 128 : ((n + 63) / 64) * 128) : n;
  unsigned live = bucket ? (wide ? width + 128 : 128) : width;
  if (live > TILE)
    live = TILE;
  live = (live + 31) & ~31u;
  // Sorting can concentrate all routed calls into the same tile.
  unsigned routed = ((width * 3 / 10 + 6 + 31) & ~31u);
  if (!bucket && width > TILE)
    routed = (TILE * 3 / 10 + 6 + 31) & ~31u;
  unsigned poolFrames = live + (routed > live ? live : routed);
  if (queued) {
    live = 128;
    poolFrames = 160;
  }
  size_t count = worlds * WORLD, state = count * sizeof(Stored);
  Stored *expected = calloc(1, state), *actual = calloc(1, state);
  CHECK(expected && actual);
  world(expected);
  size_t arena = worlds * pack_world(NULL, expected, WORLD),
         bytes = arena + padded * sizeof(Tx);
  unsigned qoff = bytes / 4;
  unsigned *queue = queued ? calloc(queue_words(n), 4) : NULL;
  if (queued) {
    CHECK(queue);
    bytes += 4 * queue_words(n);
  }
  Buffer bank = alloc_buffer(bytes, usage, mapped);
  Buffer result = alloc_buffer(bytes, usage,
                               VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                   VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                   VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
  Buffer scratch = alloc_buffer(
      128 + (size_t)poolFrames * (direct ? DIRECT_FRAME : SMALL_FRAME) * 4,
      usage, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  bind(0, cache);
  bind(1, bank);
  bind(2, scratch);

  for (unsigned i = 1; i < worlds; i++) {
    Stored *shard = expected + i * WORLD;
    memcpy(shard, expected, WORLD * sizeof(Stored));
    // Give each synthetic pair and mint distinct keys. Signatures are
    // outside this stage. Keep program identities shared and immutable.
    for (unsigned j = 0; j < ACCOUNTS + 3; j++)
      shard[j].key[31] ^= i;
    for (unsigned j = 0; j < POOLS; j++) {
      shard[j].data[31] ^= i;
      shard[j].data[63] ^= i;
    }
  }
  CHECK(pack_world(bank.map, expected, count) == arena);
  Tx *inputs = calloc(padded, sizeof(Tx));
  unsigned *order = calloc(padded, sizeof(unsigned));
  Tx *raw = calloc(n, sizeof(Tx));
  unsigned *space = calloc(3 * n, sizeof(unsigned));
  Levels dag = {.level = space, .degree = space + n, .stamp = space + 2 * n};
  CHECK(inputs && order && raw && space);
  uint64_t *charges = calloc(n * blocks, sizeof *charges);
  CHECK(charges);
  unsigned totals[4] = {0}, failures = 0, calls = 0, visits = 0, feeSites = 0;
  int watch = getenv("CHECK_MULTI3") != NULL;
  uint64_t cu = 0;
  double times[101], gpuTimes[101], elapsed = 0;
  CHECK(blocks <= 101);
  printf("n=%u blocks=%u bucket=%u rollback=%d worlds=%u\n", n, blocks, bucket,
         rollback, worlds);
  // Every complete generator period repeats the same account sets. Reuse
  // the graph and permutation when the next block has identical topology.
  unsigned waves = 0, prior_cursor = 0;
  unsigned *ends = calloc(n, sizeof *ends);
  CHECK(ends);
  for (unsigned slot = 0; slot < blocks; slot++) {
    double start = now();
    unsigned cursor = 0;
    begin();
    vkCmdResetQueryPool(cmd, queries, 0, 2);
    stamp(0);
    if (queued) {
      for (unsigned i = 0; i < n; i++) {
        unsigned g = slot * n + i;
        order[i] = i;
        inputs[i] = packet(g, 0, rollback && g % 20 == 19);
      }
      cursor = n;
      memset(space, 0, 3 * n * sizeof(unsigned));
      waves = make_queue(queue, arena / 4, inputs, n, count, dag);
      memcpy(bank.map + qoff, queue, 4 * queue_words(n));
      rounds = waves * 7;
      dispatch(scratch, pipeline, qoff | (1u << 30), live, 200000);
    } else {
      int reuse = slot != 0 && n % 20 == 0 && n % PAIRS == 0;
      if (reuse) {
        cursor = prior_cursor;
        for (unsigned i = 0; i < cursor; i++)
          if (inputs[i].program != ~0u) {
            unsigned g = slot * n + order[i];
            inputs[i] = packet(g, wide ? order[i] / PAIRS : 0,
                               rollback && g % 20 == 19);
          }
      } else {
        for (unsigned i = 0; i < n; i++) {
          unsigned g = slot * n + i;
          raw[i] = packet(g, wide ? i / PAIRS : 0, rollback && g % 20 == 19);
        }
        memset(space, 0, 3 * n * sizeof(unsigned));
        waves = schedule(raw, n, count, dag);
        for (unsigned wave = 0; wave < waves; wave++) {

          for (int k = 0; k < (bucket ? 4 : 1); k++) {
            for (unsigned i = 0; i < n; i++) {
              if (dag.level[i] != wave)
                continue;
              unsigned g = slot * n + i;
              if (bucket && kind(g) != (unsigned)k)
                continue;
              inputs[cursor] = raw[i];
              order[cursor++] = i;
            }
            if (bucket)
              while (cursor % 32)
                inputs[cursor++].program = ~0u;
          }
          CHECK(cursor <= padded);
          ends[wave] = cursor;
        }
        prior_cursor = cursor;
      }
      for (unsigned wave = 0; wave < waves; wave++) {
        unsigned first = wave ? ends[wave - 1] : 0;
        for (unsigned pos = first; pos < ends[wave]; pos += TILE)
          dispatch(scratch, pipeline, arena / 4 + TX_WORDS * pos,
                   ends[wave] - pos < TILE ? ends[wave] - pos : TILE, 200000);
      }
    }
    memcpy((uint8_t *)bank.map + arena, inputs, cursor * sizeof(Tx));
    stamp(1);
    copy(bank, result);
    VK(vkEndCommandBuffer(cmd));
    submit();
    elapsed += times[slot] = now() - start;
    uint64_t stamps[2];
    VK(vkGetQueryPoolResults(device, queries, 0, 2, sizeof stamps, stamps, 8,
                             VK_QUERY_RESULT_64_BIT |
                                 VK_QUERY_RESULT_WAIT_BIT));
    gpuTimes[slot] = ((stamps[1] - stamps[0]) & stampMask) *
                     props.limits.timestampPeriod * 1e-6;
    if (queued) {
      unsigned done = 0;
      for (unsigned k = 0; k < 4; k++) {
        CHECK(result.map[qoff + 2 + k] == result.map[qoff + 6 + k]);
        done += result.map[qoff + 2 + k];
      }
      CHECK(done == n);
    }
    Tx *got = (Tx *)((uint8_t *)result.map + arena);
    unsigned errors = 0, seen = 0;
    unsigned checked = 0;
    for (unsigned j = 0; j < cursor; j++) {
      if (inputs[j].program == ~0u)
        continue;
      checked++;
      unsigned i = order[j], g = slot * n + i, k = kind(g);
      Tx t = got[j];
      int fail = rollback && g % 20 == 19;
      unsigned inv = t.trace & 65535;
      if (t.status != (fail ? 10u : 0u) || inv != (k == TWO ? 3u : 1u) ||
          (fail && (t.result != 1 || (t.trace >> 16) != 1))) {
        if (!(seen & (1 << k)))
          fprintf(stderr, "g=%u k=%u code=%u r0=%u program=%u calls=%u cu=%u\n",
                  g, k, t.status, t.result, t.trace >> 16, inv, t.cu);
        seen |= 1 << k;
        errors++;
      }
      charges[g] = t.cu;
      if (watch) {
        CHECK(t.status == 0 && (t.result & 65535) == (k == CLASSIC ? 0u
                                                      : k == PLAIN ? 1u
                                                                   : 2u));
        CHECK((t.result >> 16) == (unsigned)(k == FEE || k == TWO));
        visits += t.result & 65535;
        feeSites += t.result >> 16;
      }
      totals[k] = t.cu;
      cu += t.cu;
      calls += inv;
      failures += fail;
    }
    CHECK(!errors && checked == n);
    for (unsigned i = 0; i < n; i++) {
      unsigned g = slot * n + i;
      int fail = rollback && g % 20 == 19;
      oracle(expected, packet(g, wide ? i / PAIRS : 0, fail), fail);
    }
    unpack_world(actual, result.map, count, arena);
    if (memcmp(expected, actual, state)) {
      unsigned j = 0;
      while (((uint8_t *)expected)[j] == ((uint8_t *)actual)[j])
        j++;
      fprintf(stderr, "slot %u account %u byte %u expected %u got %u\n", slot,
              j / 400, j % 400, ((uint8_t *)expected)[j],
              ((uint8_t *)actual)[j]);
      exit(2);
    }
  }
  if (n == N && blocks == SLOTS && !rollback && !(options >> 31)) {
    uint8_t digest[32];
    char hex[65];
    CHECK(SHA256((uint8_t *)charges, n * blocks * 8, digest));
    for (unsigned i = 0; i < 32; i++)
      snprintf(hex + 2 * i, 3, "%02x", digest[i]);
    printf("CU_SHA256=%s\n", hex);
    CHECK(!strcmp(hex, "53e1ad7ca4d8bd1e2816d5cdcb21e7d4aff0cf9c988f82874341787"
                       "6f6db67da") &&
          cu == 56444000 && calls == 32000);
  }
  if (watch)
    printf("multi3_visits=%u fee_sites=%u\n", visits, feeSites);
  free(charges);
  if (n == N && !wide)
    check_world(actual, rollback ? ROLLBACK : W1, blocks);
  printf("gpu_p50=%.4f calls=%u failures=%u cu=%lu last_cu=%u/%u/%u/%u "
         "wall=%.4f p50=%.4f tps=%.1f gcu/s=%.6f vram=%.3f hwm=%.3f\n",
         median(gpuTimes, blocks), calls, failures, cu, totals[0], totals[1],
         totals[2], totals[3], elapsed, median(times, blocks),
         n * blocks * 1000. / elapsed, cu / (elapsed * 1e6),
         (cache.size + bank.size + scratch.size) / 1048576., hwm());
  free(queue);
  free(ends);
  free(order);
  free(inputs);
  free(expected);
  free(actual);
  free(space);
  free(raw);
  release(scratch);
  release(result);
  release(bank);
}
#include "tests.h"
#include <unistd.h>
#include "replay.h"
#include "live.h"
int main(int argc, char **argv) {
  CHECK(argc == 7);
  unsigned height = getenv("CPI_HEIGHT") ? atoi(getenv("CPI_HEIGHT")) : 9;
  unsigned trace = getenv("CPI_TRACE") ? atoi(getenv("CPI_TRACE")) : 64;
  CHECK(height >= 1 && height <= 255 && trace >= 1 && trace <= 32767);
  options =
      3 | (height << 8) | (trace << 16) | (getenv("CPI_1000") ? 1u << 31 : 0);
  setbuf(stdout, NULL);
  check_dag();
  fixture_keys();
  initialize(32);
  CHECK(strstr(props.deviceName, "RX 6750 XT") &&
        strstr(props.deviceName, "RADV"));
  queued = getenv("READY_QUEUE") != NULL;
  CHECK(!queued || atoi(argv[6]) < 2);
  direct = atoi(argv[6]) < 2 && atoi(argv[3]) == 1 && !getenv("CHECK_MULTI3") &&
           !strcmp(argv[1], "build/vm1.spv");
  int quoting = atoi(argv[6]) == 5 && getenv("QUOTES");
  VkPipeline pipe = pipeline(quoting  ? "build/quote_vm_hot.spv"
                             : direct ? "build/direct_vm_hot.spv"
                                      : argv[1],
                             32);
  unsigned scenario = atoi(argv[6]);
  if (scenario != 4)
    service = pipeline(quoting         ? "build/quote_vm_service.spv"
                       : direct        ? "build/direct_vm_service.spv"
                       : scenario >= 5 ? "build/live_service.spv"
                                       : "build/service.spv",
                       32);
  else
    rounds = 0;
  if (service)
    setup = pipeline(quoting                  ? "build/quote_block.spv"
                     : direct                 ? "build/direct_block.spv"
                     : scenario >= 5          ? "build/live_block.spv"
                     : getenv("CHECK_MULTI3") ? "build/block_watch.spv"
                                              : "build/block.spv",
                     32);
  Buffer cache = alloc_buffer((scenario == 4 ? 512 : 32) << 20, usage, mapped);

  unsigned mode = atoi(argv[3]), n = atoi(argv[4]), blocks = atoi(argv[5]),
           test = atoi(argv[6]);
  CHECK(n && n <= MAX_TX && blocks && blocks <= 101 && mode <= 1 && test <= 5);
  if (test == 5)
    live_run(cache, pipe, argv[2], n);
  else if (test == 4)
    replay(cache, pipe, argv[2]);
  else if (test == 3)
    test_cpi(cache, pipe);
  else {
    install(cache, argv[2]);
    bench(cache, pipe, mode, n, blocks, test == 1, test == 2);
  }
  release(cache);
  if (setup)
    vkDestroyPipeline(device, setup, NULL);
  if (service)
    vkDestroyPipeline(device, service, NULL);
  vkDestroyPipeline(device, pipe, NULL);
  vkDestroyDescriptorPool(device, descriptors, NULL);
  vkDestroyDescriptorSetLayout(device, setLayout, NULL);
  vkDestroyPipelineLayout(device, layout, NULL);
  vkDestroyQueryPool(device, queries, NULL);
  vkDestroyCommandPool(device, pool, NULL);
  vkDestroyDevice(device, NULL);
  vkDestroyInstance(instance, NULL);
}
