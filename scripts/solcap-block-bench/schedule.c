// Reuse the repository Vulkan device selection, memory and pipeline helpers.
#define main standalone_runner
#include "trjitt_gpu_runner.c"
#undef main
#include <sys/resource.h>

typedef uint32_t U;
static void bind_buffer(U i, Buffer b) {
  VkDescriptorBufferInfo info = {b.handle, 0, b.size};
  VkWriteDescriptorSet write = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                                .dstSet = set,
                                .dstBinding = i,
                                .descriptorCount = 1,
                                .descriptorType =
                                    VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                                .pBufferInfo = &info};
  vkUpdateDescriptorSets(device, 1, &write, 0, NULL);
}

static void sync_memory(void) {
  barrier(VK_PIPELINE_STAGE_ALL_COMMANDS_BIT, VK_ACCESS_MEMORY_WRITE_BIT,
          VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
          VK_ACCESS_MEMORY_READ_BIT | VK_ACCESS_MEMORY_WRITE_BIT);
}

// Serial order oracle for all transactions, including read-after-write effects.
static U oracle(U *record, U *state) {
  U idx = record[0], cu = record[1], n = record[2], cpi = record[3],
    ok = record[4];
  U *keys = record + 5, sum = 0;
  for (U k = 0; k < n; k++) {
    U *lock = keys + 17 * k;
    U *v = state + 8 * (*lock >> 1);
    CHECK(!memcmp(v, lock + 1, 32));
    if (!(*lock & 1))
      CHECK(!memcmp(v, lock + 9, 32));
  }
  for (U t = 0; t < 256; t++) {
    U x = idx * 65537 + t + ok;
    for (U j = t; j < n * 8; j += 256)
      x ^= state[8 * (keys[17 * (j / 8)] >> 1) + j % 8] + j;
    for (U j = t; j < cpi; j += 256)
      x ^= keys[17 * n + j];
    for (U j = t; j < cu; j += 256)
      x = (x ^ (x >> 13)) * 1664525u + j;
    sum ^= x;
  }
  for (U j = 0; j < n; j++)
    if (keys[17 * j] & 1)
      memcpy(state + 8 * (keys[17 * j] >> 1), keys + 17 * j + 9, 32);
  return sum;
}
int main(int argc, char **argv) {
  CHECK(argc > 2);
  initialize(32);
  VkPipeline pipe = pipeline(argv[1], 32);
  U count = 0, keys = 0, words = 0;
  for (int i = 2; i < argc; i++) {
    size_t sz;
    U *a = read_file(argv[i], &sz);
    CHECK(sz >= 16 && sz == 16 + 4ull * a[3] && a[1] < 100000 &&
          a[2] < 1000000);
    count += a[1];
    keys += a[2];
    words += a[3] + 2 * a[1];
    free(a);
  }
  U usage =
      VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT;
  U flags = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
            VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  Buffer input = alloc_buffer(4ull * words, usage, flags),
         versions = alloc_buffer(32ull * keys, usage, flags),
         out = alloc_buffer(8ull * count, usage, flags);
  bind_buffer(0, input);
  bind_buffer(1, versions);
  bind_buffer(2, out);
  U *data = calloc(words, 4), *state = calloc(keys, 32),
    *initial = calloc(keys, 32), *expected = calloc(count, 8),
    *batch = calloc(count + 1, 4);
  U p = count, idx = 0, base = 0, levels = 0, ordered = 0;
  uint64_t units = 0, cpis = 0;
  for (int i = 2; i < argc; i++) {
    size_t sz;
    U *a = read_file(argv[i], &sz), *q = a + 4;
    U *write = calloc(a[2], 4), *access = calloc(a[2], 4),
      *level = calloc(a[1], 4), *offset = calloc(a[1], 4);
    U depth = 0;
    for (U j = 0; j < a[1]; j++) {
      CHECK(q + 4 <= a + 4 + a[3] && q[1] <= 256 && q[2] <= 65536 &&
            q[0] <= 1400000);
      U len = 4 + 17 * q[1] + q[2];
      CHECK(q + len <= a + 4 + a[3] && p + len + 1 <= words);
      offset[j] = p;
      data[p++] = idx;
      memcpy(data + p, q, 4 * len);
      units += q[0];
      cpis += q[2];
      // A read waits for the last writer. A write waits for all past accesses.
      for (U k = 0; k < q[1]; k++) {
        U lock = q[4 + 17 * k], key = lock >> 1;
        CHECK(key < a[2]);
        U dep = lock & 1 ? access[key] : write[key];
        if (level[j] < dep)
          level[j] = dep;
        if (!access[key]) {
          memcpy(initial + 8 * (base + key), q + 5 + 17 * k, 32);
          memcpy(state + 8 * (base + key), q + 5 + 17 * k, 32);
        }
        data[p + 4 + 17 * k] += 2 * base;
      }
      U end = level[j] + 1;
      if (depth < end)
        depth = end;
      for (U k = 0; k < q[1]; k++) {
        U lock = q[4 + 17 * k], key = lock >> 1;
        if (access[key] < end)
          access[key] = end;
        if (lock & 1)
          write[key] = end;
      }
      expected[idx * 2] = oracle(data + offset[j], state);
      idx++;
      q += len;
      p += len;
    }
    CHECK(q == a + 4 + a[3]);
    for (U l = 0; l < depth; l++) {
      batch[levels++] = ordered;
      for (U j = 0; j < a[1]; j++)
        if (level[j] == l)
          data[ordered++] = offset[j];
    }
    base += a[2];
    free(write);
    free(access);
    free(offset);
    free(level);
    free(a);
  }
  CHECK(ordered == count && p == words);
  batch[levels] = count;
  begin();

  vkCmdFillBuffer(cmd, out.handle, 0, VK_WHOLE_SIZE, 0);
  sync_memory();
  vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
  vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                          &set, 0, NULL);
  for (U i = 0; i < levels; i++) {
    vkCmdPushConstants(cmd, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 4,
                       batch + i);
    vkCmdDispatch(cmd, batch[i + 1] - batch[i], 1, 1);
    sync_memory();
  }
  VK(vkEndCommandBuffer(cmd));
  double samples[11];
  for (int i = -1; i < 11; i++) {
    double start = millis(CLOCK_MONOTONIC);
    memcpy(input.map, data, 4 * words);
    memcpy(versions.map, initial, 32 * keys);
    submit();
    if (i >= 0)
      samples[i] = millis(CLOCK_MONOTONIC) - start;
    CHECK(!memcmp(out.map, expected, 8 * count));
    CHECK(!memcmp(versions.map, state, 32 * keys));
  }
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  printf("slots=%d tx=%u keys=%u CU=%lu CPI=%lu levels=%u ms=%.4f "
         "buffer_bytes=%lu RSS_KiB=%ld mismatches=0\n",
         argc - 2, count, keys, units, cpis, levels, median(samples, 11),
         input.size + versions.size + out.size, ru.ru_maxrss);
  release(input);
  release(versions);
  release(out);
  vkDestroyPipeline(device, pipe, NULL);
  vkDestroyQueryPool(device, queries, NULL);
  vkDestroyDescriptorPool(device, descriptors, NULL);
  vkDestroyDescriptorSetLayout(device, setLayout, NULL);
  vkDestroyPipelineLayout(device, layout, NULL);
  vkDestroyCommandPool(device, pool, NULL);
  vkDestroyDevice(device, NULL);
  vkDestroyInstance(instance, NULL);
  return 0;
}
