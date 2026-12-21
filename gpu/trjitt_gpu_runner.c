// Linux, little endian. Run via build_and_bench.sh with trusted verified
// inputs.
#define _POSIX_C_SOURCE 200809L
#include "reference.h"
#include <stddef.h>
#include <time.h>
#include <vulkan/vulkan.h>

#define CHECK(x)                                                               \
  do {                                                                         \
    if (!(x)) {                                                                \
      fprintf(stderr, "%s:%d: %s failed\n", __FILE__, __LINE__, #x);           \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
#define VK(x)                                                                  \
  do {                                                                         \
    VkResult res = (x);                                                        \
    if (res != VK_SUCCESS) {                                                   \
      fprintf(stderr, "VkResult %d\n", res);                                   \
      CHECK(0);                                                                \
    }                                                                          \
  } while (0)

static double millis(clockid_t clock) {
  struct timespec t;
  CHECK(clock_gettime(clock, &t) == 0);
  return 1000.0 * t.tv_sec + 1e-6 * t.tv_nsec;
}
static int compare(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}
static double median(double *x, unsigned n) {
  qsort(x, n, sizeof(*x), compare);
  return x[n / 2];
}

static void *read_file(const char *path, size_t *sz) {
  FILE *f = fopen(path, "rb");
  CHECK(f && !fseek(f, 0, SEEK_END));
  long n = ftell(f);
  CHECK(n > 0 && n <= INT32_MAX);
  *sz = n;
  rewind(f);
  void *p = malloc(n);
  CHECK(p && fread(p, 1, n, f) == (size_t)n);
  fclose(f);
  return p;
}

static VkInstance instance;
static VkDevice device;
static VkPhysicalDevice gpu;
static VkPhysicalDeviceProperties props;
static VkQueue queue;
static VkCommandPool pool;
static VkCommandBuffer cmd;
static VkDescriptorSetLayout setLayout;
static VkDescriptorPool descriptors;
static VkDescriptorSet set;
static VkPipelineLayout layout;
static VkQueryPool queries;
static uint64_t stampMask;

typedef struct {
  VkBuffer handle;
  VkDeviceMemory memory;
  VkDeviceSize size;
  uint32_t *map;
} Buffer;
static Buffer alloc_buffer(VkDeviceSize bytes, VkBufferUsageFlags usage,
                           VkMemoryPropertyFlags flags) {
  CHECK(bytes <= props.limits.maxStorageBufferRange);
  Buffer b = {.size = bytes};
  VkBufferCreateInfo ci = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
                           .size = bytes,
                           .usage = usage};
  VK(vkCreateBuffer(device, &ci, NULL, &b.handle));
  VkMemoryRequirements req;
  vkGetBufferMemoryRequirements(device, b.handle, &req);
  VkPhysicalDeviceMemoryProperties mem;
  vkGetPhysicalDeviceMemoryProperties(gpu, &mem);
  uint32_t i = 0;
  for (; i < mem.memoryTypeCount; i++)
    if ((req.memoryTypeBits & (1u << i)) &&
        (mem.memoryTypes[i].propertyFlags & flags) == flags &&
        mem.memoryHeaps[mem.memoryTypes[i].heapIndex].size >= req.size)
      break;
  if (i == mem.memoryTypeCount &&
      (flags & VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT) &&
      (flags & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)) {
    VkMemoryPropertyFlags fb = flags & ~(VkMemoryPropertyFlags)VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
    for (i = 0; i < mem.memoryTypeCount; i++)
      if ((req.memoryTypeBits & (1u << i)) &&
          (mem.memoryTypes[i].propertyFlags & fb) == fb)
        break;
  }
  CHECK(i < mem.memoryTypeCount);
  VkMemoryAllocateInfo ai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
                             .allocationSize = req.size,
                             .memoryTypeIndex = i};
  if (vkAllocateMemory(device, &ai, NULL, &b.memory) != VK_SUCCESS &&
      (flags & VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT) &&
      (flags & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)) {
    VkMemoryPropertyFlags fb = flags & ~(VkMemoryPropertyFlags)VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
    for (i = 0; i < mem.memoryTypeCount; i++)
      if ((req.memoryTypeBits & (1u << i)) &&
          (mem.memoryTypes[i].propertyFlags & fb) == fb)
        break;
    CHECK(i < mem.memoryTypeCount);
    ai.memoryTypeIndex = i;
    VK(vkAllocateMemory(device, &ai, NULL, &b.memory));
  } else {
    CHECK(b.memory != VK_NULL_HANDLE);
  }
  VK(vkBindBufferMemory(device, b.handle, b.memory, 0));
  if (flags & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)
    VK(vkMapMemory(device, b.memory, 0, bytes, 0, (void **)&b.map));
  return b;
}
static void release(Buffer b) {
  if (b.map)
    vkUnmapMemory(device, b.memory);
  vkDestroyBuffer(device, b.handle, NULL);
  vkFreeMemory(device, b.memory, NULL);
}

static int g_use_sg_size_control = 0;

static void initialize(unsigned width) {
  VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
                           .apiVersion = VK_API_VERSION_1_3};
  VkInstanceCreateInfo ic = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
                             .pApplicationInfo = &app};
  VK(vkCreateInstance(&ic, NULL, &instance));
  uint32_t count = 0;
  VK(vkEnumeratePhysicalDevices(instance, &count, NULL));
  CHECK(count >= 1);
  VkPhysicalDevice devs[32];
  if (count > 32)
    count = 32;
  VK(vkEnumeratePhysicalDevices(instance, &count, devs));

  const char *filter = getenv("TRJITT_GPU_DEVICE");
  unsigned needed = VK_SUBGROUP_FEATURE_ARITHMETIC_BIT |
                    VK_SUBGROUP_FEATURE_BALLOT_BIT |
                    VK_SUBGROUP_FEATURE_BASIC_BIT;

  int best_score = -1;
  int best_sg_ctrl = 0;
  int best_ext_types = 0;
  VkPhysicalDeviceDriverProperties best_driver = {0};

  for (uint32_t d = 0; d < count; d++) {
    VkPhysicalDeviceDriverProperties driver = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceSubgroupSizeControlProperties sizes = {
        .sType =
            VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES,
        .pNext = &driver};
    VkPhysicalDeviceSubgroupProperties sg = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
        .pNext = &sizes};
    VkPhysicalDeviceProperties2 info = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &sg};
    vkGetPhysicalDeviceProperties2(devs[d], &info);

    if (filter && *filter && !strstr(info.properties.deviceName, filter))
      continue;

    VkPhysicalDeviceVulkan13Features f13_av = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES};
    VkPhysicalDeviceVulkan12Features f12_av = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
        .pNext = &f13_av};
    VkPhysicalDeviceFeatures2 f2_av = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f12_av};
    vkGetPhysicalDeviceFeatures2(devs[d], &f2_av);

    if (!f2_av.features.shaderInt64)
      continue;
    if ((sg.supportedOperations & needed) != needed ||
        info.properties.limits.maxComputeSharedMemorySize < 32768)
      continue;

    int can_ctrl = f13_av.subgroupSizeControl &&
                   (sizes.requiredSubgroupSizeStages & VK_SHADER_STAGE_COMPUTE_BIT) &&
                   width >= sizes.minSubgroupSize && width <= sizes.maxSubgroupSize;
    int can_nat = (sg.subgroupSize == width);
    if (!can_ctrl && !can_nat)
      continue;

    int score = 100;
    if (info.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU)
      score += 1000;
    else if (info.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU)
      score += 500;
    if (driver.driverID == VK_DRIVER_ID_NVIDIA_PROPRIETARY ||
        driver.driverID == VK_DRIVER_ID_MESA_RADV ||
        driver.driverID == VK_DRIVER_ID_INTEL_OPEN_SOURCE_MESA)
      score += 25;

    if (score > best_score) {
      best_score = score;
      gpu = devs[d];
      props = info.properties;
      best_driver = driver;
      best_sg_ctrl = can_ctrl ? 1 : 0;
      best_ext_types = f12_av.shaderSubgroupExtendedTypes ? 1 : 0;
    }
  }
  CHECK(best_score >= 0);
  g_use_sg_size_control = best_sg_ctrl;
  printf("device=%s driver=%s subgroup=%u (ctrl=%d) max_LDS=%u\n",
         props.deviceName, best_driver.driverInfo, width, g_use_sg_size_control,
         props.limits.maxComputeSharedMemorySize);

  VkQueueFamilyProperties q[32];
  count = 32;
  vkGetPhysicalDeviceQueueFamilyProperties(gpu, &count, q);
  unsigned family = 0;
  while (family < count && (!(q[family].queueFlags & VK_QUEUE_COMPUTE_BIT) ||
                            !q[family].timestampValidBits))
    family++;
  CHECK(family < count);
  stampMask = (q[family].timestampValidBits >= 64)
                  ? UINT64_MAX
                  : (UINT64_MAX >> (64 - q[family].timestampValidBits));
  float priority = 1;
  VkDeviceQueueCreateInfo qc = {.sType =
                                    VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
                                .queueFamilyIndex = family,
                                .queueCount = 1,
                                .pQueuePriorities = &priority};
  VkPhysicalDeviceVulkan13Features f13 = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
      .subgroupSizeControl = g_use_sg_size_control ? VK_TRUE : VK_FALSE};
  VkPhysicalDeviceVulkan12Features f12 = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
      .pNext = g_use_sg_size_control ? &f13 : NULL,
      .shaderSubgroupExtendedTypes = best_ext_types ? VK_TRUE : VK_FALSE};
  VkPhysicalDeviceFeatures features = {.shaderInt64 = VK_TRUE};
  VkDeviceCreateInfo dc = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
                           .pNext = best_ext_types ? (void *)&f12
                                                   : (g_use_sg_size_control ? (void *)&f13 : NULL),
                           .queueCreateInfoCount = 1,
                           .pQueueCreateInfos = &qc,
                           .pEnabledFeatures = &features};
  VK(vkCreateDevice(gpu, &dc, NULL, &device));
  vkGetDeviceQueue(device, family, 0, &queue);
  VkCommandPoolCreateInfo pc = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
      .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
      .queueFamilyIndex = family};
  VK(vkCreateCommandPool(device, &pc, NULL, &pool));
  VkCommandBufferAllocateInfo ba = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
      .commandPool = pool,
      .commandBufferCount = 1};
  VK(vkAllocateCommandBuffers(device, &ba, &cmd));
  VkQueryPoolCreateInfo query = {.sType =
                                     VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                                 .queryType = VK_QUERY_TYPE_TIMESTAMP,
                                 .queryCount = 4};
  VK(vkCreateQueryPool(device, &query, NULL, &queries));
  VkDescriptorSetLayoutBinding bindings[3];
  for (int i = 0; i < 3; i++)
    bindings[i] = (VkDescriptorSetLayoutBinding){
        .binding = i,
        .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
        .descriptorCount = 1,
        .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT};
  VkDescriptorSetLayoutCreateInfo dl = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
      .bindingCount = 3,
      .pBindings = bindings};
  VK(vkCreateDescriptorSetLayout(device, &dl, NULL, &setLayout));
  VkDescriptorPoolSize size = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3};
  VkDescriptorPoolCreateInfo dp = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
      .poolSizeCount = 1,
      .pPoolSizes = &size,
      .maxSets = 1};
  VK(vkCreateDescriptorPool(device, &dp, NULL, &descriptors));
  VkDescriptorSetAllocateInfo da = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
      .descriptorPool = descriptors,
      .descriptorSetCount = 1,
      .pSetLayouts = &setLayout};
  VK(vkAllocateDescriptorSets(device, &da, &set));
  VkPushConstantRange range = {VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(Config)};
  VkPipelineLayoutCreateInfo pl = {
      .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
      .setLayoutCount = 1,
      .pSetLayouts = &setLayout,
      .pushConstantRangeCount = 1,
      .pPushConstantRanges = &range};
  VK(vkCreatePipelineLayout(device, &pl, NULL, &layout));
}

static VkPipeline pipeline(const char *path, unsigned width) {
  size_t bytes;
  uint32_t *spv = read_file(path, &bytes);
  VkShaderModuleCreateInfo module = {
      .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
      .codeSize = bytes,
      .pCode = spv};
  VkShaderModule shader;
  VK(vkCreateShaderModule(device, &module, NULL, &shader));
  free(spv);
  VkPipelineShaderStageRequiredSubgroupSizeCreateInfo req = {
      .sType =
          VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
      .requiredSubgroupSize = width};
  VkComputePipelineCreateInfo ci = {
      .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
      .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                .pNext = g_use_sg_size_control ? &req : NULL,
                .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                .module = shader,
                .pName = "main"},
      .layout = layout};
  VkPipeline p;
  VK(vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &ci, NULL, &p));
  vkDestroyShaderModule(device, shader, NULL);
  return p;
}

static void copy(Buffer from, Buffer to) {
  VkBufferCopy region = {.size = to.size < from.size ? to.size : from.size};
  vkCmdCopyBuffer(cmd, from.handle, to.handle, 1, &region);
}
static void barrier(VkPipelineStageFlags a, VkAccessFlags src,
                    VkPipelineStageFlags b, VkAccessFlags dst) {
  VkMemoryBarrier m = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                       .srcAccessMask = src,
                       .dstAccessMask = dst};
  vkCmdPipelineBarrier(cmd, a, b, 0, 1, &m, 0, NULL, 0, NULL);
}
static void begin(void) {
  VkCommandBufferBeginInfo bi = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
  VK(vkBeginCommandBuffer(cmd, &bi));
}
static double submit(void) {
  VkSubmitInfo s = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
                    .commandBufferCount = 1,
                    .pCommandBuffers = &cmd};
  double t = millis(CLOCK_MONOTONIC);
  VK(vkQueueSubmit(queue, 1, &s, VK_NULL_HANDLE));
  VK(vkQueueWaitIdle(queue));
  return millis(CLOCK_MONOTONIC) - t;
}
static uint32_t index_of(unsigned i, unsigned k) {
  return (i & ~31u) * WORDS + 32 * k + (i & 31u);
}
static void pack(uint32_t *p, unsigned i, const Record *x) {
  for (unsigned k = 0; k < WORDS; k++)
    memcpy(p + index_of(i, k), (const char *)x + 4 * k, 4);
}
static void check_output(const uint32_t *p, unsigned n,
                         const Record *expected) {
  for (unsigned i = 0; i < n; i++) {
    Record x;
    for (unsigned k = 0; k < WORDS; k++)
      memcpy((char *)&x + 4 * k, p + index_of(i, k), 4);
    if (memcmp(&x, expected + i, WORDS * 4)) {
      unsigned j = 0;
      while (((uint8_t *)&x)[j] == ((const uint8_t *)&expected[i])[j])
        j++;
      fprintf(
          stderr,
          "lane %u byte %u: got code=%u r0=%lx cu=%ld, expected %u %lx %ld\n",
          i, j, x.code, x.r0, x.cu, expected[i].code, expected[i].r0,
          expected[i].cu);
      exit(2);
    }
  }
}
static void stamp(unsigned i) {
  vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, queries, i);
  if (i < 3)
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT,
                         VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, 0, 0, NULL, 0, NULL,
                         0, NULL);
}

int main(int argc, char **argv) {
  CHECK(argc >= 9);
  const char *name = argv[1];
  unsigned n = atoi(argv[2]), width = atoi(argv[3]), reps = atoi(argv[4]);
  CHECK(n >= PATTERNS && n <= 262144 && n % 128 == 0 && reps >= 1 &&
        reps <= 101 && reps % 2 == 1);
  size_t textSize;
  Slot *text = read_file(argv[5], &textSize);
  CHECK(textSize % 8 == 0);
  Config cfg = {textSize / 8, atoi(argv[6]), 3, 1024};
  int vectors = name[0] == 'v';
  if (vectors) {
    CHECK(strlen(name) == 2 && name[1] >= '0' && name[1] <= '3');
    cfg.version = name[1] - '0';
    cfg.stackWords = 2048; // The ISA suite touches a second guest frame.
  }
  setbuf(stdout, NULL);
  initialize(width);
  const VkMemoryPropertyFlags host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                     VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
  VkDeviceSize bytes = n * WORDS * 4;
  Buffer upload = alloc_buffer(bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host);
  Buffer readback = alloc_buffer(bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, host);
  Buffer program =
      alloc_buffer(textSize, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host);
  memcpy(program.map, text, textSize);
  Buffer buffers[3];
  VkDeviceSize sizes[] = {textSize, bytes + 4ull * n * cfg.stackWords,
                          4ull * n * 693};
  for (int i = 0; i < 3; i++) {
    buffers[i] = alloc_buffer(sizes[i],
                              VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                  VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                  VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                              VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
    VkDescriptorBufferInfo info = {buffers[i].handle, 0, sizes[i]};
    VkWriteDescriptorSet write = {
        .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
        .dstSet = set,
        .dstBinding = i,
        .descriptorCount = 1,
        .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
        .pBufferInfo = &info};
    vkUpdateDescriptorSets(device, 1, &write, 0, NULL);
  }
  begin();
  copy(program, buffers[0]);
  vkCmdFillBuffer(cmd, buffers[1].handle, bytes, VK_WHOLE_SIZE, 0);
  barrier(VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_WRITE_BIT,
          VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
          VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
  VK(vkEndCommandBuffer(cmd));
  submit();

  Record *ref = malloc(n * sizeof(*ref)), *input = malloc(n * sizeof(*input));
  CHECK(ref && input);
  uint64_t cost = 0;
  double baseline = 0;
  if (vectors) {
    size_t len;
    uint8_t *cases = read_file(argv[7], &len);
    CHECK(len == PATTERNS * WORDS * 8);
    for (unsigned i = 0; i < n; i++) {
      const uint8_t *ptr = cases + (i % PATTERNS) * WORDS * 8;
      memcpy(input + i, ptr, WORDS * 4);
      memcpy(ref + i, ptr + WORDS * 4, WORDS * 4);
    }
    free(cases);
    printf("%s Lean fixtures n=%u slots=%u\n", name, n, cfg.slots);
  } else {
    for (unsigned i = 0; i < n; i++) {
      input[i] = sample(name, i);
    }
    double cpu[101];
    for (unsigned t = 0; t <= reps; t++) {
      memcpy(ref, input, n * sizeof(*ref));
      double start = millis(CLOCK_THREAD_CPUTIME_ID);
      for (unsigned i = 0; i < n; i++)
        scalar(text, cfg, ref + i);
      if (t)
        cpu[t - 1] = millis(CLOCK_THREAD_CPUTIME_ID) - start;
    }
    unsigned changed = 0, hist[8] = {};
    FILE *cases = fopen(argv[7], "wb");
    CHECK(cases);
    for (unsigned i = 0; i < n; i++) {
      cost += input[i].cu - ref[i].cu;
      hist[ref[i].code]++;
      changed += memcmp(input[i].account, ref[i].account, ACCOUNT) != 0;
      if (i < PATTERNS) {
        CHECK(fwrite(input + i, 4, WORDS, cases) == WORDS);
        CHECK(fwrite(ref + i, 4, WORDS, cases) == WORDS);
      }
    }
    CHECK(!fclose(cases));
    baseline = median(cpu, reps);
    printf(
        "%s n=%u cu=%lu changed=%u ok=%u ooc=%u av=%u abort=%u cpu_ms=%.6f\n",
        name, n, cost, changed, hist[0], hist[1], hist[3], hist[7], baseline);
  }
  for (unsigned i = 0; i < n; i++)
    pack(upload.map, i, input + i);
  for (int arg = 8; arg < argc; arg++) {
    VkPipeline p = pipeline(argv[arg], width);
    begin();
    vkCmdResetQueryPool(cmd, queries, 0, 4);
    stamp(0);
    copy(upload, buffers[1]);
    barrier(VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_WRITE_BIT,
            VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                            &set, 0, NULL);
    vkCmdPushConstants(cmd, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg),
                       &cfg);
    stamp(1);
    vkCmdDispatch(cmd, n / 128, 1, 1);
    stamp(2);
    barrier(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT |
                VK_PIPELINE_STAGE_TRANSFER_BIT,
            VK_ACCESS_SHADER_WRITE_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
            VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_READ_BIT);
    copy(buffers[1], readback);
    barrier(VK_PIPELINE_STAGE_TRANSFER_BIT, VK_ACCESS_TRANSFER_WRITE_BIT,
            VK_PIPELINE_STAGE_HOST_BIT, VK_ACCESS_HOST_READ_BIT);
    stamp(3);
    VK(vkEndCommandBuffer(cmd));
    double wall[101], times[3][101];
    for (unsigned t = 0; t <= reps; t++) {
      double elapsed = submit();
      uint64_t stamps[4];
      VK(vkGetQueryPoolResults(device, queries, 0, 4, sizeof stamps, stamps, 8,
                               VK_QUERY_RESULT_64_BIT |
                                   VK_QUERY_RESULT_WAIT_BIT));
      check_output(readback.map, n, ref);
      if (!t)
        continue;
      wall[t - 1] = elapsed;
      for (int j = 0; j < 3; j++)
        times[j][t - 1] = ((stamps[j + 1] - stamps[j]) & stampMask) * 1e-6 *
                          props.limits.timestampPeriod;
    }
    double ms = median(times[1], reps);
    double best = times[1][0];
    CHECK(best > 0);
    if (vectors) {
      printf("%s parity=%u\n", argv[arg], n);
    } else
      printf("%s parity=%u upload_ms=%.6f kernel_ms=%.6f download_ms=%.6f "
             "wall_ms=%.6f Mtx_s=%.4f GCU_s=%.4f cpu_x=%.3f peak_Mtx_s=%.4f "
             "peak_GCU_s=%.4f\n",
             argv[arg], n, median(times[0], reps), ms, median(times[2], reps),
             median(wall, reps), n / (ms * 1000), cost / (ms * 1e6),
             baseline / ms, n / (best * 1000), cost / (best * 1e6));
    vkDestroyPipeline(device, p, NULL);
  }
  free(text);
  free(input);
  free(ref);
  for (int i = 0; i < 3; i++)
    release(buffers[i]);
  release(upload);
  release(readback);
  release(program);
  vkDestroyDescriptorPool(device, descriptors, NULL);
  vkDestroyPipelineLayout(device, layout, NULL);
  vkDestroyDescriptorSetLayout(device, setLayout, NULL);
  vkDestroyQueryPool(device, queries, NULL);
  vkDestroyCommandPool(device, pool, NULL);
  vkDestroyDevice(device, NULL);
  vkDestroyInstance(instance, NULL);
}
