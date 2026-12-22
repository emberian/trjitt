/* libtrjitt_gpu_quote: see trjitt_gpu_quote.h. Device memory holds three arenas (aco_runtime.glsl):
   programs, templates and callee layouts, and lanes. A batch is one command buffer:

     arguments in -> build lanes -> R x (scheduler -> every stage, indirect) -> receipts out

   All stages of a round run concurrently, since a lane waits for exactly one of them. A lane that
   is not done after R rounds, or whose CPI needs a callee layout, gets another command buffer. */
#define _GNU_SOURCE
#include "trjitt_gpu_quote.h"
#include "aco_jit.h"

#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vk_dyn.h"

_Static_assert(sizeof(trjitt_gpu_receipt_t) == sizeof(aco_quote_result_t), "receipt layout");

enum { MAX_PROGRAMS = 16, MAX_ROUNDS = 96, MAX_ARENAS = 4, MAX_SIG = 67, CHILD_LIST = 32, MAX_HIDDEN = 64, N_FIXED = 5, PROFILE_LANES = 32, MEMO_SLOTS = 4096, MEMO_ENTRY_WORDS = MEMO_SLOTS / 2 * 152 };
enum { P_TIER0, P_CRYPTO, P_CPI, P_SCHED, P_IO }; /* fixed pipelines */
enum { KIND_PRIV, KIND_SHARED, KIND_COW };

typedef struct {
  VkBuffer       handle;
  VkDeviceMemory memory;
  VkDeviceSize   size;
  uint8_t       *map;
} buf_t;

typedef struct {
  uint32_t       off, len, kind, writable, elsewhere;
  const uint8_t *data;        /* NULL: zeros, or already in the arena (shared_word set) */
  uint32_t       shared_word; /* 0: not placed yet */
  uint32_t       priv_word;
  uint32_t       header;      /* lane state that holds an account header: see markHeader() in aco_runtime.glsl */
} region_t;

typedef struct {
  uint8_t  key[32], owner[32];
  uint32_t v_off;             /* of the account's first header byte */
  uint32_t hdr_word, snap_word, data_word; /* in ZONE_PRIV; data_word 0xffffffff when shared */
  uint32_t shared_word;
  uint32_t len, first;        /* `first`: index of the first occurrence of this key */
  uint8_t  signer, writable, executable;
} acct_t;

/* A pattern in the SharedArena: a root template or a callee layout */
typedef struct {
  uint32_t  vec, prog, heap_bytes;
  uint32_t  ix_off, ix_len;
  uint32_t  n_regions;
  region_t *regions;          /* data pointers are not kept */
  uint32_t  n_accts, n_hidden;
  acct_t   *accts;            /* the call's accounts, then those only later top-level calls use */
  uint32_t  child_list, n_children;
  uint64_t  tag;                /* first 8 bytes of instruction data */
  int       is_root;
  uint32_t  img;                /* word offset of its ZONE_PRIV image */
  uint32_t  transfer;           /* callee layouts: word offset of the in-place call's description, 0: none */
  int       event_open;         /* may be an event call once the memo has the addresses it derives */
} pattern_t;

typedef struct {
  aco_program_image_t img;
  uint32_t            insn_vec;
  int                 token;   /* TOKEN_* */
} program_t;
enum { TOKEN_NONE, TOKEN_SPL, TOKEN_2022 };

/* Lane state and the control block, arguments and receipts behind it. A batch larger than one
   storage buffer can hold is spread over several buffers of the same layout: lane L of a batch is
   lane L % per of buffer L / per. They run in one command buffer, stage by stage. */
typedef struct {
  buf_t    buf[MAX_ARENAS];
  uint32_t n_bufs;
  uint32_t per, levels, stride; /* lanes per level and buffer (multiple of 32), words per lane */
  uint32_t trace_words;
  uint32_t ctrl, lists, args;   /* word offsets */
  uint32_t ctrl_stages;
  int      zeroed;
} arena_t;

/* What one command buffer in flight owns. The context's own copy is the slot being recorded or read;
   `spare` is the other one (see submit_stream). */
typedef struct {
  VkCommandBuffer cmd;
  VkFence         fence;
  VkQueryPool     queries;
  buf_t           up, down;
} slot_t;

struct trjitt_gpu_quote {
  trjitt_gpu_quote_options_t o;
  char  shader_dir[1024], compiler[256], cache_path[1024], trace_path[1024];
  char  err[512];
  char  device_name[256];

  VkInstance            instance;
  VkPhysicalDevice      gpu;
  VkPhysicalDeviceProperties props;
  VkPhysicalDeviceMemoryProperties mem;
  VkDevice              device;
  VkQueue               queue;
  uint64_t              stamp_mask;
  int                   sg_ctrl;
  VkCommandPool         pool;
  VkCommandBuffer       cmd;
  VkFence               fence;
  VkQueryPool           queries;
  slot_t                spare;
  int                   steady;      /* the last batch finished in one command buffer and asked for nothing */
  VkDescriptorSetLayout dsl;
  VkDescriptorPool      dpool;
  VkDescriptorSet       dset[MAX_ARENAS]; /* bindings 0 and 1 the same in all; 2 = lane buffer k */
  VkPipelineLayout      layout;
  VkPipelineCache       cache;

  VkPipeline fixed[N_FIXED];
  VkPipeline profile_tier0;
  VkPipeline stage[ACO_MAX_STAGES]; /* [0] unused: Tier-0 */
  uint32_t   n_tier1;

  buf_t     prog_buf, tmpl_buf, up, down;
  uint32_t  prog_vecs, tmpl_words;
  uint32_t *tmpl_host;         /* what tmpl_buf holds: that is write-combined memory, too slow to read */
  uint32_t  tmpl_flushed;      /* words of it already copied over */
  program_t progs[MAX_PROGRAMS];
  uint32_t  n_progs;
  pattern_t *pats;
  uint32_t  n_pats, cap_pats;
  uint32_t *roots;             /* template id -> pattern */
  uint32_t  n_roots, cap_roots;
  uint32_t *rank;               /* template id -> position in lane order; valid for n_ranked templates */
  uint32_t  n_ranked;
  uint32_t  max_priv_words;
  struct { uint64_t hash; uint32_t word, len; } *dedup;
  uint32_t  n_dedup, cap_dedup;

  arena_t  arena;
  uint32_t rounds_hint;
  /* Which stages had work in each round of recent batches. Offering a round to a stage with nothing to
     do costs the device about 4 us, and a call visits one stage per round, so once a batch has run
     with every stage in every round the next ones record only what it used. A lane that wants a
     stage its round leaves out waits, and the batch ends with another command buffer. */
  uint64_t plan[MAX_ROUNDS];
  uint32_t plan_rounds;        /* 0: record everything */
  uint32_t plan_pause;         /* batches to record in full before the plan is used again */
  uint32_t plan_misses;
  uint32_t round;              /* 1..255 in turn, over all submissions */
  uint32_t last_lanes;
  uint32_t *order;             /* lane -> quote of the submission in progress or last run */
  uint32_t  cap_order;
  uint32_t down_group;         /* 1 + lane group whose state read_input left in `down` */

  uint32_t memo_tab, n_memo;   /* program-address memo: word offset of its slots, entries in it */
  uint32_t memo_at, memo_end;  /* its entries: next free word, end of their region */
  uint32_t tmpl_base;          /* first template word: what precedes it outlives trjitt_gpu_quote_new_slot */

  /* round_timing: device time and groups per stage of each round of the last submission */
  struct { double ms; uint32_t groups[ACO_MAX_STAGES]; } *round_log;
  uint32_t n_round_log, cap_round_log;
};

static _Thread_local char g_open_err[512];

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e3 + (double)t.tv_nsec * 1e-6;
}

static int fail(trjitt_gpu_quote_t *q, int code, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(q->err, sizeof(q->err), fmt, ap);
  va_end(ap);
  return code;
}

#define VKT(call)                                                                            \
  do {                                                                                       \
    VkResult _r = (call);                                                                    \
    if (_r != VK_SUCCESS)                                                                    \
      return fail(q, _r == VK_ERROR_OUT_OF_HOST_MEMORY || _r == VK_ERROR_OUT_OF_DEVICE_MEMORY \
                         ? TRJITT_GPU_ERR_NOMEM : TRJITT_GPU_ERR_DEVICE,                     \
                  "%s: VkResult %d", #call, (int)_r);                                        \
  } while (0)
#define TRY(call)                    \
  do {                               \
    int _rc = (call);                \
    if (_rc != TRJITT_GPU_OK) return _rc; \
  } while (0)

/* ---------------------------------------------------------------- buffers */

static const VkMemoryPropertyFlags k_bar = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                           VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
static const VkMemoryPropertyFlags k_host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
static const VkMemoryPropertyFlags k_cached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                              VK_MEMORY_PROPERTY_HOST_CACHED_BIT;

static void free_buf(trjitt_gpu_quote_t *q, buf_t *b) {
  if (b->map) vkUnmapMemory(q->device, b->memory);
  if (b->handle) vkDestroyBuffer(q->device, b->handle, NULL);
  if (b->memory) vkFreeMemory(q->device, b->memory, NULL);
  memset(b, 0, sizeof(*b));
}

static int try_buf(trjitt_gpu_quote_t *q, buf_t *b, VkDeviceSize bytes, VkMemoryPropertyFlags want) {
  memset(b, 0, sizeof(*b));
  if (bytes == 0 || bytes > q->props.limits.maxStorageBufferRange) {
    return fail(q, TRJITT_GPU_ERR_CAPACITY, "a %llu-byte buffer exceeds the device's storage buffer range",
                (unsigned long long)bytes);
  }
  VkBufferCreateInfo ci = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = bytes,
                           .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                    VK_BUFFER_USAGE_TRANSFER_DST_BIT | VK_BUFFER_USAGE_INDIRECT_BUFFER_BIT};
  VKT(vkCreateBuffer(q->device, &ci, NULL, &b->handle));
  VkMemoryRequirements req;
  vkGetBufferMemoryRequirements(q->device, b->handle, &req);
  uint32_t idx = UINT32_MAX;
  for (uint32_t i = 0; i < q->mem.memoryTypeCount && idx == UINT32_MAX; i++) {
    if ((req.memoryTypeBits & (1u << i)) && (q->mem.memoryTypes[i].propertyFlags & want) == want &&
        q->mem.memoryHeaps[q->mem.memoryTypes[i].heapIndex].size >= req.size) idx = i;
  }
  VkMemoryAllocateInfo ai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = req.size, .memoryTypeIndex = idx};
  VkResult r = idx == UINT32_MAX ? VK_ERROR_OUT_OF_DEVICE_MEMORY : vkAllocateMemory(q->device, &ai, NULL, &b->memory);
  if (r == VK_SUCCESS) r = vkBindBufferMemory(q->device, b->handle, b->memory, 0);
  if (r == VK_SUCCESS && (want & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)) {
    r = vkMapMemory(q->device, b->memory, 0, VK_WHOLE_SIZE, 0, (void **)&b->map);
  }
  if (r != VK_SUCCESS) {
    free_buf(q, b);
    return fail(q, TRJITT_GPU_ERR_NOMEM, "cannot allocate %llu bytes (VkResult %d)", (unsigned long long)bytes, (int)r);
  }
  b->size = bytes;
  return TRJITT_GPU_OK;
}

/* Host-written, device-read: in device memory when the BAR covers it */
static int upload_buf(trjitt_gpu_quote_t *q, buf_t *b, VkDeviceSize bytes) {
  if (try_buf(q, b, bytes, k_bar) == TRJITT_GPU_OK) return TRJITT_GPU_OK;
  return try_buf(q, b, bytes, k_host);
}

static void bind_buf(trjitt_gpu_quote_t *q, uint32_t set, uint32_t slot, const buf_t *b) {
  VkDescriptorBufferInfo info = {b->handle, 0, b->size};
  VkWriteDescriptorSet w = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = q->dset[set], .dstBinding = slot,
                            .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &info};
  vkUpdateDescriptorSets(q->device, 1, &w, 0, NULL);
}

/* ---------------------------------------------------------------- pipelines */

typedef struct {
  trjitt_gpu_quote_t *q; /* read-only here: this runs on compile threads */
  const char *glsl;
  size_t      len;
  VkPipeline  pipe;
  int         rc;
  char        why[352];
} build_t;

static void build_pipeline(build_t *b) {
  trjitt_gpu_quote_t *q = b->q;
  uint32_t *spv = NULL;
  size_t bytes = 0;
  b->pipe = VK_NULL_HANDLE;
  if (aco_jit_compile_spirv(b->glsl, b->len, q->shader_dir, q->compiler, &spv, &bytes, NULL) != ACO_JIT_SUCCESS) {
    b->rc = TRJITT_GPU_ERR_COMPILER;
    snprintf(b->why, sizeof(b->why), "%s rejected a generated shader, or is not installed", q->compiler);
    return;
  }
  VkShaderModuleCreateInfo mi = {.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = bytes, .pCode = spv};
  VkShaderModule mod = VK_NULL_HANDLE;
  VkResult r = vkCreateShaderModule(q->device, &mi, NULL, &mod);
  if (r == VK_SUCCESS) {
    VkPipelineShaderStageRequiredSubgroupSizeCreateInfo sg = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO, .requiredSubgroupSize = 32};
    VkComputePipelineCreateInfo ci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .pNext = q->sg_ctrl ? &sg : NULL,
                  .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = mod, .pName = "main"},
        .layout = q->layout};
    r = vkCreateComputePipelines(q->device, q->cache, 1, &ci, NULL, &b->pipe);
    vkDestroyShaderModule(q->device, mod, NULL);
  }
  free(spv);
  b->rc = r == VK_SUCCESS ? TRJITT_GPU_OK : TRJITT_GPU_ERR_DEVICE;
  if (r != VK_SUCCESS) snprintf(b->why, sizeof(b->why), "pipeline creation: VkResult %d", (int)r);
}

/* GLSL of a fixed shader; NULL on failure */
static char *fixed_glsl(int which, int trace, size_t *len) {
  char *glsl = NULL;
  int rc;
  static const aco_sbpf_slot_t k_exit = {.op = 0x95};
  switch (which) {
    case P_TIER0: {
      aco_program_view_t v = {.text = &k_exit, .slot_count = 1}; /* Tier-0 is program-independent */
      aco_emit_opts_t o = {.mode = ACO_EMIT_TIER0_INTERP, .enable_cow_slabs = 1, .trace_pcs = trace, .enable_pda_memo = 1};
      rc = aco_jit_emit_glsl(&v, &o, &glsl, len, NULL);
      break;
    }
    case P_CRYPTO: rc = aco_jit_emit_crypto_service_glsl(ACO_SERVICE_COW | ACO_SERVICE_PDA_MEMO, &glsl, len); break;
    case P_CPI:    rc = aco_jit_emit_cpi_service_glsl(ACO_SERVICE_COW | ACO_SERVICE_PDA_MEMO, &glsl, len); break;
    case P_SCHED:  rc = aco_jit_emit_scheduler_glsl(&glsl, len); break;
    default:       rc = aco_jit_emit_quote_io_glsl(&glsl, len); break;
  }
  return rc == ACO_JIT_SUCCESS ? glsl : NULL;
}

static void *build_thread(void *arg) {
  build_pipeline((build_t *)arg);
  return NULL;
}

/* The fixed shaders, and the profiling interpreter, side by side */
static int build_all_fixed(trjitt_gpu_quote_t *q) {
  build_t b[N_FIXED + 1];
  pthread_t th[N_FIXED + 1];
  int live[N_FIXED + 1], rc = TRJITT_GPU_OK;
  for (int i = 0; i <= N_FIXED; i++) {
    b[i] = (build_t){.q = q, .rc = TRJITT_GPU_ERR_COMPILER, .why = "the emitter failed"};
    b[i].glsl = fixed_glsl(i < N_FIXED ? i : P_TIER0, i == N_FIXED, &b[i].len);
    live[i] = b[i].glsl && pthread_create(&th[i], NULL, build_thread, &b[i]) == 0;
    if (b[i].glsl && !live[i]) build_pipeline(&b[i]);
  }
  for (int i = 0; i <= N_FIXED; i++) {
    if (live[i]) pthread_join(th[i], NULL);
    free((void *)(uintptr_t)b[i].glsl);
    *(i < N_FIXED ? &q->fixed[i] : &q->profile_tier0) = b[i].pipe;
    if (b[i].rc != TRJITT_GPU_OK) rc = fail(q, b[i].rc, "fixed shader %d: %s", i, b[i].why);
  }
  return rc;
}

static void load_cache(trjitt_gpu_quote_t *q) {
  VkPipelineCacheCreateInfo ci = {.sType = VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO};
  void *data = NULL;
  FILE *f = q->cache_path[0] ? fopen(q->cache_path, "rb") : NULL;
  if (f) {
    if (fseek(f, 0, SEEK_END) == 0) {
      long n = ftell(f);
      rewind(f);
      if (n > 0 && (data = malloc((size_t)n)) && fread(data, 1, (size_t)n, f) == (size_t)n) {
        ci.initialDataSize = (size_t)n; /* the driver validates the header and ignores a foreign cache */
        ci.pInitialData = data;
      }
    }
    fclose(f);
  }
  if (vkCreatePipelineCache(q->device, &ci, NULL, &q->cache) != VK_SUCCESS) q->cache = VK_NULL_HANDLE;
  free(data);
}

static void save_cache(trjitt_gpu_quote_t *q) {
  size_t n = 0;
  if (!q->cache || !q->cache_path[0] || vkGetPipelineCacheData(q->device, q->cache, &n, NULL) != VK_SUCCESS || !n) return;
  void *data = malloc(n);
  char tmp[1100];
  snprintf(tmp, sizeof(tmp), "%s.%ld.tmp", q->cache_path, (long)getpid());
  FILE *f = data && vkGetPipelineCacheData(q->device, q->cache, &n, data) == VK_SUCCESS ? fopen(tmp, "wb") : NULL;
  if (f) {
    int ok = fwrite(data, 1, n, f) == n;
    ok &= fclose(f) == 0;
    if (!ok || rename(tmp, q->cache_path) != 0) remove(tmp);
  }
  free(data);
}

/* ---------------------------------------------------------------- open / close */

static int open_device(trjitt_gpu_quote_t *q) {
  const char *no_vulkan = vk_load();
  if (no_vulkan) return fail(q, TRJITT_GPU_ERR_DEVICE, "%s", no_vulkan);
  VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3};
  VkInstanceCreateInfo ic = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app};
  VKT(vkCreateInstance(&ic, NULL, &q->instance));
  VkPhysicalDevice devs[16];
  uint32_t n = 16;
  VkResult er = vkEnumeratePhysicalDevices(q->instance, &n, devs);
  if (er != VK_SUCCESS && er != VK_INCOMPLETE) return fail(q, TRJITT_GPU_ERR_DEVICE, "no Vulkan devices (VkResult %d)", (int)er);
  /* 32-wide subgroups match the lane layout and are asked for where the device offers them; the
     shaders themselves only depend on 32-wide workgroups */
  int best = -1;
  for (uint32_t i = 0; i < n; i++) {
    VkPhysicalDeviceDriverProperties drv = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceSubgroupSizeControlProperties sz = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES, .pNext = &drv};
    VkPhysicalDeviceProperties2 p = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &sz};
    vkGetPhysicalDeviceProperties2(devs[i], &p);
    if (p.properties.apiVersion < VK_API_VERSION_1_3) continue;
    VkPhysicalDeviceVulkan13Features f13 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES};
    VkPhysicalDeviceFeatures2 f = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f13};
    vkGetPhysicalDeviceFeatures2(devs[i], &f);
    int ctrl = f13.subgroupSizeControl && (sz.requiredSubgroupSizeStages & VK_SHADER_STAGE_COMPUTE_BIT) &&
               sz.minSubgroupSize <= 32u && 32u <= sz.maxSubgroupSize;
    if (!f.features.shaderInt64) continue;
    int score = p.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU     ? 3
                : p.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU ? 2 : 1;
    if (score <= best) continue;
    best = score;
    q->gpu = devs[i];
    q->props = p.properties;
    q->sg_ctrl = ctrl;
    snprintf(q->device_name, sizeof(q->device_name), "%.120s (%.60s %.60s)", p.properties.deviceName, drv.driverName, drv.driverInfo);
  }
  if (best < 0) return fail(q, TRJITT_GPU_ERR_DEVICE, "no Vulkan 1.3 device with 64-bit shader integers");
  vkGetPhysicalDeviceMemoryProperties(q->gpu, &q->mem);

  VkQueueFamilyProperties qf[16];
  uint32_t nq = 16, fam = 0;
  vkGetPhysicalDeviceQueueFamilyProperties(q->gpu, &nq, qf);
  while (fam < nq && (!(qf[fam].queueFlags & VK_QUEUE_COMPUTE_BIT) || !qf[fam].timestampValidBits)) fam++;
  if (fam == nq) return fail(q, TRJITT_GPU_ERR_DEVICE, "no compute queue with timestamps");
  q->stamp_mask = qf[fam].timestampValidBits == 64 ? UINT64_MAX : (1ull << qf[fam].timestampValidBits) - 1ull;
  float prio = 1.0f;
  VkDeviceQueueCreateInfo qc = {.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = fam,
                                .queueCount = 1, .pQueuePriorities = &prio};
  VkPhysicalDeviceVulkan13Features f13 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .subgroupSizeControl = VK_TRUE};
  VkPhysicalDeviceFeatures feats = {.shaderInt64 = VK_TRUE};
  VkDeviceCreateInfo dc = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = q->sg_ctrl ? &f13 : NULL,
                           .queueCreateInfoCount = 1, .pQueueCreateInfos = &qc, .pEnabledFeatures = &feats};
  VKT(vkCreateDevice(q->gpu, &dc, NULL, &q->device));
  vkGetDeviceQueue(q->device, fam, 0, &q->queue);

  VkCommandPoolCreateInfo pi = {.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
                                .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = fam};
  VKT(vkCreateCommandPool(q->device, &pi, NULL, &q->pool));
  VkCommandBufferAllocateInfo ca = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = q->pool, .commandBufferCount = 1};
  VKT(vkAllocateCommandBuffers(q->device, &ca, &q->cmd));
  VKT(vkAllocateCommandBuffers(q->device, &ca, &q->spare.cmd));
  VkFenceCreateInfo fi = {.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
  VKT(vkCreateFence(q->device, &fi, NULL, &q->fence));
  VKT(vkCreateFence(q->device, &fi, NULL, &q->spare.fence));
  VkQueryPoolCreateInfo qi = {.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 3 + MAX_ROUNDS};
  VKT(vkCreateQueryPool(q->device, &qi, NULL, &q->queries));
  VKT(vkCreateQueryPool(q->device, &qi, NULL, &q->spare.queries));

  VkDescriptorSetLayoutBinding binds[3];
  for (uint32_t i = 0; i < 3; i++) {
    binds[i] = (VkDescriptorSetLayoutBinding){.binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                                              .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT};
  }
  VkDescriptorSetLayoutCreateInfo di = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = 3, .pBindings = binds};
  VKT(vkCreateDescriptorSetLayout(q->device, &di, NULL, &q->dsl));
  VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3 * MAX_ARENAS};
  VkDescriptorPoolCreateInfo dp = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = MAX_ARENAS, .poolSizeCount = 1, .pPoolSizes = &ps};
  VKT(vkCreateDescriptorPool(q->device, &dp, NULL, &q->dpool));
  VkDescriptorSetLayout dsls[MAX_ARENAS];
  for (uint32_t k = 0; k < MAX_ARENAS; k++) dsls[k] = q->dsl;
  VkDescriptorSetAllocateInfo da = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = q->dpool,
                                    .descriptorSetCount = MAX_ARENAS, .pSetLayouts = dsls};
  VKT(vkAllocateDescriptorSets(q->device, &da, q->dset));
  VkPushConstantRange pr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(aco_push_config_t)};
  VkPipelineLayoutCreateInfo pl = {.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1,
                                   .pSetLayouts = &q->dsl, .pushConstantRangeCount = 1, .pPushConstantRanges = &pr};
  VKT(vkCreatePipelineLayout(q->device, &pl, NULL, &q->layout));
  load_cache(q);
  return TRJITT_GPU_OK;
}

static uint32_t tmpl_alloc(trjitt_gpu_quote_t *q, uint64_t words);
static void plan_forget(trjitt_gpu_quote_t *q);

static int open_all(trjitt_gpu_quote_t *q) {
  TRY(open_device(q));
  TRY(build_all_fixed(q));
  uint64_t range = q->props.limits.maxStorageBufferRange & ~15u;
  if (q->o.program_bytes > range) q->o.program_bytes = range;
  if (q->o.template_bytes > range) q->o.template_bytes = range;
  TRY(upload_buf(q, &q->prog_buf, q->o.program_bytes));
  TRY(upload_buf(q, &q->tmpl_buf, q->o.template_bytes));
  q->tmpl_host = (uint32_t *)calloc(1, q->tmpl_buf.size); /* untouched pages cost nothing */
  if (!q->tmpl_host) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
  for (uint32_t k = 0; k < MAX_ARENAS; k++) {
    bind_buf(q, k, 0, &q->prog_buf);
    bind_buf(q, k, 1, &q->tmpl_buf);
  }
  /* Sysvars, then 16 program headers (a zero slot count marks a free one) */
  memset(q->prog_buf.map, 0, 68u * 16u);
  memcpy(q->prog_buf.map, q->o.clock, 40);
  memcpy(q->prog_buf.map + 40, q->o.rent, 24);
  q->prog_vecs = 68u;
  q->tmpl_words = 4u; /* word 0 means "none" in every table; words 0 and 1 locate the program-address memo */
  q->memo_tab = tmpl_alloc(q, MEMO_SLOTS);
  q->memo_at = tmpl_alloc(q, MEMO_ENTRY_WORDS);
  if (!q->memo_tab || !q->memo_at) return fail(q, TRJITT_GPU_ERR_CAPACITY, "template_bytes is too small");
  q->memo_end = q->memo_at + MEMO_ENTRY_WORDS;
  q->tmpl_host[0] = q->memo_tab;
  q->tmpl_host[1] = MEMO_SLOTS - 1u;
  q->tmpl_base = q->tmpl_words;
  q->rounds_hint = 8;
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_open(const trjitt_gpu_quote_options_t *opts, trjitt_gpu_quote_t **out) {
  if (!opts || !out) return TRJITT_GPU_ERR_ARGS;
  *out = NULL;
  trjitt_gpu_quote_t *q = (trjitt_gpu_quote_t *)calloc(1, sizeof(*q));
  if (!q) return TRJITT_GPU_ERR_NOMEM;
  trjitt_gpu_quote_options_t *o = &q->o;
  *o = *opts;
#define DEF(f, v) if (!o->f) o->f = (v)
  DEF(max_lanes, 16384u); DEF(call_levels, 1u); DEF(stack_bytes, 65536u); DEF(heap_bytes, 32768u);
  DEF(cow_lines, 32u); DEF(stage_insns, 2048u); DEF(max_stages, 48u); DEF(compile_threads, 4u);
  DEF(program_bytes, 256ull << 20); DEF(template_bytes, 512ull << 20); DEF(lane_bytes, 3584ull << 20);
#undef DEF
  snprintf(q->shader_dir, sizeof(q->shader_dir), "%s", o->shader_dir ? o->shader_dir : ".");
  snprintf(q->compiler, sizeof(q->compiler), "%s", o->glsl_compiler ? o->glsl_compiler : "glslangValidator");
  snprintf(q->cache_path, sizeof(q->cache_path), "%s", o->pipeline_cache ? o->pipeline_cache : "");
  snprintf(q->trace_path, sizeof(q->trace_path), "%s", o->trace_dump ? o->trace_dump : "");
  o->shader_dir = o->glsl_compiler = o->pipeline_cache = o->trace_dump = NULL;
  int rc;
  if (o->call_levels > 5u || o->stack_bytes > 262144u || o->stack_bytes < 8192u || (o->stack_bytes & 4095u) ||
      o->heap_bytes > 262144u || (o->heap_bytes & 1023u) || o->max_stages > ACO_MAX_STAGES - 4u || o->stage_insns > 8192u ||
      o->max_lanes > (1u << 20)) {
    rc = fail(q, TRJITT_GPU_ERR_ARGS, "an option is out of range");
  } else {
    o->max_lanes = (o->max_lanes + 31u) & ~31u;
    rc = open_all(q);
  }
  if (rc != TRJITT_GPU_OK) {
    memcpy(g_open_err, q->err, sizeof(g_open_err));
    trjitt_gpu_quote_close(q);
    return rc;
  }
  *out = q;
  return TRJITT_GPU_OK;
}

static void free_arena(trjitt_gpu_quote_t *q, arena_t *a) {
  for (uint32_t k = 0; k < MAX_ARENAS; k++) free_buf(q, &a->buf[k]);
  a->n_bufs = 0;
}

static void drop_stages(trjitt_gpu_quote_t *q) {
  for (uint32_t s = 1; s <= q->n_tier1; s++) {
    if (q->stage[s]) vkDestroyPipeline(q->device, q->stage[s], NULL);
    q->stage[s] = VK_NULL_HANDLE;
  }
  q->n_tier1 = 0;
}

void trjitt_gpu_quote_close(trjitt_gpu_quote_t *q) {
  if (!q) return;
  if (q->device) {
    vkDeviceWaitIdle(q->device);
    save_cache(q);
    drop_stages(q);
    for (int i = 0; i < N_FIXED; i++) if (q->fixed[i]) vkDestroyPipeline(q->device, q->fixed[i], NULL);
    if (q->profile_tier0) vkDestroyPipeline(q->device, q->profile_tier0, NULL);
    free_arena(q, &q->arena);
    free_buf(q, &q->prog_buf);
    free_buf(q, &q->tmpl_buf);
    free_buf(q, &q->up);
    free_buf(q, &q->down);
    free_buf(q, &q->spare.up);
    free_buf(q, &q->spare.down);
    if (q->cache) vkDestroyPipelineCache(q->device, q->cache, NULL);
    if (q->layout) vkDestroyPipelineLayout(q->device, q->layout, NULL);
    if (q->dpool) vkDestroyDescriptorPool(q->device, q->dpool, NULL);
    if (q->dsl) vkDestroyDescriptorSetLayout(q->device, q->dsl, NULL);
    if (q->queries) vkDestroyQueryPool(q->device, q->queries, NULL);
    if (q->fence) vkDestroyFence(q->device, q->fence, NULL);
    if (q->spare.queries) vkDestroyQueryPool(q->device, q->spare.queries, NULL);
    if (q->spare.fence) vkDestroyFence(q->device, q->spare.fence, NULL);
    if (q->pool) vkDestroyCommandPool(q->device, q->pool, NULL);
    vkDestroyDevice(q->device, NULL);
  }
  if (q->instance) vkDestroyInstance(q->instance, NULL);
  for (uint32_t i = 0; i < q->n_progs; i++) aco_jit_free_image(&q->progs[i].img);
  for (uint32_t i = 0; i < q->n_pats; i++) { free(q->pats[i].regions); free(q->pats[i].accts); }
  free(q->tmpl_host);
  free(q->pats);
  free(q->roots);
  free(q->rank);
  free(q->order);
  free(q->dedup);
  free(q->round_log);
  free(q);
}

const char *trjitt_gpu_quote_error(const trjitt_gpu_quote_t *q) { return q ? q->err : g_open_err; }
const char *trjitt_gpu_quote_device(const trjitt_gpu_quote_t *q) { return q ? q->device_name : ""; }

/* ---------------------------------------------------------------- programs */

static void sha256(const uint8_t *data, size_t len, uint8_t out[32]) {
  static const uint32_t K[64] = {
      0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,
      0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
      0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,
      0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
      0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,
      0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
  uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  for (size_t at = 0, blocks = (len + 72u) / 64u; at < blocks * 64u; at += 64u) {
    uint8_t b[64] = {0};
    size_t left = at < len ? len - at : 0u, n = left < 64u ? left : 64u;
    if (n) memcpy(b, data + at, n);
    if (at <= len && n < 64u) b[n] = 0x80;
    if (at + 64u == blocks * 64u) for (int i = 0; i < 8; i++) b[56 + i] = (uint8_t)(((uint64_t)len * 8u) >> (56 - 8 * i));
    uint32_t w[64], v[8];
    for (int i = 0; i < 16; i++) w[i] = (uint32_t)b[4 * i] << 24 | (uint32_t)b[4 * i + 1] << 16 | (uint32_t)b[4 * i + 2] << 8 | b[4 * i + 3];
    for (int i = 16; i < 64; i++) {
      w[i] = w[i - 16] + (ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ (w[i - 15] >> 3)) + w[i - 7] +
             (ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ (w[i - 2] >> 10));
    }
    memcpy(v, h, 32);
    for (int i = 0; i < 64; i++) {
      uint32_t a = v[7] + (ROR(v[4], 6) ^ ROR(v[4], 11) ^ ROR(v[4], 25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + K[i] + w[i];
      uint32_t c = (ROR(v[0], 2) ^ ROR(v[0], 13) ^ ROR(v[0], 22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
      memmove(v + 1, v, 28);
      v[4] += a;
      v[0] = a + c;
    }
    for (int i = 0; i < 8; i++) h[i] += v[i];
  }
#undef ROR
  for (int i = 0; i < 32; i++) out[i] = (uint8_t)(h[i / 4] >> (24 - 8 * (i & 3)));
}

/* The token programs whose transfers the CPI service may do itself: the exact mainnet builds the
   short cut was tested on, under their own addresses. Any other ELF, however similar, runs. */
static int token_program(const uint8_t *elf, size_t len, const uint8_t id[32]) {
  static const struct { int kind; uint8_t id[32], sha[32]; } k[] = {
      {TOKEN_SPL, /* TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA */
       {0x06,0xdd,0xf6,0xe1,0xd7,0x65,0xa1,0x93,0xd9,0xcb,0xe1,0x46,0xce,0xeb,0x79,0xac,0x1c,0xb4,0x85,0xed,0x5f,0x5b,0x37,0x91,0x3a,0x8c,0xf5,0x85,0x7e,0xff,0x00,0xa9},
       {0x81,0x90,0xd3,0xf7,0xce,0xb6,0xcb,0x7a,0x7a,0x8d,0x89,0x24,0xbf,0xf8,0x9f,0x9f,0x61,0x1e,0x15,0xce,0x1f,0x80,0x6f,0x2b,0x62,0x37,0xf3,0x31,0x1a,0x98,0xf6,0x97}},
      {TOKEN_2022, /* TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb */
       {0x06,0xdd,0xf6,0xe1,0xee,0x75,0x8f,0xde,0x18,0x42,0x5d,0xbc,0xe4,0x6c,0xcd,0xda,0xb6,0x1a,0xfc,0x4d,0x83,0xb9,0x0d,0x27,0xfe,0xbd,0xf9,0x28,0xd8,0xa1,0x8b,0xfc},
       {0x15,0xa2,0xe6,0x15,0xa4,0x2e,0x20,0xf3,0x17,0x14,0xbb,0xaa,0xee,0x43,0x00,0x2a,0xe6,0xf1,0xcd,0xa2,0xe8,0xd7,0x11,0x82,0x43,0x11,0x7a,0xb3,0xc1,0x34,0x2e,0x2d}}};
  uint8_t h[32];
  for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
    if (memcmp(id, k[i].id, 32)) continue;
    sha256(elf, len, h);
    return memcmp(h, k[i].sha, 32) == 0 ? k[i].kind : TOKEN_NONE;
  }
  return TOKEN_NONE;
}

int trjitt_gpu_quote_add_program(trjitt_gpu_quote_t *q, const uint8_t *elf, size_t elf_len,
                                 const uint8_t program_id[32], uint32_t *out_program) {
  if (!q || !elf || !program_id || !out_program) return TRJITT_GPU_ERR_ARGS;
  if (q->n_progs == MAX_PROGRAMS) return fail(q, TRJITT_GPU_ERR_CAPACITY, "at most %d programs", MAX_PROGRAMS);
  aco_program_image_t im;
  int rc = aco_jit_load_elf(elf, elf_len, program_id, &im);
  if (rc != ACO_JIT_SUCCESS) return fail(q, TRJITT_GPU_ERR_ELF, "the ELF loader rejected the program (%d)", rc);
  uint64_t need = (uint64_t)q->prog_vecs + im.slot_count + (im.ro_len + 15u) / 16u + 1u;
  if (need * 16u > q->prog_buf.size || im.slot_count > 0xfffffu) {
    aco_jit_free_image(&im);
    return fail(q, TRJITT_GPU_ERR_CAPACITY, "program_bytes is too small for this program");
  }
  uint32_t p = q->n_progs, insn = q->prog_vecs, ro = insn + im.slot_count;
  memcpy(q->prog_buf.map + (size_t)insn * 16u, im.decoded, (size_t)im.slot_count * 16u);
  if (im.ro_len) memcpy(q->prog_buf.map + (size_t)ro * 16u, im.ro_data, im.ro_len);
  uint32_t h[16] = {insn, im.slot_count, im.entry_pc, im.sbpf_version, ro * 4u, im.ro_len, im.text_vaddr, p};
  memcpy(h + 8, program_id, 32);
  memcpy(q->prog_buf.map + (4u + 4u * p) * 16u, h, sizeof(h));
  q->prog_vecs = (uint32_t)need;
  q->progs[p] = (program_t){.img = im, .insn_vec = insn, .token = q->o.no_inline_transfers ? TOKEN_NONE : token_program(elf, elf_len, program_id)};
  q->n_progs++;
  *out_program = p;
  return TRJITT_GPU_OK;
}

/* ---------------------------------------------------------------- templates */

static uint32_t *tw(trjitt_gpu_quote_t *q, uint32_t word) { return q->tmpl_host + word; }

/* Change words the device may already have */
static void poke(trjitt_gpu_quote_t *q, uint32_t word, const uint32_t *v, uint32_t n) {
  memcpy(tw(q, word), v, n * 4u);
  memcpy(q->tmpl_buf.map + (size_t)word * 4u, v, n * 4u);
}

static void flush_templates(trjitt_gpu_quote_t *q) {
  if (q->tmpl_flushed == q->tmpl_words) return;
  memcpy(q->tmpl_buf.map + (size_t)q->tmpl_flushed * 4u, q->tmpl_host + q->tmpl_flushed, (size_t)(q->tmpl_words - q->tmpl_flushed) * 4u);
  q->tmpl_flushed = q->tmpl_words;
}

/* `words` words at a uvec4 boundary; 0 when the arena is full */
static uint32_t tmpl_alloc(trjitt_gpu_quote_t *q, uint64_t words) {
  uint32_t at = (q->tmpl_words + 3u) & ~3u;
  if (((uint64_t)at + words) * 4u > q->tmpl_buf.size) return 0;
  q->tmpl_words = at + (uint32_t)words;
  return at;
}

/* Read-only account data is stored once however many templates map it. `phase` = first byte's
   position in its word. */
static uint32_t place_shared(trjitt_gpu_quote_t *q, const uint8_t *data, uint32_t len, uint32_t phase) {
  uint64_t h = 0xcbf29ce484222325ull ^ phase;
  uint32_t i8 = 0;
  for (; i8 + 8u <= len; i8 += 8u) { uint64_t v; memcpy(&v, data + i8, 8); h = (h ^ v) * 0x100000001b3ull; h ^= h >> 29; }
  for (; i8 < len; i8++) h = (h ^ data[i8]) * 0x100000001b3ull;
  for (uint32_t i = 0; i < q->n_dedup; i++) {
    if (q->dedup[i].hash == h && q->dedup[i].len == len &&
        memcmp((uint8_t *)tw(q, q->dedup[i].word) + phase, data, len) == 0) return q->dedup[i].word;
  }
  uint32_t w = tmpl_alloc(q, (phase + (uint64_t)len + 3u) / 4u + 16u);
  if (!w) return 0;
  memset(tw(q, w), 0, ((phase + (size_t)len + 3u) / 4u + 16u) * 4u);
  memcpy((uint8_t *)tw(q, w) + phase, data, len);
  if (q->n_dedup == q->cap_dedup) {
    uint32_t cap = q->cap_dedup ? 2u * q->cap_dedup : 64u;
    void *nd = realloc(q->dedup, cap * sizeof(*q->dedup));
    if (!nd) return w; /* placed, only not shared later */
    q->dedup = nd;
    q->cap_dedup = cap;
  }
  q->dedup[q->n_dedup].hash = h;
  q->dedup[q->n_dedup].word = w;
  q->dedup[q->n_dedup++].len = len;
  return w;
}

/* One account of an input region being serialized. Data comes from `data`, from an arena word
   (`shared_word`), or from the caller's lane at run time (`from_caller`). */
typedef struct {
  acct_t         a;
  uint64_t       lamports;
  const uint8_t *data;
  uint32_t       shared_word;
  int            from_caller;
} in_acct_t;

/* What emitting a pattern needs besides the pattern itself */
typedef struct {
  const in_acct_t *hidden;  /* n_hidden of them */
  uint64_t        cu;
  const uint32_t *runs;       /* callee layouts: (callee word, caller word, count | flags) */
  uint32_t        n_runs;
  const uint32_t *sig;
  uint32_t        n_sig;
  uint32_t        ix_word;    /* ZONE_PRIV word of the instruction data */
  uint32_t        sig_hash;   /* callee layouts: what the CPI service looks a signature up by */
} pattern_extra_t;

/* Assign ZONE_PRIV words, write the pattern into the arena and add it to q->pats */
static int emit_pattern(trjitt_gpu_quote_t *q, pattern_t *p, const pattern_extra_t *x, uint32_t *out_index) {
  uint32_t end = 0, priv = 0;
  for (uint32_t i = 0; i < p->n_regions; i++) {
    region_t *r = &p->regions[i];
    if ((uint64_t)r->off + r->len > 0xffffffc0u || (i && r->off < p->regions[i - 1].off + p->regions[i - 1].len)) {
      return fail(q, TRJITT_GPU_ERR_ARGS, "input regions must be ascending and disjoint");
    }
    if (r->len) end = r->off + r->len;
    if (r->kind == KIND_PRIV) {
      r->priv_word = priv;
      priv += ((r->off & 3u) + r->len + 3u) >> 2;
    }
  }
  for (uint32_t a = 0; a < p->n_accts; a++) {
    acct_t *c = &p->accts[a];
    if (c->first != a) { c->hdr_word = p->accts[c->first].hdr_word; c->snap_word = p->accts[c->first].snap_word; continue; }
    c->data_word = 0xffffffffu;
    for (uint32_t i = 0; i < p->n_regions; i++) {
      const region_t *r = &p->regions[i];
      if (c->v_off >= r->off && c->v_off < r->off + r->len) c->hdr_word = r->priv_word + (c->v_off - r->off) / 4u;
      if (c->len && c->v_off + 88u >= r->off && c->v_off + 88u < r->off + r->len) {
        if (r->kind == KIND_PRIV) c->data_word = r->priv_word + (c->v_off + 88u - r->off) / 4u;
      }
    }
    c->snap_word = priv;
    priv += 2u;
    for (uint32_t i = 0; i < p->n_regions; i++) {
      region_t *r = &p->regions[i];
      if (r->kind == KIND_PRIV && c->v_off >= r->off && c->v_off < r->off + r->len) r->header = ((a < 63u ? a : 63u) + 1u) << 8 | (c->v_off + 88u - r->off) << 16;
    }
  }
  /* Lane words no input region maps: the later calls copy these accounts from here */
  for (uint32_t h = 0; h < p->n_hidden; h++) {
    acct_t *c = &p->accts[p->n_accts + h];
    c->hdr_word = priv;
    priv += 22u;
    c->data_word = 0xffffffffu;
    if (c->len && c->writable) { c->data_word = priv; priv += (c->len + 3u) / 4u; }
    c->snap_word = priv;
    priv += 2u;
    if (c->len && !c->writable && !(c->shared_word = place_shared(q, x->hidden[h].data, c->len, 0u))) {
      return fail(q, TRJITT_GPU_ERR_CAPACITY, "template_bytes is too small");
    }
  }
  uint32_t chunks = (end + 63u) >> 6, dir_words = (chunks + 15u) / 16u * 4u + 4u;
  if (chunks >= 65536u || p->n_regions == 0 || p->n_regions > 254u) {
    return fail(q, TRJITT_GPU_ERR_CAPACITY, "an input region of %u bytes in %u ranges is not supported", end, p->n_regions);
  }
  for (uint32_t i = 0; i < p->n_regions; i++) {
    region_t *r = &p->regions[i];
    if (r->kind == KIND_PRIV || r->shared_word || !r->len) continue;
    r->shared_word = place_shared(q, r->data, r->len, r->off & 3u);
    if (!r->shared_word) return fail(q, TRJITT_GPU_ERR_CAPACITY, "template_bytes is too small");
  }
  /* Callee layouts map an account's arena copy too */
  for (uint32_t a = 0; a < p->n_accts; a++) {
    for (uint32_t i = 0; i < p->n_regions; i++) {
      const region_t *r = &p->regions[i];
      if (p->accts[a].first == a && r->kind == KIND_SHARED && r->off == p->accts[a].v_off + 88u) p->accts[a].shared_word = r->shared_word;
    }
  }
  uint32_t head = tmpl_alloc(q, 4u * ACO_PATTERN_VECS + 4u * p->n_regions + 4096u);
  uint32_t dir = tmpl_alloc(q, dir_words), img = tmpl_alloc(q, priv + 4u), tab = tmpl_alloc(q, 8u * p->n_accts + 4u);
  uint32_t kids = tmpl_alloc(q, CHILD_LIST), runs = tmpl_alloc(q, 3u * x->n_runs + 4u), sig = tmpl_alloc(q, x->n_sig + 5u);
  if (!head || !dir || !img || !tab || !kids || !runs || !sig) return fail(q, TRJITT_GPU_ERR_CAPACITY, "template_bytes is too small");
  memset(tw(q, head), 0, (4u * ACO_PATTERN_VECS + 4u * p->n_regions + 4096u) * 4u);
  memset(tw(q, kids), 0, CHILD_LIST * 4u);
  memset(tw(q, img), 0, (priv + 4u) * 4u);

  uint32_t seg = head + 4u * ACO_PATTERN_VECS, lut = seg + 4u * p->n_regions;
  uint8_t *db = (uint8_t *)tw(q, dir);
  for (uint32_t i = 0; i < p->n_regions; i++) {
    const region_t *r = &p->regions[i];
    uint32_t fl = (r->writable ? ACO_SEG_FLAG_WRITABLE : 0u) | (r->elsewhere ? ACO_SEG_FLAG_ELSEWHERE : 0u);
    if (r->kind == KIND_PRIV) fl |= ACO_SEG_FLAG_LANE_PRIV | r->priv_word;
    if (r->kind == KIND_COW) fl |= ACO_SEG_FLAG_COW_SLAB;
    uint32_t s[4] = {r->off, r->len, r->kind == KIND_PRIV ? r->header : r->shared_word, fl};
    memcpy(tw(q, seg + 4u * i), s, 16);
    if (r->kind == KIND_PRIV && r->data) memcpy((uint8_t *)tw(q, img + r->priv_word) + (r->off & 3u), r->data, r->len);
    if (!r->len) continue;
    /* The first two regions that overlap each 2 KiB page */
    for (uint32_t pg = r->off >> 11; pg <= (r->off + r->len - 1u) >> 11 && pg < 512u; pg++) {
      uint32_t *e = tw(q, lut + 8u * pg);
      if (e[1]) e += 4;
      if (e[1]) continue;
      e[0] = r->off;
      e[1] = r->len;
      e[2] = r->kind == KIND_PRIV ? r->priv_word : (0x80000000u | r->shared_word);
      e[3] = r->kind == KIND_PRIV ? r->writable | r->header : (r->kind == KIND_COW ? (0x80000000u | ((i + 1u) << 24)) : 0u);
    }
  }
  /* The region to start looking from for each 64-byte chunk */
  for (uint32_t c = 0, i = 0; c < (chunks + 15u) / 16u * 16u; c++) {
    while (i + 1u < p->n_regions && p->regions[i].off + p->regions[i].len <= c * 64u && p->regions[i + 1u].off < c * 64u + 64u) i++;
    db[c] = (uint8_t)i;
  }
  for (uint32_t a = 0; a < p->n_accts; a++) {
    const acct_t *c = &p->accts[a];
    int owned = memcmp(c->owner, q->progs[p->prog].img.program_id, 32) == 0;
    uint32_t e[8] = {c->v_off, c->hdr_word,
                     (c->signer ? 1u : 0u) | (c->writable ? 2u : 0u) | (c->executable ? 4u : 0u) | (owned ? 8u : 0u) |
                         (p->accts[c->first].len && p->accts[c->first].data_word == 0xffffffffu && !p->accts[c->first].shared_word ? 16u : 0u) |
                         (c->first << 8),
                     c->len, c->snap_word, 0, 0, 0};
    memcpy(e + 5, c->key, 12); /* what the CPI service searches by */
    memcpy(tw(q, tab + 8u * a), e, sizeof(e));
    if (c->first == a) memcpy(tw(q, img + c->snap_word), tw(q, img + c->hdr_word + 18u), 8);
  }
  for (uint32_t h = 0; h < p->n_hidden; h++) {
    const acct_t *c = &p->accts[p->n_accts + h];
    uint8_t *w = (uint8_t *)tw(q, img + c->hdr_word);
    memcpy(w + 8, c->key, 32);
    memcpy(w + 40, c->owner, 32);
    memcpy(w + 72, &x->hidden[h].lamports, 8);
    memcpy(tw(q, img + c->snap_word), &x->hidden[h].lamports, 8);
    if (c->data_word != 0xffffffffu) memcpy(tw(q, img + c->data_word), x->hidden[h].data, c->len);
  }
  if (x->n_runs) memcpy(tw(q, runs), x->runs, x->n_runs * 12u);
  tw(q, sig)[0] = x->sig_hash; /* the CPI service finds a signature by this, then compares it */
  if (x->n_sig) memcpy(tw(q, sig) + 1, x->sig, x->n_sig * 4u);
  uint32_t ph[4 * ACO_PATTERN_VECS] = {
      p->prog | (chunks << 16), p->n_regions, p->ix_off, 0,
      seg / 4u, dir, (uint32_t)x->cu, (uint32_t)(x->cu >> 32),
      img, priv, 0, p->heap_bytes,
      tab, p->n_accts, kids, CHILD_LIST,
      runs, x->n_runs, x->ix_word, sig + 1u, 0, 0, 0, 0};
  if (p->is_root) memset(ph + 16, 0xff, 16);
  ph[20] = p->transfer / 4u;
  p->img = img;
  memcpy(tw(q, head), ph, sizeof(ph));
  p->vec = head / 4u;
  p->child_list = kids;
  if (priv > q->max_priv_words) q->max_priv_words = priv;

  if (q->n_pats == q->cap_pats) {
    uint32_t cap = q->cap_pats ? 2u * q->cap_pats : 64u;
    pattern_t *np = (pattern_t *)realloc(q->pats, cap * sizeof(*np));
    if (!np) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
    q->pats = np;
    q->cap_pats = cap;
  }
  for (uint32_t i = 0; i < p->n_regions; i++) p->regions[i].data = NULL;
  *out_index = q->n_pats;
  q->pats[q->n_pats++] = *p;
  return TRJITT_GPU_OK;
}

/* Serialize accounts and instruction data in the aligned ABI, as regions:
     - headers (with the bytes around them) are lane state the program may write, since AccountInfo
       keeps borrow flags there;
     - data of a writable account is lane state, and stores to it are allowed when the program owns
       it; other data is read from the arena. */
static int serialize(trjitt_gpu_quote_t *q, pattern_t *p, in_acct_t *in, uint32_t n, const uint8_t *ix, uint32_t ix_len,
                     uint8_t **out_bytes) {
  const uint8_t *pid = q->progs[p->prog].img.program_id;
  size_t cap = 64u + ix_len + 32u;
  for (uint32_t i = 0; i < n; i++) cap += 104u + (in[i].a.writable && !in[i].shared_word ? in[i].a.len + 8u : 0u);
  uint8_t *b = (uint8_t *)calloc(1, cap), *w = b;
  region_t *r = (region_t *)calloc(2u * n + 2u, sizeof(*r));
  acct_t *accts = (acct_t *)calloc(n ? n : 1u, sizeof(*accts));
  if (!b || !r || !accts) { free(b); free(r); free(accts); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
  uint32_t nr = 0, off = 0;
  uint64_t v = n;
#define PUT(src, len_) do { memcpy(w, (src), (len_)); w += (len_); r[nr].len += (len_); off += (len_); } while (0)
  r[nr] = (region_t){.off = 0, .kind = KIND_PRIV, .writable = 1, .elsewhere = 1, .data = w};
  PUT(&v, 8);
  for (uint32_t i = 0; i < n; i++) {
    acct_t *a = &in[i].a;
    a->v_off = off;
    if (a->first != i) {
      a->v_off = in[a->first].a.v_off;
      v = a->first;
      PUT(&v, 8);
      accts[i] = *a;
      continue;
    }
    uint8_t h[88] = {0xff, a->signer, a->writable, a->executable};
    memcpy(h + 8, a->key, 32);
    memcpy(h + 40, a->owner, 32);
    memcpy(h + 72, &in[i].lamports, 8);
    v = a->len;
    memcpy(h + 80, &v, 8);
    PUT(h, 88);
    int own = a->writable && memcmp(a->owner, pid, 32) == 0;
    uint32_t span = (a->len + 7u) & ~7u;
    if (a->len && !(own && a->len <= 16384u)) {
      nr++;
      r[nr] = (region_t){.off = off, .len = a->len, .elsewhere = 1, .writable = (uint32_t)own, .data = in[i].data,
                         .shared_word = in[i].shared_word,
                         .kind = !a->writable && !in[i].from_caller ? KIND_SHARED : own && !in[i].from_caller ? KIND_COW : KIND_PRIV};
      if (r[nr].kind != KIND_PRIV) a->data_word = 0xffffffffu;
    } else if (a->len) {
      if (in[i].data) memcpy(w, in[i].data, a->len);
      w += a->len;
      r[nr].len += a->len;
    }
    nr++;
    off += span + 10240u;
    r[nr] = (region_t){.off = off, .kind = KIND_PRIV, .writable = 1, .elsewhere = 1, .data = w};
    v = UINT64_MAX; /* rent epoch */
    PUT(&v, 8);
    accts[i] = *a;
  }
  v = ix_len;
  PUT(&v, 8);
  p->ix_off = off;
  p->ix_len = ix_len;
  if (ix) memcpy(w, ix, ix_len);
  w += ix_len; r[nr].len += ix_len; off += ix_len;
  PUT(pid, 32);
#undef PUT
  p->regions = r;
  p->n_regions = nr + 1u;
  p->accts = accts;
  p->n_accts = n;
  *out_bytes = b;
  return TRJITT_GPU_OK;
}

static int push_root(trjitt_gpu_quote_t *q, uint32_t pat, uint32_t *out) {
  if (q->n_roots == q->cap_roots) {
    uint32_t cap = q->cap_roots ? 2u * q->cap_roots : 64u;
    uint32_t *nr = (uint32_t *)realloc(q->roots, cap * sizeof(*nr));
    if (!nr) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
    q->roots = nr;
    q->cap_roots = cap;
  }
  *out = q->n_roots;
  q->roots[q->n_roots++] = pat;
  return TRJITT_GPU_OK;
}

static void take_account(in_acct_t *in, const trjitt_gpu_account_t *s) {
  memcpy(in->a.key, s->key, 32);
  memcpy(in->a.owner, s->owner, 32);
  in->a.len = s->data_len;
  in->a.signer = s->is_signer != 0;
  in->a.writable = s->is_writable != 0;
  in->a.executable = s->executable != 0;
  in->lamports = s->lamports;
  in->data = s->data;
}

/* Index of `key` among a template's own accounts, then the hidden ones; UINT32_MAX when new */
static uint32_t find_account(const trjitt_gpu_template_t *t, const in_acct_t *hidden, uint32_t n_hidden, const uint8_t key[32]) {
  for (uint32_t i = 0; i < t->n_accounts; i++) if (memcmp(t->accounts[i].key, key, 32) == 0) return i;
  for (uint32_t h = 0; h < n_hidden; h++) if (memcmp(hidden[h].a.key, key, 32) == 0) return t->n_accounts + h;
  return UINT32_MAX;
}

/* The accounts only later calls use. A writable mention anywhere makes the account writable. */
static int collect_hidden(trjitt_gpu_quote_t *q, const trjitt_gpu_template_t *t, in_acct_t *hidden, uint32_t *n_hidden) {
  for (uint32_t c = 0; c < t->n_then; c++) {
    const trjitt_gpu_call_t *call = &t->then[c];
    if (call->program >= q->n_progs || call->data_len > 1024u || (call->data_len && !call->data) ||
        call->n_accounts > MAX_SIG - 3u || (call->n_accounts && !call->accounts)) {
      return fail(q, TRJITT_GPU_ERR_ARGS, "bad later call %u", c);
    }
    for (uint32_t j = 0; j < call->n_accounts; j++) {
      const trjitt_gpu_account_t *s = &call->accounts[j];
      uint32_t k = find_account(t, hidden, *n_hidden, s->key);
      if (k == UINT32_MAX) {
        if (*n_hidden == MAX_HIDDEN) return fail(q, TRJITT_GPU_ERR_CAPACITY, "more than %d accounts only later calls use", MAX_HIDDEN);
        k = t->n_accounts + *n_hidden;
        take_account(&hidden[(*n_hidden)++], s);
      }
      if (k >= t->n_accounts) hidden[k - t->n_accounts].a.writable |= s->is_writable != 0;
    }
  }
  return TRJITT_GPU_OK;
}

static int layout_for(trjitt_gpu_quote_t *q, uint32_t parent, const uint32_t *sig, const uint8_t *ix, uint32_t *out);

/* Lay out the later calls and link them behind pattern `root` */
static int chain_calls(trjitt_gpu_quote_t *q, uint32_t root, const trjitt_gpu_template_t *t, const in_acct_t *hidden, uint32_t n_hidden) {
  uint32_t prev = root;
  for (uint32_t c = 0; c < t->n_then; c++) {
    const trjitt_gpu_call_t *call = &t->then[c];
    uint32_t sig[MAX_SIG] = {call->program, call->data_len, call->n_accounts}, idx = 0;
    static const uint8_t none[1];
    for (uint32_t j = 0; j < call->n_accounts; j++) {
      const trjitt_gpu_account_t *s = &call->accounts[j];
      uint32_t k = find_account(t, hidden, n_hidden, s->key);
      if (k < t->n_accounts && s->is_writable && !q->pats[root].accts[k].writable) {
        return fail(q, TRJITT_GPU_ERR_ARGS, "later call %u writes an account its template has read-only", c);
      }
      sig[3 + j] = k | (s->is_signer ? 1u << 24 : 0u) | (s->is_writable ? 1u << 25 : 0u);
    }
    TRY(layout_for(q, root, sig, call->data_len ? call->data : none, &idx));
    poke(q, 4u * q->pats[prev].vec + 10u, &q->pats[idx].vec, 1);
    prev = idx;
  }
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_prepare_template(trjitt_gpu_quote_t *q, const trjitt_gpu_template_t *t, uint32_t *out_template) {
  if (!q || !t || !out_template) return TRJITT_GPU_ERR_ARGS;
  uint32_t heap = t->heap_bytes ? t->heap_bytes : 32768u;
  if (t->program >= q->n_progs || (!t->regions && t->n_accounts && !t->accounts) || (t->data_len && !t->data && !t->regions) ||
      t->n_accounts > 255u || t->compute_units > (uint64_t)INT64_MAX ||
      (t->n_then && (!t->then || t->regions || q->o.call_levels < 2u))) {
    return fail(q, TRJITT_GPU_ERR_ARGS, "bad template");
  }
  pattern_t p = {.prog = t->program, .heap_bytes = heap, .is_root = 1};
  pattern_extra_t x = {.cu = t->compute_units};
  uint8_t *bytes = NULL;
  int rc;
  uint32_t idx = 0;
  if (t->regions) {
    p.n_regions = t->n_regions;
    p.regions = (region_t *)calloc(t->n_regions ? t->n_regions : 1u, sizeof(region_t));
    if (!p.regions) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
    for (uint32_t i = 0; i < t->n_regions; i++) {
      const trjitt_gpu_region_t *s = &t->regions[i];
      int kind = s->writable ? (s->len > 16384u && !(s->offset & 3u) ? KIND_COW : KIND_PRIV) : (s->len <= 256u ? KIND_PRIV : KIND_SHARED);
      p.regions[i] = (region_t){.off = s->offset, .len = s->len, .data = s->data, .kind = (uint32_t)kind, .writable = s->writable ? 1u : 0u};
    }
    p.ix_off = t->data_offset;
    p.ix_len = 0;
    for (uint32_t i = 0; i < t->n_regions; i++) {
      const trjitt_gpu_region_t *s = &t->regions[i];
      if (t->data_offset >= s->offset && t->data_offset - s->offset < s->len) {
        uint32_t at = t->data_offset - s->offset;
        memcpy(&p.tag, s->data + at, s->len - at < 8u ? s->len - at : 8u);
      }
    }
    rc = emit_pattern(q, &p, &x, &idx);
  } else {
    in_acct_t *in = (in_acct_t *)calloc(t->n_accounts ? t->n_accounts : 1u, sizeof(*in));
    if (!in) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
    for (uint32_t i = 0; i < t->n_accounts; i++) {
      const trjitt_gpu_account_t *s = &t->accounts[i];
      acct_t *a = &in[i].a;
      take_account(&in[i], s);
      a->first = i;
      for (uint32_t j = 0; j < i; j++) {
        if (memcmp(in[j].a.key, a->key, 32) == 0) { a->first = in[j].a.first; break; }
      }
      if (a->first != i) { /* an account has the union of the privileges it is named with */
        in[a->first].a.signer |= a->signer;
        in[a->first].a.writable |= a->writable;
      }
    }
    if (t->data_len) memcpy(&p.tag, t->data, t->data_len < 8u ? t->data_len : 8u);
    in_acct_t *hidden = t->n_then ? (in_acct_t *)calloc(MAX_HIDDEN, sizeof(*hidden)) : NULL;
    uint32_t n_hidden = 0;
    rc = t->n_then && !hidden ? fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory") : collect_hidden(q, t, hidden, &n_hidden);
    if (rc == TRJITT_GPU_OK) rc = serialize(q, &p, in, t->n_accounts, t->data, t->data_len, &bytes);
    free(in);
    if (rc == TRJITT_GPU_OK && n_hidden) {
      acct_t *all = (acct_t *)realloc(p.accts, (t->n_accounts + n_hidden) * sizeof(*all));
      if (all) p.accts = all; else rc = fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
      for (uint32_t h = 0; all && h < n_hidden; h++) all[t->n_accounts + h] = hidden[h].a;
      p.n_hidden = n_hidden;
      x.hidden = hidden;
    }
    if (rc == TRJITT_GPU_OK) rc = emit_pattern(q, &p, &x, &idx);
    if (rc == TRJITT_GPU_OK) {
      p.regions = NULL; /* the context's from here on */
      p.accts = NULL;
      rc = chain_calls(q, idx, t, hidden, n_hidden);
    }
    free(hidden);
  }
  free(bytes);
  if (rc != TRJITT_GPU_OK) { free(p.regions); free(p.accts); return rc; }
  return push_root(q, idx, out_template);
}

int trjitt_gpu_quote_new_slot(trjitt_gpu_quote_t *q, const uint8_t clock[40], const uint8_t rent[24]) {
  if (!q || !clock || !rent) return TRJITT_GPU_ERR_ARGS;
  memcpy(q->prog_buf.map, clock, 40);
  memcpy(q->prog_buf.map + 40, rent, 24);
  for (uint32_t i = 0; i < q->n_pats; i++) { free(q->pats[i].regions); free(q->pats[i].accts); }
  q->n_pats = q->n_roots = q->n_ranked = q->n_dedup = 0;
  q->tmpl_words = q->tmpl_base;
  if (q->tmpl_flushed > q->tmpl_base) q->tmpl_flushed = q->tmpl_base; /* what precedes it may not be uploaded yet */
  q->last_lanes = 0;
  plan_forget(q);
  return TRJITT_GPU_OK;
}

/* Conditions of an in-place transfer: caller words, and the bits of them that have to be as given */
typedef struct { uint32_t n, k[80][4]; } conds_t;
static void need(conds_t *c, uint32_t word, uint32_t mask, uint32_t value) {
  for (uint32_t i = 0; i < c->n; i++) if (c->k[i][0] == word) { c->k[i][1] |= mask; c->k[i][2] |= value & mask; return; }
  uint32_t v[4] = {word, mask, value & mask, 0};
  memcpy(c->k[c->n++], v, 16);
}
static void need_bytes(conds_t *c, uint32_t word, uint32_t at, const uint8_t *v, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) need(c, word + (at + i) / 4u, 255u << (8u * ((at + i) & 3u)), (uint32_t)v[i] << (8u * ((at + i) & 3u)));
}

/* Whether a call `sig` into a token program can only be a plain transfer once its instruction data and
   the caller's lane pass the conditions written here; if so, its description for tokenTransfer() in
   aco_cpi.glsl, else 0. What decides it: the program is one of the two known builds; source, mint and
   destination belong to it; source and destination are different writable accounts; the authority
   signs, is not a multisig, and is the source's owner or the mint's permanent delegate; the mint is
   read-only here, so that its contents are known; and no extension has a say in this transfer other
   than the fee: a pausable mint is not paused, a hook entry names no program. Conditions keep the
   token accounts as they have to be: initialized, not frozen, of this mint, with the owner they have
   in the template, without a delegate, extensions as in the template. */
static uint32_t token_transfer(trjitt_gpu_quote_t *q, const pattern_t *parent, const uint32_t *sig) {
  const int kind = q->progs[sig[0]].token;
  const uint32_t n = sig[2], checked = sig[1] == 10u;
  if (kind == TOKEN_NONE || !parent->is_root || !(checked ? n == 4u : sig[1] == 9u && n == 3u && kind == TOKEN_SPL)) return 0;
  const uint32_t SIGNER = 1u << 24, WRITABLE = 1u << 25, m_src = sig[3], m_dst = sig[3u + n - 2u], m_auth = sig[3u + n - 1u];
  for (uint32_t i = 0; i < n; i++) if ((sig[3 + i] & 0xffffffu) >= parent->n_accts) return 0;
  const acct_t *src = &parent->accts[m_src & 0xffffffu], *dst = &parent->accts[m_dst & 0xffffffu], *auth = &parent->accts[m_auth & 0xffffffu];
  const uint8_t *pid = q->progs[sig[0]].img.program_id;
  if (src == dst || !(m_src & WRITABLE) || !(m_dst & WRITABLE) || !(m_auth & SIGNER) || auth->len == 355u ||
      src->data_word == 0xffffffffu || dst->data_word == 0xffffffffu || memcmp(src->owner, pid, 32) || memcmp(dst->owner, pid, 32)) return 0;
  int by_delegate = 0; /* the authority is the mint's permanent delegate */
  const uint8_t *sd = (const uint8_t *)tw(q, parent->img + src->data_word), *dd = (const uint8_t *)tw(q, parent->img + dst->data_word);
  uint32_t t[20] = {0, 0, src->data_word + 16u, dst->data_word + 16u,
                    src->hdr_word + 18u, src->snap_word, dst->hdr_word + 18u, dst->snap_word};
  if (src->len < 165u || dst->len < 165u || memcmp(sd, dd, 32)) return 0;
  t[16] = 3u; t[17] = 255u;
  int fee = 0;
  if (checked) {
    const acct_t *mint = &parent->accts[sig[4] & 0xffffffu];
    if (mint == src || mint == dst || mint->writable || !mint->shared_word || memcmp(mint->owner, pid, 32) || memcmp(mint->key, sd, 32) || mint->len < 82u) return 0;
    const uint8_t *m = (const uint8_t *)tw(q, mint->shared_word); /* account data starts on a word */
    if (m[45] != 1u) return 0;
    t[16] = 12u | (uint32_t)m[44] << 8;
    t[17] = 0xffffu;
    if (mint->len != 82u) {
      if (kind != TOKEN_2022 || mint->len < 170u || m[165] != 1u) return 0;
      for (uint32_t at = 166; at + 4u <= mint->len;) {
        uint32_t type = m[at] | (uint32_t)m[at + 1] << 8, len = m[at + 2] | (uint32_t)m[at + 3] << 8;
        if (type == 0u) break;
        if (at + 4u + len > mint->len) return 0;
        if (type == 1u && len == 108u && !fee) { /* TransferFeeConfig: what is in force this epoch */
          uint64_t epoch, from, most;
          uint16_t bps;
          memcpy(&epoch, q->prog_buf.map + 16, 8);
          memcpy(&from, m + at + 4u + 90u, 8);
          const uint8_t *f = m + at + 4u + (epoch >= from ? 90u : 72u);
          memcpy(&most, f + 8, 8);
          memcpy(&bps, f + 16, 2);
          if (bps > 10000u) return 0;
          fee = bps != 0u;
          t[9] = bps;
          memcpy(t + 10, &most, 8);
        } else if (type == 12u && len == 32u) { /* PermanentDelegate: may sign for any source */
          by_delegate = memcmp(m + at + 4u, auth->key, 32) == 0;
        } else if (type == 14u && len == 64u) { /* TransferHook: authority, program; without a program nothing is called */
          for (uint32_t i = 32; i < 64u; i++) if (m[at + 4u + i]) return 0;
        } else if (type == 26u && len == 33u) { /* Pausable: authority, paused */
          if (m[at + 4u + 32u]) return 0;
        } else {
          /* Never looked at by a transfer: MintCloseAuthority, ConfidentialTransferMint (its accounts are
             what matters), DefaultAccountState, InterestBearingConfig, MetadataPointer, TokenMetadata,
             GroupPointer, TokenGroup, GroupMemberPointer, TokenGroupMember, ScaledUiAmount */
          static const uint8_t idle[] = {3, 4, 6, 10, 18, 19, 20, 21, 22, 23, 25};
          int known = 0;
          for (uint32_t i = 0; i < sizeof(idle); i++) known |= type == idle[i];
          if (!known) return 0;
        }
        at += 4u + len;
      }
    }
  }
  conds_t c = {0};
  static const uint8_t zero4[4], one = 1;
  uint32_t native[2];
  for (int k = 0; k < 2; k++) {
    const acct_t *a = k ? dst : src;
    const uint8_t *d = k ? dd : sd;
    uint32_t w = a->data_word, held = 0;
    memcpy(&native[k], d + 109, 4);
    if (native[k] > 1u) return 0;
    need_bytes(&c, w, 0, sd, 32);
    need_bytes(&c, w, 108, &one, 1);
    need_bytes(&c, w, 109, d + 109, 4);
    if (!k) {
      if (!by_delegate && memcmp(d + 32, auth->key, 32)) return 0;
      need_bytes(&c, w, 32, d + 32, 32);
      need_bytes(&c, w, 72, zero4, 4);
    }
    if (a->len != 165u) {
      if (kind != TOKEN_2022 || a->len < 170u || a->len > 220u || d[165] != 2u) return 0;
      for (uint32_t at = 166; at + 4u <= a->len;) {
        uint32_t type = d[at] | (uint32_t)d[at + 1] << 8, len = d[at + 2] | (uint32_t)d[at + 3] << 8;
        if (type == 0u) break;
        /* ImmutableOwner and PausableAccount are marks without a value, TransferHookAccount is a flag that is
           set only while a hook runs, TransferFeeAmount is a balance */
        int fine = ((type == 7u || type == 27u) && len == 0u) || (type == 15u && len == 1u && at + 4u < a->len && !d[at + 4u]) ||
                   (type == 2u && len == 8u && !held);
        if (at + 4u + len > a->len || !fine) return 0;
        if (type == 2u) held = at + 4u;
        at += 4u + len;
      }
      for (uint32_t b = 165; b < a->len; b++) if (!held || b < held || b >= held + 8u) need_bytes(&c, w, b, d + b, 1);
    }
    if (fee && (!held || (held & 3u) == 0u)) return 0; /* the program fails without it */
    if (k) t[8] = w * 4u + held;
  }
  if (native[0] != native[1]) return 0;
  t[0] = (fee ? 1u : 0u) | (native[0] ? 2u : 0u);
  t[1] = c.n;
  uint32_t at = tmpl_alloc(q, 20u + 4u * c.n);
  if (!at) return 0;
  memcpy(tw(q, at), t, sizeof(t));
  memcpy(tw(q, at + 20u), c.k, c.n * 16u);
  return at;
}

/* ---------------------------------------------------------------- calls that only announce something */

/* Anchor's emit_cpi! ends an instruction with a call into its own program that checks who signed and
   returns: the event is the instruction data itself. This runs such a call here once, with every byte
   that can differ between lanes marked: instruction data behind the 8-byte tag, lamports, account data
   from the caller. If it returns 0 and no branch, address, length or call target on the way depended
   on a marked byte, and nothing was written outside its own stack, heap and the serializer's scratch
   word of an account, then every call with this layout and tag does exactly the same and costs the
   same. Whatever this does not know (most syscalls, faults, other sBPF versions) is a no. */
static const uint32_t *memo_find(trjitt_gpu_quote_t *q, const uint32_t *key, uint32_t kw);
typedef struct {
  uint8_t *b, *mark;
  uint64_t base;
  uint32_t len;
} span_t;
typedef struct {
  span_t   s[4];            /* program, stack, heap, input */
  trjitt_gpu_quote_t *q;
  const pattern_t *p;
  int      ask_later;       /* it derives an address the memo does not have yet */
  uint64_t r[11];
  uint8_t  m[11];
} dry_t;
enum { DRY_STEPS = 20000, DRY_STACK = 64 * 4096 };
static const uint8_t k_event_tag[8] = {0xe4, 0x45, 0xa5, 0x2e, 0x51, 0xcb, 0x9a, 0x1d};

static int dry_find(const dry_t *d, uint64_t a, uint64_t n, int write, const span_t **s, uint32_t *at) {
  for (int k = 0; k < 4; k++) {
    if (a < d->s[k].base || a - d->s[k].base > d->s[k].len || n > d->s[k].len - (a - d->s[k].base)) continue;
    *s = &d->s[k];
    *at = (uint32_t)(a - d->s[k].base);
    if (write && k == 0) return 0;
    if (k == 3 && n) {
      /* inside one mapped range; stores only to the four bytes an account header has to spare */
      int in = 0;
      for (uint32_t i = 0; i < d->p->n_regions && !in; i++) in = *at >= d->p->regions[i].off && *at + n <= (uint64_t)d->p->regions[i].off + d->p->regions[i].len;
      if (in && write) {
        in = 0;
        for (uint32_t i = 0; i < d->p->n_accts && !in; i++) in = *at >= d->p->accts[i].v_off + 4u && *at + n <= d->p->accts[i].v_off + 8u;
      }
      return in;
    }
    return 1;
  }
  return 0;
}

static int dry_syscall(dry_t *d, uint32_t id, uint64_t *cost) {
  const uint64_t *r = d->r;
  const span_t *x, *y, *z;
  uint32_t a, b, c;
  if (id == ACO_SYS_MEMCPY || id == ACO_SYS_MEMSET || id == ACO_SYS_MEMCMP) {
    if (d->m[1] || d->m[2] || d->m[3] || r[3] > 4096u) return 0;
    uint32_t n = (uint32_t)r[3];
    *cost += n / 250u > 10u ? n / 250u : 10u;
    if (id == ACO_SYS_MEMSET) {
      if (!dry_find(d, r[1], n, 1, &x, &a)) return 0;
      memset(x->b + a, (int)(r[2] & 255u), n);
      memset(x->mark + a, 0, n);
    } else if (id == ACO_SYS_MEMCPY) {
      if (!dry_find(d, r[1], n, 1, &x, &a) || !dry_find(d, r[2], n, 0, &y, &b) || (r[1] < r[2] + n && r[2] < r[1] + n)) return 0;
      memcpy(x->b + a, y->b + b, n);
      memcpy(x->mark + a, y->mark + b, n);
    } else {
      if (d->m[4] || !dry_find(d, r[1], n, 0, &x, &a) || !dry_find(d, r[2], n, 0, &y, &b) || !dry_find(d, r[4], 4, 1, &z, &c)) return 0;
      uint8_t any = 0;
      int32_t diff = 0;
      for (uint32_t i = 0; i < n; i++) {
        any |= x->mark[a + i] | y->mark[b + i];
        if (!diff) diff = (int32_t)x->b[a + i] - (int32_t)y->b[b + i];
      }
      memcpy(z->b + c, &diff, 4);
      memset(z->mark + c, any, 4);
    }
  } else if (id == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS) {
    /* From the program-address memo, under the key pdaKey() in aco_runtime.glsl builds */
    uint32_t key[ACO_MEMO_RECORD_WORDS] = {0}, kw = 13;
    if (d->m[1] || d->m[2] || d->m[3] || d->m[4] || d->m[5] || r[2] > 15u || !dry_find(d, r[1], r[2] * 16u, 0, &x, &a) ||
        !dry_find(d, r[3], 32, 0, &y, &b)) return 0;
    for (uint32_t i = 0; i < 32u; i++) if (y->mark[b + i]) return 0;
    memcpy(key + 5, y->b + b, 32);
    for (uint32_t i = 0; i < (uint32_t)r[2]; i++) {
      uint64_t v[2];
      memcpy(v, x->b + a + 16u * i, 16);
      for (uint32_t j = 0; j < 16u; j++) if (x->mark[a + 16u * i + j]) return 0;
      if (v[1] > 32u || !dry_find(d, v[0], v[1], 0, &z, &c)) return 0;
      for (uint32_t j = 0; j < (uint32_t)v[1]; j++) if (z->mark[c + j]) return 0;
      ((uint8_t *)(key + 1))[i] = (uint8_t)v[1];
      memcpy(key + kw, z->b + c, v[1]);
      kw += (((uint32_t)v[1] + 7u) >> 3) * 2u;
    }
    key[0] = 1u | (uint32_t)r[2] << 8 | kw << 16;
    const uint32_t *e = memo_find(d->q, key, kw);
    if (!e) { d->ask_later = 1; return 0; }
    uint8_t bump = (uint8_t)e[1u + kw + 8u];
    if (!dry_find(d, r[4], 32, 1, &x, &a) || !dry_find(d, r[5], 1, 1, &y, &b)) return 0;
    memcpy(x->b + a, e + 1u + kw, 32);
    memset(x->mark + a, 0, 32);
    y->b[b] = bump;
    y->mark[b] = 0;
    *cost += 1500u * (256u - bump);
  } else if (id == ACO_SYS_LOG) {
    if (d->m[1] || d->m[2] || r[2] > 4096u || !dry_find(d, r[1], r[2], 0, &x, &a)) return 0;
    *cost += r[2] > 100u ? r[2] : 100u;
  } else {
    return 0;
  }
  d->r[0] = 0;
  d->m[0] = 0;
  return 1;
}

/* Units of the call when it is as described above, else 0 */
static uint64_t dry_run(dry_t *d, const aco_program_image_t *im) {
  struct { uint64_t r[4]; uint8_t m[4]; uint32_t pc; } fr[64];
  uint32_t pc = im->entry_pc, depth = 0;
  uint64_t cost = 0;
  d->r[1] = 0x400000000ull;
  d->r[2] = 0x400000000ull + d->p->ix_off;
  d->r[10] = 0x200000000ull + 4096u;
  for (uint32_t step = 0; step < DRY_STEPS && pc < im->slot_count; step++) {
    aco_sbpf_slot_t s = im->text[pc];
    uint32_t op = s.op, cls = op & 7u, k = op >> 4, dr = s.regs & 15u, sr = s.regs >> 4;
    uint64_t imm = (uint64_t)(int64_t)s.imm;
    cost++;
    if (op == 0x18u) {
      if (pc + 1u >= im->slot_count || dr > 9u) return 0;
      d->r[dr] = (uint32_t)s.imm | (uint64_t)(uint32_t)im->text[pc + 1u].imm << 32;
      d->m[dr] = 0;
      pc += 2u;
      continue;
    }
    pc++;
    if (op == 0x95u) {
      if (!depth) return d->r[0] == 0 && !d->m[0] ? cost : 0;
      depth--;
      memcpy(d->r + 6, fr[depth].r, 32);
      memcpy(d->m + 6, fr[depth].m, 4);
      d->r[10] -= 4096u;
      pc = fr[depth].pc;
    } else if (op == 0x85u && s.regs == 0xf0) {
      if (!dry_syscall(d, aco_jit_syscall_id((uint32_t)s.imm), &cost)) return 0;
    } else if (op == 0x85u || op == 0x8du) {
      uint64_t to = (uint64_t)((int64_t)pc + s.imm);
      if (op == 0x8du) {
        uint32_t reg = (uint32_t)s.imm & 15u;
        if (reg > 10u || d->m[reg]) return 0;
        to = d->r[reg] - 0x100000000ull - im->text_vaddr;
        if (to & 7u) return 0;
        to >>= 3;
      }
      if (to >= im->slot_count || depth >= 62u) return 0;
      memcpy(fr[depth].r, d->r + 6, 32);
      memcpy(fr[depth].m, d->m + 6, 4);
      fr[depth++].pc = pc;
      d->r[10] += 4096u;
      pc = (uint32_t)to;
    } else if (cls >= 1u && cls <= 3u) {
      static const uint8_t size[4] = {4, 2, 1, 8};
      uint32_t n = size[(op >> 3) & 3u], base = cls == 1u ? sr : dr, at;
      const span_t *x;
      if ((op & 0xe0u) != 0x60u || base > 10u || dr > 10u || sr > 10u || d->m[base]) return 0;
      if (!dry_find(d, d->r[base] + (uint64_t)(int64_t)s.off, n, cls != 1u, &x, &at)) return 0;
      if (cls == 1u) {
        uint64_t v = 0;
        uint8_t any = 0;
        if (dr > 9u) return 0;
        memcpy(&v, x->b + at, n);
        for (uint32_t i = 0; i < n; i++) any |= x->mark[at + i];
        d->r[dr] = v;
        d->m[dr] = any;
      } else {
        uint64_t v = cls == 3u ? d->r[sr] : imm;
        memcpy(x->b + at, &v, n);
        memset(x->mark + at, cls == 3u ? d->m[sr] : 0, n);
      }
    } else if (cls == 5u) {
      int rr = (op & 8u) != 0, take;
      if (dr > 10u || (rr && sr > 10u)) return 0;
      if (k && (d->m[dr] || (rr && d->m[sr]))) return 0;
      uint64_t a = d->r[dr], b = rr ? d->r[sr] : imm;
      int64_t sa = (int64_t)a, sb = (int64_t)b;
      switch (k) {
        case 0:  take = 1; break;
        case 1:  take = a == b; break;
        case 2:  take = a > b; break;
        case 3:  take = a >= b; break;
        case 4:  take = (a & b) != 0; break;
        case 5:  take = a != b; break;
        case 6:  take = sa > sb; break;
        case 7:  take = sa >= sb; break;
        case 10: take = a < b; break;
        case 11: take = a <= b; break;
        case 12: take = sa < sb; break;
        case 13: take = sa <= sb; break;
        default: return 0;
      }
      if (take) {
        int64_t to = (int64_t)pc + s.off;
        if (to < 0) return 0;
        pc = (uint32_t)to;
      }
    } else if (cls == 7u || cls == 4u) {
      int rr = (op & 8u) != 0;
      if (dr > 9u || (rr && sr > 10u) || k == 13u) return 0; /* byte swaps do not occur on these paths */
      uint64_t a = d->r[dr], b = rr ? d->r[sr] : imm, v;
      uint8_t any = (k == 11u ? 0u : d->m[dr]) | (rr ? d->m[sr] : 0u);
      if (cls == 4u) { a = (uint32_t)a; b = (uint32_t)b; }
      uint32_t sh = (uint32_t)b & (cls == 4u ? 31u : 63u);
      switch (k) {
        case 0:  v = a + b; break;
        case 1:  v = a - b; break;
        case 2:  v = a * b; break;
        case 3:  if (!b || d->m[dr] || (rr && d->m[sr])) return 0; v = a / b; break;
        case 4:  v = a | b; break;
        case 5:  v = a & b; break;
        case 6:  v = a << sh; break;
        case 7:  v = a >> sh; break;
        case 8:  v = 0 - a; break;
        case 9:  if (!b || d->m[dr] || (rr && d->m[sr])) return 0; v = a % b; break;
        case 10: v = a ^ b; break;
        case 11: v = b; break;
        case 12: v = cls == 4u ? (uint64_t)(int64_t)((int32_t)(uint32_t)a >> sh) : (uint64_t)((int64_t)a >> sh); break;
        default: return 0;
      }
      if (cls == 4u) v = k <= 2u ? (uint64_t)(int64_t)(int32_t)(uint32_t)v : (uint32_t)v; /* v0 sign-extends add, sub, mul */
      d->r[dr] = v;
      d->m[dr] = any;
    } else {
      return 0;
    }
  }
  return 0;
}

/* Description of callee layout `p` for tokenTransfer() in aco_cpi.glsl when it is a call as above, else 0 */
static uint32_t event_call(trjitt_gpu_quote_t *q, pattern_t *p) {
  const aco_program_image_t *im = &q->progs[p->prog].img;
  p->event_open = 0;
  const region_t *last = &p->regions[p->n_regions - 1u];
  uint32_t len[4] = {im->ro_len, DRY_STACK, p->heap_bytes, last->off + last->len}, at = 0;
  dry_t d = {.q = q, .p = p};
  uint8_t *mem = NULL;
  size_t total = 0;
  for (int k = 0; k < 4; k++) total += (k ? 2u : 1u) * (size_t)len[k];
  if (len[3] > (16u << 20) || !(mem = (uint8_t *)calloc(1, total))) return 0;
  uint8_t *w = mem;
  for (int k = 0; k < 4; k++) {
    d.s[k] = (span_t){.b = k ? w : im->ro_data /* never written: dry_find */, .mark = k ? w + len[k] : w, .base = (uint64_t)(k + 1) << 32, .len = len[k]};
    w += (k ? 2u : 1u) * (size_t)len[k];
  }
  for (uint32_t i = 0; i < p->n_regions; i++) {
    const region_t *r = &p->regions[i];
    if (!r->len) continue;
    if (r->kind == KIND_COW) { free(mem); return 0; }
    memcpy(d.s[3].b + r->off, (uint8_t *)tw(q, r->kind == KIND_PRIV ? p->img + r->priv_word : r->shared_word) + (r->off & 3u), r->len);
  }
  for (uint32_t i = 0; i < p->n_accts; i++) {
    const acct_t *c = &p->accts[i];
    if (c->first != i) continue;
    memset(d.s[3].mark + c->v_off + 72u, 1, 8);
    if (c->len && !c->shared_word) memset(d.s[3].mark + c->v_off + 88u, 1, c->len);
  }
  memcpy(d.s[3].b + p->ix_off, k_event_tag, 8);
  memset(d.s[3].mark + p->ix_off + 8u, 1, p->ix_len - 8u);
  uint64_t cost = dry_run(&d, im);
  free(mem);
  p->event_open = d.ask_later;
  if (!cost || cost > 1000000u || !(at = tmpl_alloc(q, 20u))) return 0;
  uint32_t t[20] = {4u};
  t[18] = (uint32_t)cost; /* what the device has to find too */
  memcpy(tw(q, at), t, sizeof(t));
  return at;
}

static void try_event(trjitt_gpu_quote_t *q, pattern_t *p) {
  uint32_t vec = (p->transfer = event_call(q, p)) / 4u;
  if (vec) poke(q, 4u * p->vec + 20u, &vec, 1);
}

/* The input layout of a call `sig` (program, data length, metas) on accounts of pattern `parent`: a
   CPI, or with its instruction data given, a later top-level call */
static int layout_for(trjitt_gpu_quote_t *q, uint32_t parent, const uint32_t *sig, const uint8_t *ix, uint32_t *out) {
  uint32_t prog = sig[0], len = sig[1], n = sig[2];
  if (prog >= q->n_progs || len > 1024u || n > MAX_SIG - 3u) return fail(q, TRJITT_GPU_ERR_STUCK, "malformed layout request");
  in_acct_t in[MAX_SIG];
  memset(in, 0, sizeof(in));
  const acct_t *pa = q->pats[parent].accts;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t k = sig[3 + i] & 0xffffffu;
    if (k >= q->pats[parent].n_accts + (ix ? q->pats[parent].n_hidden : 0u)) return fail(q, TRJITT_GPU_ERR_STUCK, "malformed layout request");
    if (pa[k].len && pa[k].data_word == 0xffffffffu && !pa[k].shared_word) {
      return fail(q, TRJITT_GPU_ERR_ARGS, "a call uses an account whose data lives in overlay lines");
    }
    in[i].a = pa[k];
    in[i].a.signer = (sig[3 + i] >> 24) & 1u;
    in[i].a.writable = (sig[3 + i] >> 25) & 1u;
    in[i].a.first = i;
    in[i].shared_word = pa[k].shared_word;
    in[i].from_caller = pa[k].data_word != 0xffffffffu && pa[k].len != 0u;
    for (uint32_t j = 0; j < i; j++) {
      if ((sig[3 + j] & 0xffffffu) != k) continue;
      in[i].a.first = in[j].a.first;
      in[in[j].a.first].a.signer |= in[i].a.signer;
      in[in[j].a.first].a.writable |= in[i].a.writable;
      break;
    }
  }
  pattern_t p = {.prog = prog, .heap_bytes = q->pats[parent].heap_bytes, .transfer = ix ? 0u : token_transfer(q, &q->pats[parent], sig)};
  uint8_t *bytes = NULL;
  int rc = serialize(q, &p, in, n, ix, len, &bytes);
  if (rc != TRJITT_GPU_OK) return rc;
  /* Lane words are assigned in emit_pattern; lay them out here the same way to name the runs */
  uint32_t priv = 0, runs[4 * MAX_SIG * 3], nr = 0, idx = 0;
  uint32_t snap = 0;
  for (uint32_t i = 0; i < p.n_regions; i++) {
    region_t *r = &p.regions[i];
    if (r->kind == KIND_PRIV) { r->priv_word = priv; priv += ((r->off & 3u) + r->len + 3u) >> 2; }
  }
  snap = priv;
#define RUN(d, s, c) do { runs[3 * nr] = (d); runs[3 * nr + 1] = (s); runs[3 * nr + 2] = (c); nr++; } while (0)
  for (uint32_t i = 0; i < n; i++) {
    if (p.accts[i].first != i) continue;
    const acct_t *c = &p.accts[i], *f = &pa[sig[3 + i] & 0xffffffu];
    uint32_t hdr = 0, data = 0xffffffffu, back = c->writable ? 0x80000000u : 0u;
    for (uint32_t k = 0; k < p.n_regions; k++) {
      const region_t *r = &p.regions[k];
      if (r->kind != KIND_PRIV) continue;
      if (c->v_off >= r->off && c->v_off < r->off + r->len) hdr = r->priv_word + (c->v_off - r->off) / 4u;
      if (c->len && c->v_off + 88u >= r->off && c->v_off + 88u < r->off + r->len) data = r->priv_word + (c->v_off + 88u - r->off) / 4u;
    }
    RUN(hdr + 18u, f->hdr_word + 18u, 2u | back);
    RUN(snap, f->hdr_word + 18u, 2u);
    if (back) RUN(hdr + 18u, f->snap_word, 2u | back | 0x40000000u);
    if (in[i].from_caller && data != 0xffffffffu) RUN(data, f->data_word, ((c->len + 3u) / 4u) | back);
    snap += 2u;
  }
#undef RUN
  const region_t *tail = &p.regions[p.n_regions - 1u];
  uint32_t sh = 0x811c9dc5u; /* as invokeCpi folds it: the metas, then program, data length and count */
  for (uint32_t i = 0; i < n + 3u; i++) sh = (sh ^ sig[i < n ? 3u + i : i - n]) * 0x01000193u;
  pattern_extra_t x = {.runs = runs, .n_runs = nr, .sig = sig, .n_sig = 3u + n, .ix_word = tail->priv_word + (p.ix_off - tail->off) / 4u,
                       .sig_hash = sh};
  rc = emit_pattern(q, &p, &x, &idx);
  free(bytes);
  if (rc != TRJITT_GPU_OK) { free(p.regions); free(p.accts); return rc; }
  int event = !ix && !p.transfer && !q->o.no_inline_transfers && prog == q->pats[parent].prog && len >= 8u &&
              q->progs[prog].img.sbpf_version == 0u;
  for (uint32_t i = 0; i < n; i++) event &= !(sig[3 + i] >> 25 & 1u); /* writes no account */
  if (event) try_event(q, &q->pats[idx]);
  *out = idx;
  return TRJITT_GPU_OK;
}

static int build_layout(trjitt_gpu_quote_t *q, uint32_t parent, const uint32_t *sig) {
  if (q->pats[parent].n_children == CHILD_LIST) {
    return fail(q, TRJITT_GPU_ERR_CAPACITY, "one template makes more than %d distinct kinds of CPI", CHILD_LIST);
  }
  uint32_t idx = 0;
  TRY(layout_for(q, parent, sig, NULL, &idx));
  pattern_t *par = &q->pats[parent];
  poke(q, par->child_list + par->n_children, &q->pats[idx].vec, 1);
  par->n_children++;
  return TRJITT_GPU_OK;
}

static const pattern_t *root_of(const trjitt_gpu_quote_t *q, uint32_t tmpl) {
  return q && tmpl < q->n_roots ? &q->pats[q->roots[tmpl]] : NULL;
}

/* ZONE_PRIV byte of an input-region range, or 0xffffffff when it is not lane state */
static uint32_t priv_byte(const pattern_t *p, uint32_t off, uint32_t len) {
  uint32_t lo = 0, hi = p->n_regions;
  while (hi - lo > 1u) {
    uint32_t mid = (lo + hi) / 2u;
    if (p->regions[mid].off <= off) lo = mid; else hi = mid;
  }
  const region_t *r = &p->regions[lo];
  if (r->kind != KIND_PRIV || off < r->off || len > r->len || off - r->off > r->len - len) return 0xffffffffu;
  return r->priv_word * 4u + (r->off & 3u) + (off - r->off);
}

uint32_t trjitt_gpu_quote_data_offset(const trjitt_gpu_quote_t *q, uint32_t tmpl) {
  const pattern_t *p = root_of(q, tmpl);
  return p ? p->ix_off : TRJITT_GPU_NO_PROBE;
}

uint32_t trjitt_gpu_quote_account_offset(const trjitt_gpu_quote_t *q, uint32_t tmpl, uint32_t account) {
  const pattern_t *p = root_of(q, tmpl);
  return p && account < p->n_accts ? p->accts[account].v_off + 88u : TRJITT_GPU_NO_PROBE;
}

int trjitt_gpu_quote_set_probes(trjitt_gpu_quote_t *q, uint32_t tmpl, const uint32_t offsets[4]) {
  const pattern_t *p = root_of(q, tmpl);
  if (!p || !offsets) return TRJITT_GPU_ERR_ARGS;
  uint32_t v[4];
  for (int i = 0; i < 4; i++) {
    v[i] = 0xffffffffu;
    if (offsets[i] == TRJITT_GPU_NO_PROBE) continue;
    v[i] = priv_byte(p, offsets[i], 8);
    if (v[i] == 0xffffffffu) return fail(q, TRJITT_GPU_ERR_ARGS, "probe %d is not lane state", i);
  }
  poke(q, 4u * (p->vec + 4u), v, 4);
  return TRJITT_GPU_OK;
}

/* ---------------------------------------------------------------- program-address memo */

static uint32_t memo_hash(const uint32_t *key, uint32_t kw) {
  uint32_t h = 0x811c9dc5u; /* memoMix() in aco_runtime.glsl: a sum, so that words may come in any order */
  for (uint32_t k = 0; k < kw; k++) { uint32_t v = (key[k] + k * 0x9e3779b1u) * 0x85ebca6bu; h += (v ^ (v >> 15)) * 0xc2b2ae35u; }
  return h | 1u;
}

/* The entry with this key, or NULL */
static const uint32_t *memo_find(trjitt_gpu_quote_t *q, const uint32_t *key, uint32_t kw) {
  uint32_t h = memo_hash(key, kw), *tab = tw(q, q->memo_tab);
  for (uint32_t p = 0; p < ACO_MEMO_PROBES; p++) {
    uint32_t e = tab[(h + p) & (MEMO_SLOTS - 1u)];
    if (!e) return NULL;
    if (tw(q, e)[0] == h && memcmp(tw(q, e) + 1, key, kw * 4u) == 0) return tw(q, e);
  }
  return NULL;
}

/* Add what the crypto service posted (ACO_MEMO_* in aco_jit.h) to the table; returns entries added.
   A record is the device's own result for its key, so nothing is recomputed here; a malformed one
   is dropped. The table is only written between command buffers. */
static uint32_t memo_harvest(trjitt_gpu_quote_t *q, const uint32_t *queue) {
  uint32_t added = 0;
  for (uint32_t s = 0; s < ACO_MEMO_QUEUE_SLOTS; s++) {
    if (!queue[s]) continue;
    const uint32_t *rec = queue + ACO_MEMO_QUEUE_SLOTS + s * ACO_MEMO_RECORD_WORDS;
    uint32_t kind = rec[0] & 255u, n = (rec[0] >> 8) & 255u, kw = rec[0] >> 16, words = 13u;
    const uint8_t *lens = (const uint8_t *)(rec + 1);
    if (kind < 1u || kind > 2u || n > 16u || kw + 9u > ACO_MEMO_RECORD_WORDS) continue;
    for (uint32_t i = 0; i < 16u; i++) {
      if (lens[i] > 32u || (i >= n && lens[i])) words = UINT32_MAX / 2u;
      words += ((lens[i] + 7u) >> 3) * 2u;
    }
    if (words != kw || rec[kw + 8u] > 255u || memo_hash(rec, kw) != queue[s]) continue;
    if (q->n_memo >= MEMO_SLOTS / 2u) continue; /* full: later keys keep taking the exact path */
    uint32_t h = queue[s], *tab = tw(q, q->memo_tab), at = UINT32_MAX;
    for (uint32_t p = 0; p < ACO_MEMO_PROBES; p++) {
      uint32_t e = tab[(h + p) & (MEMO_SLOTS - 1u)];
      if (!e) { at = (h + p) & (MEMO_SLOTS - 1u); break; }
      if (tw(q, e)[0] == h && memcmp(tw(q, e) + 1, rec, kw * 4u) == 0) break;
    }
    if (at == UINT32_MAX) continue; /* already there, or its neighbourhood is full */
    uint32_t e = q->memo_at, ent[1u + ACO_MEMO_RECORD_WORDS];
    if (e + 1u + kw + 9u > q->memo_end) continue;
    q->memo_at += 1u + kw + 9u;
    ent[0] = h;
    memcpy(ent + 1, rec, (kw + 9u) * 4u);
    poke(q, e, ent, 1u + kw + 9u); /* the entry, then the slot that makes it reachable */
    poke(q, q->memo_tab + at, &e, 1);
    q->n_memo++;
    added++;
  }
  return added;
}

/* ---------------------------------------------------------------- transfer costs */

/* Take over what finishCpi() posted about transfers it compared (ACO_COST_* in aco_jit.h). One
   disagreement, about the units or about anything written, and the class always runs the callee. */
static void costs_harvest(trjitt_gpu_quote_t *q, const uint32_t *post) {
  for (uint32_t s = 0; s < ACO_COST_SLOTS; s++) {
    if (!post[s]) continue;
    uint32_t vec = (post[s] - 1u) >> 1, cls = (post[s] - 1u) & 1u, i = 0;
    uint32_t most = post[ACO_COST_SLOTS + 2u * s], least = ~post[ACO_COST_SLOTS + 2u * s + 1u];
    while (i < q->n_pats && q->pats[i].vec != vec) i++;
    if (i == q->n_pats || !q->pats[i].transfer) continue;
    uint32_t at = q->pats[i].transfer + 12u + cls, was = *tw(q, at);
    uint32_t now = most == 0xffffffffu || most - 1u != least || (was && was != most) ? 0xffffffffu : most;
    const uint32_t *t = tw(q, q->pats[i].transfer);
    if (t[0] == 4u && least != t[18]) now = 0xffffffffu;
    plan_forget(q); /* calls are about to take fewer rounds */
    poke(q, at, &now, 1);
  }
}

static int any_word(const uint32_t *w, uint32_t n) {
  uint32_t any = 0;
  for (uint32_t i = 0; i < n; i++) any |= w[i];
  return any != 0u;
}

/* ---------------------------------------------------------------- running */

static uint32_t frame_words(const trjitt_gpu_quote_t *q) {
  uint32_t depth = q->o.stack_bytes / 4096u;
  return ((depth > 63u ? 63u : depth) * 12u + 440u + 72u + 7u) & ~7u; /* >= 512: see FRAME_RESERVE */
}

static int size_arena(trjitt_gpu_quote_t *q, arena_t *a, uint32_t max_lanes, int trace) {
  uint32_t priv = (q->max_priv_words + 7u) & ~7u;
  uint32_t stride = ACO_LANE_HDR_WORDS + q->o.stack_bytes / 4u + frame_words(q) + priv + q->o.heap_bytes / 4u + q->o.cow_lines * 17u;
  if (a->n_bufs && a->stride == stride && a->ctrl_stages >= q->n_tier1 + 3u) return TRJITT_GPU_OK;
  free_arena(q, a);
  memset(a, 0, sizeof(*a));
  /* One buffer is bounded by the device's storage buffer range, all of them together by lane_bytes */
  uint64_t cap = q->o.lane_bytes;
  if (cap > q->props.limits.maxStorageBufferRange) cap = q->props.limits.maxStorageBufferRange;
  a->stride = stride;
  a->levels = q->o.call_levels;
  a->trace_words = trace ? ACO_TRACE_CAP : 0u;
  a->ctrl_stages = q->n_tier1 + 3u;
  uint32_t S = a->ctrl_stages, bufs = 1, per = max_lanes;
  for (;;) {
    uint64_t lanes = (uint64_t)per * a->levels;
    uint64_t ctrl = lanes * ((uint64_t)stride + a->trace_words);
    uint64_t lists = ctrl + (uint64_t)MAX_ROUNDS * (4u + 4u * S);
    uint64_t args = (lists + (uint64_t)S * (lanes / 32u) + ACO_POST_WORDS + 3u) & ~3ull;
    uint64_t total = (args + (uint64_t)per * 24u) * 4u;
    if (total > cap && bufs < MAX_ARENAS && !trace && (uint64_t)bufs * total <= q->o.lane_bytes) {
      /* too many lanes for one buffer, but not for lane_bytes: the same lanes over one buffer more */
      bufs++;
      per = ((max_lanes + bufs - 1u) / bufs + 31u) & ~31u;
      continue;
    }
    if (total <= cap && (uint64_t)bufs * total <= q->o.lane_bytes) {
      int rc = TRJITT_GPU_OK;
      for (uint32_t k = 0; k < bufs && rc == TRJITT_GPU_OK; k++) rc = try_buf(q, &a->buf[k], total, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
      if (rc == TRJITT_GPU_OK) {
        a->n_bufs = bufs;
        a->per = per;
        a->ctrl = (uint32_t)ctrl;
        a->lists = (uint32_t)lists;
        a->args = (uint32_t)args;
        return TRJITT_GPU_OK;
      }
      for (uint32_t k = 0; k < bufs; k++) free_buf(q, &a->buf[k]);
      if (rc != TRJITT_GPU_ERR_NOMEM) return rc;
    }
    if (per <= 32u) return fail(q, TRJITT_GPU_ERR_CAPACITY, "%u bytes of state per lane do not fit lane_bytes", stride * 4u);
    per = (per / 2u + 31u) & ~31u;
  }
}

static int size_transfer(trjitt_gpu_quote_t *q, buf_t *b, VkDeviceSize bytes) {
  q->down_group = 0;
  if (b->size >= bytes) return TRJITT_GPU_OK;
  free_buf(q, b);
  if (try_buf(q, b, bytes, k_cached) == TRJITT_GPU_OK) return TRJITT_GPU_OK;
  return try_buf(q, b, bytes, k_host);
}

static void barrier(trjitt_gpu_quote_t *q, VkPipelineStageFlags src, VkAccessFlags sa, VkPipelineStageFlags dst, VkAccessFlags da) {
  VkMemoryBarrier mb = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = sa, .dstAccessMask = da};
  vkCmdPipelineBarrier(q->cmd, src, dst, 0, 1, &mb, 0, NULL, 0, NULL);
}
#define CS   VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT
#define XFER VK_PIPELINE_STAGE_TRANSFER_BIT
#define CS_RW (VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT)

static int begin(trjitt_gpu_quote_t *q) {
  VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                                 .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
  VKT(vkBeginCommandBuffer(q->cmd, &bi));
  vkCmdBindDescriptorSets(q->cmd, VK_PIPELINE_BIND_POINT_COMPUTE, q->layout, 0, 1, &q->dset[0], 0, NULL);
  return TRJITT_GPU_OK;
}

/* What follows runs on lane buffer k */
static void on_buf(trjitt_gpu_quote_t *q, uint32_t k) {
  vkCmdBindDescriptorSets(q->cmd, VK_PIPELINE_BIND_POINT_COMPUTE, q->layout, 0, 1, &q->dset[k], 0, NULL);
}

static int launch(trjitt_gpu_quote_t *q) {
  VKT(vkEndCommandBuffer(q->cmd));
  VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &q->cmd};
  VKT(vkResetFences(q->device, 1, &q->fence));
  VKT(vkQueueSubmit(q->queue, 1, &si, q->fence));
  return TRJITT_GPU_OK;
}

static int await(trjitt_gpu_quote_t *q) {
  VKT(vkWaitForFences(q->device, 1, &q->fence, VK_TRUE, UINT64_MAX));
  return TRJITT_GPU_OK;
}

static int finish(trjitt_gpu_quote_t *q) {
  TRY(launch(q));
  return await(q);
}

static void swap_slots(trjitt_gpu_quote_t *q) {
  slot_t s = {q->cmd, q->fence, q->queries, q->up, q->down};
  q->cmd = q->spare.cmd; q->fence = q->spare.fence; q->queries = q->spare.queries;
  q->up = q->spare.up; q->down = q->spare.down;
  q->spare = s;
}

static void use(trjitt_gpu_quote_t *q, VkPipeline p, const aco_push_config_t *c) {
  vkCmdBindPipeline(q->cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p);
  vkCmdPushConstants(q->cmd, q->layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(*c), c);
}

static aco_push_config_t base_cfg(const trjitt_gpu_quote_t *q) {
  return (aco_push_config_t){.stack_words = q->o.stack_bytes / 4u, .priv_words = (q->max_priv_words + 7u) & ~7u,
                             .heap_words = q->o.heap_bytes / 4u, .frame_words = frame_words(q), .cow_lines = q->o.cow_lines};
}

static void zero_arena(trjitt_gpu_quote_t *q, arena_t *a) {
  /* In pieces: one multi-gigabyte vkCmdFillBuffer leaves a part unfilled on RADV 24.2 */
  for (uint32_t k = 0; k < a->n_bufs; k++) {
    for (VkDeviceSize o = 0; o < a->buf[k].size; o += 256ull << 20) {
      VkDeviceSize left = a->buf[k].size - o;
      vkCmdFillBuffer(q->cmd, a->buf[k].handle, o, left < (256ull << 20) ? (left & ~3ull) : 256ull << 20, 0);
    }
  }
  barrier(q, XFER, VK_ACCESS_TRANSFER_WRITE_BIT, CS | XFER, CS_RW | VK_ACCESS_TRANSFER_WRITE_BIT);
  a->zeroed = 1;
}

/* Whether pattern `parent` already has a callee layout for `sig` (several lanes, and several lane
   buffers, ask for the same one) */
static int has_layout(trjitt_gpu_quote_t *q, uint32_t parent, const uint32_t *sig) {
  const pattern_t *par = &q->pats[parent];
  if (sig[2] > MAX_SIG - 3u) return 0;
  for (uint32_t c = 0; c < par->n_children; c++) {
    uint32_t vec = tw(q, par->child_list)[c], at = tw(q, 4u * vec)[19];
    if (memcmp(tw(q, at), sig, (3u + sig[2]) * 4u) == 0) return 1;
  }
  return 0;
}

/* Sizes and offsets of a batch of n lanes over K lane buffers, all full but the last. What comes back
   in q->down: every receipt, then per buffer its control blocks and its requests. */
typedef struct {
  uint32_t S, K, lanes, G, block, req_word;
  VkDeviceSize rcpt_bytes, ctrl_bytes, req_bytes;
} shape_t;

static shape_t shape_of(const trjitt_gpu_quote_t *q, const arena_t *a, uint32_t n, int profile) {
  shape_t h = {.S = profile ? 3u : q->n_tier1 + 3u, .K = (n + a->per - 1u) / a->per, .lanes = a->per * a->levels};
  h.block = 4u + 4u * h.S;
  /* Groups of the unused tail stay idle: give the scheduler only the groups in use when flat */
  if (a->levels == 1u && h.K == 1u && !profile) h.lanes = (n + 31u) & ~31u;
  h.G = h.lanes / 32u;
  h.rcpt_bytes = (VkDeviceSize)n * 64u;
  h.ctrl_bytes = (VkDeviceSize)MAX_ROUNDS * h.block * 4u;
  h.req_bytes  = ACO_POST_WORDS * 4u;
  h.req_word   = a->lists + h.S * h.G;
  return h;
}

/* Record R rounds over lanes [0, n) of `a`, building them from the arguments in q->up when `fresh` */
static int record_batch(trjitt_gpu_quote_t *q, arena_t *a, uint32_t n, int profile, int fresh, uint32_t R, const uint64_t *plan) {
  const shape_t h = shape_of(q, a, n, profile);
  const uint32_t S = h.S, K = h.K, lanes = h.lanes, G = h.G, block = h.block, req_word = h.req_word;
  const VkDeviceSize rcpt_bytes = h.rcpt_bytes, ctrl_bytes = h.ctrl_bytes, req_bytes = h.req_bytes;
  TRY(size_transfer(q, &q->down, rcpt_bytes + K * (ctrl_bytes + req_bytes)));
  aco_push_config_t base = base_cfg(q);
#define IN_BUF(k) ((k) + 1u < K ? a->per : n - (k) * a->per) /* quotes in lane buffer k */

  uint32_t ctrl_init[(4u + 4u * ACO_MAX_STAGES)];
  memset(ctrl_init, 0, sizeof(ctrl_init));
  ctrl_init[1] = a->lists;
  for (uint32_t s = 0; s < S; s++) ctrl_init[4u + 4u * s + 1u] = ctrl_init[4u + 4u * s + 2u] = 1u;

  flush_templates(q);
  TRY(begin(q));
  /* The batch queued before this one, if any, is done with the arena */
  barrier(q, CS | XFER, CS_RW | VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT, CS | XFER | VK_PIPELINE_STAGE_DRAW_INDIRECT_BIT,
          CS_RW | VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT | VK_ACCESS_INDIRECT_COMMAND_READ_BIT);
  vkCmdResetQueryPool(q->cmd, q->queries, 0, 3 + MAX_ROUNDS);
  if (!a->zeroed) zero_arena(q, a);
  vkCmdWriteTimestamp(q->cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, q->queries, 0);
  for (uint32_t k = 0; k < K; k++) {
    if (fresh) {
      VkBufferCopy cp = {(VkDeviceSize)k * a->per * 32u, (VkDeviceSize)a->args * 4u, (VkDeviceSize)IN_BUF(k) * 32u};
      vkCmdCopyBuffer(q->cmd, q->up.handle, a->buf[k].handle, 1, &cp);
    }
    for (uint32_t r = 0; r < R; r++) {
      ctrl_init[3] = r;
      vkCmdUpdateBuffer(q->cmd, a->buf[k].handle, (VkDeviceSize)(a->ctrl + r * block) * 4u, block * 4u, ctrl_init);
    }
    vkCmdFillBuffer(q->cmd, a->buf[k].handle, (VkDeviceSize)req_word * 4u, 4, 0);
    vkCmdFillBuffer(q->cmd, a->buf[k].handle, (VkDeviceSize)(req_word + ACO_CTRL_REQUEST_WORDS) * 4u, ACO_MEMO_QUEUE_SLOTS * 4u, 0);
    vkCmdFillBuffer(q->cmd, a->buf[k].handle, (VkDeviceSize)(req_word + ACO_CTRL_REQUEST_WORDS + ACO_MEMO_QUEUE_WORDS) * 4u, ACO_COST_WORDS * 4u, 0);
  }
  barrier(q, XFER, VK_ACCESS_TRANSFER_WRITE_BIT, CS, CS_RW);
  if (fresh) {
    for (uint32_t k = 0; k < K; k++) {
      aco_push_config_t c = base;
      c.lane_count = IN_BUF(k);
      c.lane_base = a->args;
      c.flags_and_prog = ACO_DISPATCH_FLAG_QUOTE_INIT | ((a->per / 32u) << 16);
      use(q, q->fixed[P_IO], &c);
      if (K > 1u) on_buf(q, k);
      vkCmdDispatch(q->cmd, G, 1, 1);
    }
    barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, CS, CS_RW);
  }
  vkCmdWriteTimestamp(q->cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, q->queries, 1);
  for (uint32_t r = 0; r < R; r++) {
    aco_push_config_t c = base;
    c.lane_count = lanes;
    c.lane_base = a->ctrl + r * block;
    c.flags_and_prog = S << 16;
    use(q, q->fixed[P_SCHED], &c);
    for (uint32_t k = 0; k < K; k++) {
      if (K > 1u) on_buf(q, k);
      vkCmdDispatch(q->cmd, G, 1, 1);
    }
    barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, CS | VK_PIPELINE_STAGE_DRAW_INDIRECT_BIT, CS_RW | VK_ACCESS_INDIRECT_COMMAND_READ_BIT);
    q->round = q->round % 255u + 1u;
    for (uint32_t s = 0; s < S; s++) {
      if (plan && !((plan[r] >> s) & 1u)) continue;
      VkPipeline p = s == 0 ? (profile ? q->profile_tier0 : q->fixed[P_TIER0])
                   : s == S - 1u ? q->fixed[P_CPI] : s == S - 2u ? q->fixed[P_CRYPTO] : q->stage[s];
      c.lane_base = a->lists + s * G;
      c.flags_and_prog = ACO_DISPATCH_FLAG_LISTED | ACO_DISPATCH_FLAG_RESUME | (q->round << ACO_DISPATCH_ROUND_SHIFT);
      if (s == 0 && !profile && q->n_tier1) c.flags_and_prog |= ACO_DISPATCH_FLAG_REENTER;
      if (s == S - 1u) c.flags_and_prog |= (a->per / 32u) << 16;
      use(q, p, &c);
      for (uint32_t k = 0; k < K; k++) {
        if (K > 1u) on_buf(q, k);
        vkCmdDispatchIndirect(q->cmd, a->buf[k].handle, (VkDeviceSize)(a->ctrl + r * block + 4u + 4u * s) * 4u);
      }
    }
    barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, CS, CS_RW);
    if (q->o.round_timing) vkCmdWriteTimestamp(q->cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, q->queries, 3u + r);
  }
  for (uint32_t k = 0; k < K; k++) {
    aco_push_config_t c = base;
    c.lane_count = IN_BUF(k);
    c.lane_base = a->args;
    c.flags_and_prog = ACO_DISPATCH_FLAG_QUOTE_RECEIPT | ((a->per / 32u) << 16);
    use(q, q->fixed[P_IO], &c);
    if (K > 1u) on_buf(q, k);
    vkCmdDispatch(q->cmd, (IN_BUF(k) + 31u) / 32u, 1, 1);
  }
  vkCmdWriteTimestamp(q->cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, q->queries, 2);
  barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, XFER, VK_ACCESS_TRANSFER_READ_BIT);
  for (uint32_t k = 0; k < K; k++) {
    VkDeviceSize side = rcpt_bytes + k * (ctrl_bytes + req_bytes);
    VkBufferCopy cps[3] = {{((VkDeviceSize)a->args + (VkDeviceSize)IN_BUF(k) * 8u) * 4u, (VkDeviceSize)k * a->per * 64u, (VkDeviceSize)IN_BUF(k) * 64u},
                           {(VkDeviceSize)a->ctrl * 4u, side, (VkDeviceSize)R * block * 4u},
                           {(VkDeviceSize)req_word * 4u, side + ctrl_bytes, req_bytes}};
    vkCmdCopyBuffer(q->cmd, a->buf[k].handle, q->down.handle, 3, cps);
  }
  barrier(q, XFER, VK_ACCESS_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_HOST_BIT, VK_ACCESS_HOST_READ_BIT);
  return TRJITT_GPU_OK;
#undef IN_BUF
}

/* Rounds for the next fresh batch, and its plan if it gets one */
static uint32_t plan_batch(trjitt_gpu_quote_t *q, int profile, const uint64_t **plan) {
  *plan = NULL;
  if (profile) return MAX_ROUNDS;
  if (q->plan_rounds && !q->plan_pause) { *plan = q->plan; return q->plan_rounds; }
  if (q->plan_pause) q->plan_pause--;
  return q->rounds_hint < 2u ? 2u : q->rounds_hint > MAX_ROUNDS ? MAX_ROUNDS : q->rounds_hint;
}

/* A batch recorded in full finished in its one command buffer: add what its rounds used */
static void plan_learn(trjitt_gpu_quote_t *q, const uint64_t *used, uint32_t rounds) {
  for (uint32_t r = q->plan_rounds; r < rounds; r++) q->plan[r] = 0;
  for (uint32_t r = 0; r < rounds; r++) q->plan[r] |= used[r];
  if (rounds > q->plan_rounds) q->plan_rounds = rounds;
}

/* A planned batch did not finish: learn from full ones again, for longer each time */
static void plan_missed(trjitt_gpu_quote_t *q) {
  if (q->plan_misses < 8u) q->plan_misses++;
  q->plan_pause = 1u << q->plan_misses;
}

static void plan_forget(trjitt_gpu_quote_t *q) { q->plan_rounds = q->plan_pause = q->plan_misses = 0; }

/* Run lanes [0, n) of `a`, whose arguments are in q->up, to their final status; the receipt of lane i
   goes to out[order[i]] */
static int run_batch(trjitt_gpu_quote_t *q, arena_t *a, uint32_t n, int profile, trjitt_gpu_receipt_t *out, const uint32_t *order, trjitt_gpu_stats_t *st) {
  const shape_t h = shape_of(q, a, n, profile);
  const uint32_t S = h.S, K = h.K, block = h.block;
  const VkDeviceSize rcpt_bytes = h.rcpt_bytes, ctrl_bytes = h.ctrl_bytes, req_bytes = h.req_bytes;
  const uint32_t priv_was = (q->max_priv_words + 7u) & ~7u;
  uint32_t total_rounds = 0, idle_submits = 0;
  uint64_t last_progress = UINT64_MAX;
  for (int fresh = 1;; fresh = 0) {
    const uint64_t *plan = NULL;
    uint64_t used[MAX_ROUNDS] = {0};
    uint32_t R = fresh ? plan_batch(q, profile, &plan) : MAX_ROUNDS;
    TRY(record_batch(q, a, n, profile, fresh, R, plan));
    TRY(finish(q));

    uint64_t t[3];
    VKT(vkGetQueryPoolResults(q->device, q->queries, 0, 3, sizeof(t), t, 8, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
    double tick = 1e-6 * (double)q->props.limits.timestampPeriod;
    st->device_ms += (double)((t[2] - t[0]) & q->stamp_mask) * tick;
    if (fresh) st->reset_ms += (double)((t[1] - t[0]) & q->stamp_mask) * tick;
    st->submits++;

    uint32_t ran = 0, built = 0;
    int quiet = 1; /* no layout asked for, no program address posted */
    uint64_t rt[MAX_ROUNDS];
    if (q->o.round_timing) {
      VKT(vkGetQueryPoolResults(q->device, q->queries, 3, R, sizeof(rt), rt, 8, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
      if (q->n_round_log + R > q->cap_round_log) {
        uint32_t cap = 2u * q->cap_round_log + R;
        void *nl = realloc(q->round_log, cap * sizeof(*q->round_log));
        if (!nl) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
        q->round_log = nl;
        q->cap_round_log = cap;
      }
      for (uint32_t r = 0; r < R; r++) {
        q->round_log[q->n_round_log + r].ms = (double)((rt[r] - (r ? rt[r - 1u] : t[1])) & q->stamp_mask) * tick;
        memset(q->round_log[q->n_round_log + r].groups, 0, sizeof(q->round_log[0].groups));
      }
    }
    for (uint32_t k = 0; k < K; k++) {
      const uint32_t *ctrl = (const uint32_t *)(const void *)(q->down.map + rcpt_bytes + k * (ctrl_bytes + req_bytes));
      const uint32_t *req  = ctrl + ctrl_bytes / 4u;
      for (uint32_t r = 0; r < R; r++) {
        if (q->o.round_timing) for (uint32_t s = 0; s < S; s++) q->round_log[q->n_round_log + r].groups[s] += ctrl[r * block + 4u + 4u * s];
        if (ctrl[r * block] == 0u) continue;
        if (r + 1u > ran) ran = r + 1u;
        for (uint32_t s = 0; s < S && s < 64u; s++) {
          st->stage_groups[s] += ctrl[r * block + 4u + 4u * s];
          if (ctrl[r * block + 4u + 4u * s]) used[r] |= 1ull << s;
        }
      }
      const uint32_t *memo = req + ACO_CTRL_REQUEST_WORDS, *costs = memo + ACO_MEMO_QUEUE_WORDS;
      quiet &= !req[0] && !any_word(memo, ACO_MEMO_QUEUE_SLOTS) && !any_word(costs, ACO_COST_SLOTS);
      uint32_t asked = req[0] < 8u ? req[0] : 8u;
      for (uint32_t i = 0; i < asked; i++) {
        const uint32_t *w = req + 1u + 68u * i;
        uint32_t parent = 0;
        while (parent < q->n_pats && q->pats[parent].vec != w[0]) parent++;
        if (parent == q->n_pats) return fail(q, TRJITT_GPU_ERR_STUCK, "a layout request names no known pattern");
        if (has_layout(q, parent, w + 1)) continue;
        TRY(build_layout(q, parent, w + 1));
        built++;
      }
      uint32_t learned = memo_harvest(q, memo);
      st->memo_added += learned;
      for (uint32_t i = 0; learned && i < q->n_pats; i++) if (q->pats[i].event_open) try_event(q, &q->pats[i]);
      costs_harvest(q, costs);
    }
    if (q->o.round_timing) q->n_round_log += R;
    total_rounds += ran;
    st->layouts_built += built;
    if (built && ((q->max_priv_words + 7u) & ~7u) != priv_was) return 1; /* the lane layout grew: start over */

    const aco_quote_result_t *res = (const aco_quote_result_t *)(const void *)q->down.map;
    uint32_t open = 0;
    uint64_t progress = 0;
    for (uint32_t i = 0; i < n; i++) {
      uint32_t s = res[i].status;
      if (out) memcpy(&out[order[i]], &res[i], sizeof(*out)); /* q->down is read once; a batch that goes on writes them again */
      open += (s >= ACO_STATUS_YIELD_SYSCALL && s != ACO_STATUS_NEEDS_CPU) ? 1u : 0u;
    }
    if (fresh && plan && open) plan_missed(q);
    if (!open) {
      if (fresh && !profile && !plan) plan_learn(q, used, ran);
      if (fresh && !profile) q->rounds_hint = ran + 1u;
      else if (!profile) q->rounds_hint = total_rounds + 1u;
      if (total_rounds > st->rounds) st->rounds = total_rounds;
      q->steady = !profile && fresh && quiet;
      return TRJITT_GPU_OK;
    }
    /* Lanes still open: keep going while rounds keep finding work that is not a layout wait */
    progress = open;
    idle_submits = (!built && ran == 0u) || (progress == last_progress && total_rounds > 200000u) ? idle_submits + 1u : 0u;
    last_progress = progress;
    if (idle_submits) return fail(q, TRJITT_GPU_ERR_STUCK, "%u lanes stopped making progress", open);
    if (!profile) q->rounds_hint = MAX_ROUNDS;
  }
}

/* Lanes run in groups of 32 that share every instruction fetch, so quotes that take the same path
   belong together: order them by program, instruction tag and template. */
static const trjitt_gpu_quote_t *g_rank_q; /* qsort has no context argument */
static pthread_mutex_t g_rank_mu = PTHREAD_MUTEX_INITIALIZER;
static int by_path(const void *x, const void *y) {
  uint32_t a = *(const uint32_t *)x, b = *(const uint32_t *)y;
  const pattern_t *p = root_of(g_rank_q, a), *r = root_of(g_rank_q, b);
  if (p->prog != r->prog) return p->prog < r->prog ? -1 : 1;
  if (p->tag != r->tag) return p->tag < r->tag ? -1 : 1;
  return (a > b) - (a < b);
}

static int order_quotes(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n) {
  if (q->n_ranked != q->n_roots) {
    uint32_t *sorted = (uint32_t *)malloc(q->n_roots * 4u), *rank = (uint32_t *)realloc(q->rank, q->n_roots * 4u);
    if (rank) q->rank = rank;
    if (!sorted || !rank) { free(sorted); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
    for (uint32_t i = 0; i < q->n_roots; i++) sorted[i] = i;
    pthread_mutex_lock(&g_rank_mu);
    g_rank_q = q;
    qsort(sorted, q->n_roots, 4u, by_path);
    pthread_mutex_unlock(&g_rank_mu);
    for (uint32_t i = 0; i < q->n_roots; i++) rank[sorted[i]] = i;
    free(sorted);
    q->n_ranked = q->n_roots;
  }
  if (q->cap_order < n) {
    uint32_t *o = (uint32_t *)realloc(q->order, n * 4u);
    if (!o) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
    q->order = o;
    q->cap_order = n;
  }
  int sorted = 1;
  uint32_t last = 0;
  if (q->n_roots == 1u) { /* nothing to sort by */
    uint32_t bad = 0;
    for (uint32_t i = 0; i < n; i++) { bad |= reqs[i].tmpl; q->order[i] = i; }
    return bad ? fail(q, TRJITT_GPU_ERR_ARGS, "a quote names no known template") : TRJITT_GPU_OK;
  }
  for (uint32_t i = 0; i < n; i++) {
    if (reqs[i].tmpl >= q->n_roots) return fail(q, TRJITT_GPU_ERR_ARGS, "quote %u: no such template", i);
    uint32_t k = q->rank[reqs[i].tmpl];
    sorted &= k >= last;
    last = k;
    q->order[i] = i;
  }
  if (sorted) return TRJITT_GPU_OK;
  uint32_t *at = (uint32_t *)calloc((size_t)q->n_roots + 1u, 4u);
  if (!at) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
  for (uint32_t i = 0; i < n; i++) at[q->rank[reqs[i].tmpl] + 1u]++;
  for (uint32_t k = 0; k < q->n_roots; k++) at[k + 1u] += at[k];
  for (uint32_t i = 0; i < n; i++) q->order[at[q->rank[reqs[i].tmpl]]++] = i;
  free(at);
  return TRJITT_GPU_OK;
}

/* Arguments of lanes 0..n-1, which run quotes order[0..n-1] */
static int stage_args(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, const uint32_t *order, uint32_t n) {
  TRY(size_transfer(q, &q->up, (VkDeviceSize)n * sizeof(aco_quote_arg_t)));
  aco_quote_arg_t *args = (aco_quote_arg_t *)(void *)q->up.map;
  uint32_t c_tmpl = UINT32_MAX, c_off = 0, c_len = 0, c_byte = 0, c_vec = 0, c_data = 0;
  for (uint32_t i = 0; i < n; i++) {
    const trjitt_gpu_quote_req_t *r = &reqs[order[i]];
    if (r->tmpl != c_tmpl || r->patch_offset != c_off || r->patch_len != c_len) {
      const pattern_t *p = root_of(q, r->tmpl);
      if (!p || r->patch_len > 16u) return fail(q, TRJITT_GPU_ERR_ARGS, "quote %u: bad template or patch length", order[i]);
      c_byte = r->patch_len ? priv_byte(p, r->patch_offset, r->patch_len) : 0u;
      if (c_byte > 0xffffffu) return fail(q, TRJITT_GPU_ERR_ARGS, "quote %u: the patch is not inside lane state", order[i]);
      c_tmpl = r->tmpl; c_off = r->patch_offset; c_len = r->patch_len; c_vec = p->vec;
      c_data = r->patch_offset >= p->ix_off && r->patch_offset - p->ix_off + r->patch_len <= p->ix_len ? 1u << 31 : 0u;
    }
    aco_quote_arg_t a = {.template_vec = c_vec, .patch_info = c_byte | (c_len << 24) | c_data,
                         .initial_cu = r->compute_units ? (int64_t)r->compute_units : -1};
    memcpy(a.patch, r->patch, 16);
    args[i] = a;
  }
  return TRJITT_GPU_OK;
}

/* Whether the batch in q->down finished in its one command buffer and asked the host for nothing */
static int read_clean(trjitt_gpu_quote_t *q, uint32_t n, uint32_t R, trjitt_gpu_stats_t *st, uint64_t span[2], int *clean) {
  const shape_t h = shape_of(q, &q->arena, n, 0);
  uint64_t t[3];
  VKT(vkGetQueryPoolResults(q->device, q->queries, 0, 3, sizeof(t), t, 8, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
  st->reset_ms += (double)((t[1] - t[0]) & q->stamp_mask) * 1e-6 * (double)q->props.limits.timestampPeriod;
  span[0] = t[0];
  span[1] = t[2];
  st->submits++;
  uint32_t ran = 0, open = 0;
  int quiet = 1;
  for (uint32_t k = 0; k < h.K; k++) {
    const uint32_t *ctrl = (const uint32_t *)(const void *)(q->down.map + h.rcpt_bytes + k * (h.ctrl_bytes + h.req_bytes));
    const uint32_t *req  = ctrl + h.ctrl_bytes / 4u;
    for (uint32_t r = 0; r < R; r++) {
      if (ctrl[r * h.block] == 0u) continue;
      if (r + 1u > ran) ran = r + 1u;
      for (uint32_t s = 0; s < h.S && s < 64u; s++) st->stage_groups[s] += ctrl[r * h.block + 4u + 4u * s];
    }
    const uint32_t *memo = req + ACO_CTRL_REQUEST_WORDS;
    quiet &= !req[0] && !any_word(memo, ACO_MEMO_QUEUE_SLOTS) && !any_word(memo + ACO_MEMO_QUEUE_WORDS, ACO_COST_SLOTS);
  }
  const aco_quote_result_t *res = (const aco_quote_result_t *)(const void *)q->down.map;
  for (uint32_t i = 0; i < n; i++) open |= res[i].status >= ACO_STATUS_YIELD_SYSCALL && res[i].status != ACO_STATUS_NEEDS_CPU;
  *clean = !open && quiet;
  if (ran > st->rounds) st->rounds = ran;
  if (ran + 1u > q->rounds_hint) q->rounds_hint = ran + 1u;
  return TRJITT_GPU_OK;
}

static void deliver(const trjitt_gpu_quote_t *q, uint32_t at, uint32_t n, trjitt_gpu_receipt_t *out) {
  const trjitt_gpu_receipt_t *res = (const trjitt_gpu_receipt_t *)(const void *)q->down.map;
  for (uint32_t i = 0; i < n; i++) out[q->order[at + i]] = res[i];
}

/* Batches from quote *done on, two command buffers in flight: while the device runs one, the host
   delivers the receipts of the one before and stages the one after. They share the lane arena, so the
   device still runs them one after the other. A batch that is not clean leaves work only the
   synchronous path does, on tables no queued batch may be reading: the stream then stops queueing,
   lets what is in flight end and returns with *done at that batch. Quotes are pure, so running it, and
   whatever was queued behind it, again is exact. */
static int submit_stream(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n, trjitt_gpu_receipt_t *out,
                         trjitt_gpu_stats_t *st, uint32_t *done) {
  struct { uint32_t at, n, R; int planned; } fly[2]; /* fly[0] is the older one */
  uint32_t in = 0, next = *done;
  int rc = TRJITT_GPU_OK, clean = 1;
  uint64_t first = 0, last = 0, span[2];
  const uint32_t room = q->arena.per * q->arena.n_bufs;
  while (in || (clean && next < n)) {
    while (rc == TRJITT_GPU_OK && clean && in < 2u && next < n) {
      uint32_t m = n - next < room ? n - next : room;
      const uint64_t *plan = NULL;
      uint32_t R = plan_batch(q, 0, &plan);
      if (in) swap_slots(q); /* the older batch becomes the spare; record into the free slot */
      rc = stage_args(q, reqs, q->order + next, m);
      if (rc == TRJITT_GPU_OK) rc = record_batch(q, &q->arena, m, 0, 1, R, plan);
      if (rc == TRJITT_GPU_OK) rc = launch(q);
      if (in) swap_slots(q); /* the current slot is always the older batch */
      if (rc != TRJITT_GPU_OK) break;
      fly[in].at = next; fly[in].n = m; fly[in].R = R; fly[in].planned = plan != NULL;
      in++;
      next += m;
    }
    if (rc != TRJITT_GPU_OK) break;
    if (!in) break;
    if ((rc = await(q)) != TRJITT_GPU_OK) break;
    if (clean) {
      if ((rc = read_clean(q, fly[0].n, fly[0].R, st, span, &clean)) != TRJITT_GPU_OK) break;
      if (!last) first = span[0];
      last = span[1];
      if (clean) {
        /* The other batch in flight keeps the device busy meanwhile */
        *done = fly[0].at + fly[0].n;
        st->dispatches++;
        deliver(q, fly[0].at, fly[0].n, out);
      } else if (fly[0].planned) {
        plan_missed(q);
      }
    }
    q->last_lanes = fly[0].n;
    in--;
    fly[0] = fly[1];
    if (in) swap_slots(q);
  }
  if (rc != TRJITT_GPU_OK) { vkDeviceWaitIdle(q->device); return rc; }
  st->device_ms += (double)((last - first) & q->stamp_mask) * 1e-6 * (double)q->props.limits.timestampPeriod;
  q->steady = clean;
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_submit(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n,
                            trjitt_gpu_receipt_t *out, trjitt_gpu_stats_t *out_stats) {
  if (!q || !reqs || !out || !n) return TRJITT_GPU_ERR_ARGS;
  double t0 = now_ms();
  trjitt_gpu_stats_t st;
  memset(&st, 0, sizeof(st));
  uint32_t done = 0;
  q->n_round_log = 0;
  TRY(order_quotes(q, reqs, n));
  while (done < n) {
    TRY(size_arena(q, &q->arena, q->o.max_lanes, 0));
    for (uint32_t k = 0; k < q->arena.n_bufs; k++) bind_buf(q, k, 2, &q->arena.buf[k]);
    uint32_t room = q->arena.per * q->arena.n_bufs, m = n - done < room ? n - done : room;
    if (q->steady && n - done > m && q->arena.zeroed && !q->o.round_timing) {
      uint32_t was = done;
      int src = submit_stream(q, reqs, n, out, &st, &done);
      if (src != TRJITT_GPU_OK) { q->arena.zeroed = 0; return src; }
      if (done > was) continue;
    }
    TRY(stage_args(q, reqs, q->order + done, m));
    q->last_lanes = 0;
    int rc = run_batch(q, &q->arena, m, 0, out, q->order + done, &st);
    if (rc == 1) continue;
    if (rc != TRJITT_GPU_OK) { q->arena.zeroed = 0; return rc; }
    q->last_lanes = m;
    done += m;
    st.dispatches++;
  }
  st.host_ms = now_ms() - t0;
  st.lanes_per_dispatch = q->arena.per * q->arena.n_bufs;
  st.lane_buffers = q->arena.n_bufs;
  st.lane_state_bytes = q->arena.stride * 4u;
  st.n_stages = q->n_tier1 + 3u;
  if (out_stats) *out_stats = st;
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_round(const trjitt_gpu_quote_t *q, uint32_t round, double *out_ms, uint32_t out_groups[64]) {
  if (!q || round >= q->n_round_log) return TRJITT_GPU_ERR_ARGS;
  if (out_ms) *out_ms = q->round_log[round].ms;
  if (out_groups) memcpy(out_groups, q->round_log[round].groups, 64u * 4u);
  return TRJITT_GPU_OK;
}

/* ---------------------------------------------------------------- checking */

/* Words of lane buffer `k` into q->down */
static int fetch(trjitt_gpu_quote_t *q, uint32_t k, uint64_t word, uint64_t words) {
  TRY(size_transfer(q, &q->down, words * 4u));
  TRY(begin(q));
  barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, XFER, VK_ACCESS_TRANSFER_READ_BIT);
  VkBufferCopy cp = {word * 4u, 0, words * 4u};
  vkCmdCopyBuffer(q->cmd, q->arena.buf[k].handle, q->down.handle, 1, &cp);
  barrier(q, XFER, VK_ACCESS_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_HOST_BIT, VK_ACCESS_HOST_READ_BIT);
  return finish(q);
}

int trjitt_gpu_quote_read_input(trjitt_gpu_quote_t *q, uint32_t quote, uint32_t offset, uint32_t len, uint8_t *out) {
  if (!q || !out || quote >= q->last_lanes) return TRJITT_GPU_ERR_ARGS;
  uint32_t lane = q->order[quote] == quote ? quote : 0u;
  while (q->order[lane] != quote) lane++;
  const arena_t *a = &q->arena;
  uint32_t L = lane & 31u;
  uint64_t group = (uint64_t)(lane % a->per & ~31u) * a->stride;
  if (q->down_group != lane / 32u + 1u) {
    TRY(fetch(q, lane / a->per, group, (uint64_t)a->stride * 32u));
    q->down_group = lane / 32u + 1u;
  }
  const uint32_t *w = (const uint32_t *)(const void *)q->down.map;
#define LW(i) w[(uint64_t)(i) * 32u + L]
  uint32_t vec = LW(0), k = 0;
  while (k < q->n_pats && q->pats[k].vec != vec) k++;
  if (k == q->n_pats) return fail(q, TRJITT_GPU_ERR_STUCK, "the lane names no known template");
  const pattern_t *p = &q->pats[k];
  uint32_t zp = ACO_LANE_HDR_WORDS + q->o.stack_bytes / 4u + frame_words(q);
  uint32_t zc = zp + ((q->max_priv_words + 7u) & ~7u) + q->o.heap_bytes / 4u;
  for (uint32_t i = 0, r = 0; i < len;) {
    uint32_t o = offset + i;
    while (r + 1u < p->n_regions && p->regions[r + 1u].off <= o) r++;
    const region_t *g = &p->regions[r];
    if (o < g->off || o - g->off >= g->len) return fail(q, TRJITT_GPU_ERR_ARGS, "input offset %u is unmapped", o);
    uint32_t b = (g->off & 3u) + (o - g->off), left = g->off + g->len - o, m = len - i < left ? len - i : left;
    if (g->kind == KIND_PRIV) {
      for (uint32_t k = 0; k < m; k++) out[i + k] = (uint8_t)(LW(zp + g->priv_word + (b + k) / 4u) >> (8u * ((b + k) & 3u)));
    } else {
      memcpy(out + i, (const uint8_t *)tw(q, g->shared_word) + b, m);
    }
    /* Overlay lines replace what the lane wrote */
    for (uint32_t s = 0, nl = g->kind == KIND_COW ? LW(30) : 0u; s < nl; s++) {
      uint32_t tag = LW(zc + 17u * s), lo = (tag & 0xffffffu) << 6;
      if (tag >> 24 != r + 1u) continue;
      for (uint32_t k = lo > b ? lo : b; k < lo + 64u && k < b + m; k++) {
        out[i + k - b] = (uint8_t)(LW(zc + 17u * s + 1u + ((k & 63u) >> 2)) >> (8u * (k & 3u)));
      }
    }
    i += m;
  }
#undef LW
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_check_reset(trjitt_gpu_quote_t *q, uint32_t *out_dirty, uint32_t *out_touched) {
  if (!q || !out_dirty || !q->last_lanes) return TRJITT_GPU_ERR_ARGS;
  arena_t *a = &q->arena;
  uint32_t n = q->last_lanes, words_stk = q->o.stack_bytes / 4u, words_heap = q->o.heap_bytes / 4u;
  if (out_touched) {
    /* Chunk size of a zone as in touchShift() */
    uint32_t chunk[2] = {32u, 64u}, sum = 0, m = n < 32u ? n : 32u;
    while (chunk[0] * 512u < words_stk) chunk[0] *= 2u;
    while (chunk[1] * 32u < words_heap) chunk[1] *= 2u;
    TRY(fetch(q, 0, 32u * 32u, 24u * 32u));
    const uint32_t *w = (const uint32_t *)(const void *)q->down.map;
    for (uint32_t l = 0; l < m; l++) {
      for (uint32_t k = 8; k < 24u; k++) for (uint32_t v = w[k * 32u + l]; v; v &= v - 1u) sum += chunk[0] * 4u;
      for (uint32_t v = w[32u + l]; v; v &= v - 1u) sum += chunk[1] * 4u;
    }
    *out_touched = sum / m;
  }
  uint32_t K = (n + a->per - 1u) / a->per;
  TRY(begin(q));
  barrier(q, CS, VK_ACCESS_SHADER_WRITE_BIT, CS, CS_RW);
  for (uint32_t k = 0; k < K; k++) {
    uint32_t in = k + 1u < K ? a->per : n - k * a->per;
    aco_push_config_t c = base_cfg(q);
    c.lane_count = in;
    c.lane_base = a->args; /* the last batch's arguments are still there */
    c.flags_and_prog = ACO_DISPATCH_FLAG_QUOTE_INIT | ((a->per / 32u) << 16);
    use(q, q->fixed[P_IO], &c);
    on_buf(q, k);
    vkCmdDispatch(q->cmd, (in + 31u) / 32u, 1, 1);
  }
  TRY(finish(q));
  q->last_lanes = 0;
  *out_dirty = 0;
  uint32_t zh = ACO_LANE_HDR_WORDS + words_stk + frame_words(q) + ((q->max_priv_words + 7u) & ~7u);
  for (uint32_t g = 0; g < (n + 31u) / 32u; g++) {
    uint32_t per_g = a->per / 32u;
    TRY(fetch(q, g / per_g, (uint64_t)(g % per_g) * 32u * a->stride, (uint64_t)a->stride * 32u));
    const uint32_t *w = (const uint32_t *)(const void *)q->down.map;
    uint32_t any[32] = {0};
    for (uint32_t i = 0; i < words_stk; i++) for (uint32_t l = 0; l < 32u; l++) any[l] |= w[(ACO_LANE_HDR_WORDS + i) * 32u + l];
    for (uint32_t i = 0; i < words_heap; i++) for (uint32_t l = 0; l < 32u; l++) any[l] |= w[(zh + i) * 32u + l];
    for (uint32_t l = 0; l < 32u && g * 32u + l < n; l++) *out_dirty += any[l] != 0u;
  }
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_footprint(trjitt_gpu_quote_t *q, uint32_t level, trjitt_gpu_footprint_t *out) {
  const arena_t *a = &q->arena;
  if (!q || !out || !q->last_lanes || level >= a->levels) return TRJITT_GPU_ERR_ARGS;
  memset(out, 0, sizeof(*out));
  uint32_t ws = q->o.stack_bytes / 4u, wh = q->o.heap_bytes / 4u;
  uint32_t zh = ACO_LANE_HDR_WORDS + ws + frame_words(q) + ((q->max_priv_words + 7u) & ~7u);
  TRY(fetch(q, 0, (uint64_t)level * a->per * a->stride, (uint64_t)a->stride * 32u));
  q->down_group = 0;
  const uint32_t *w = (const uint32_t *)(const void *)q->down.map;
  out->stack_mask = (uint64_t)w[40u * 32u] | ((uint64_t)w[41u * 32u] << 32);
  out->heap_mask = w[33u * 32u];
  out->heap_low = q->o.heap_bytes;
  for (uint32_t i = 0, run = 0; i < ws; i++) {
    uint32_t v = w[(ACO_LANE_HDR_WORDS + i) * 32u];
    if (v) { out->stack_words++; out->stack_high = i * 4u + 4u; run = 1; }
    if ((i & 63u) == 63u) { out->stack_256 += run * 256u; run = 0; }
  }
  for (uint32_t i = 0, run = 0; i < wh; i++) {
    uint32_t v = w[(zh + i) * 32u];
    if (v) { out->heap_words++; out->heap_high = i * 4u + 4u; if (out->heap_low > i * 4u) out->heap_low = i * 4u; run = 1; }
    if ((i & 63u) == 63u) { out->heap_256 += run * 256u; run = 0; }
  }
  return TRJITT_GPU_OK;
}

/* ---------------------------------------------------------------- compiling */

typedef struct {
  build_t  b;
  aco_program_view_t view;
  aco_emit_opts_t    opts;
  uint8_t *bitmap, *entries;
  uint32_t prog, stage, insns;
  double   ms;
} job_t;

typedef struct {
  job_t      *jobs;
  uint32_t    n;
  atomic_uint next;
} job_queue_t;

static void *compile_worker(void *arg) {
  job_queue_t *jq = (job_queue_t *)arg;
  for (;;) {
    uint32_t i = atomic_fetch_add(&jq->next, 1u);
    if (i >= jq->n) return NULL;
    job_t *j = &jq->jobs[i];
    double t0 = now_ms();
    char *glsl = NULL;
    size_t len = 0;
    if (aco_jit_emit_glsl(&j->view, &j->opts, &glsl, &len, NULL) != ACO_JIT_SUCCESS) {
      j->b.rc = TRJITT_GPU_ERR_COMPILER;
      snprintf(j->b.why, sizeof(j->b.why), "the emitter failed");
      continue;
    }
    j->b.glsl = glsl;
    j->b.len = len;
    build_pipeline(&j->b);
    free(glsl);
    j->ms = now_ms() - t0;
  }
}

typedef struct {
  arena_t           arena;
  uint32_t         *trace;    /* lanes x ACO_TRACE_CAP */
  aco_trace_span_t *spans;
  aco_profile_t     prof[MAX_PROGRAMS];
  uint8_t          *part[MAX_PROGRAMS];
  uint8_t    *leaders[MAX_PROGRAMS]; /* slots other stages jump to */
  uint8_t          *maps[ACO_MAX_STAGES];
  job_t             jobs[ACO_MAX_STAGES];
} compile_t;

static void clear_tags(trjitt_gpu_quote_t *q) {
  for (uint32_t p = 0; p < q->n_progs; p++) {
    aco_gpu_insn_t *d = (aco_gpu_insn_t *)(void *)(q->prog_buf.map + (size_t)q->progs[p].insn_vec * 16u);
    memcpy(d, q->progs[p].img.decoded, (size_t)q->progs[p].img.slot_count * 16u);
  }
}

/* Point callee layouts at their in-place descriptions, or away from them */
static void show_short_cuts(trjitt_gpu_quote_t *q, int on) {
  for (uint32_t i = 0; i < q->n_pats; i++) {
    uint32_t vec = on ? q->pats[i].transfer / 4u : 0u;
    if (q->pats[i].transfer) poke(q, 4u * q->pats[i].vec + 20u, &vec, 1);
  }
  plan_forget(q);
}

static int compile_all(trjitt_gpu_quote_t *q, compile_t *c, const trjitt_gpu_quote_req_t *reqs, uint32_t n,
                       trjitt_gpu_compile_info_t *info) {
  /* 1. Record what the quotes execute, on the interpreter, in an arena of their own */
  double t0 = now_ms();
  drop_stages(q);
  clear_tags(q);
  trjitt_gpu_stats_t st;
  int rc;
  /* Without short cuts: a call that cannot take one runs the callee, and that has to be compiled too */
  show_short_cuts(q, 0);
  do {
    memset(&st, 0, sizeof(st));
    TRY(size_arena(q, &c->arena, PROFILE_LANES, 1));
    bind_buf(q, 0, 2, &c->arena.buf[0]);
    TRY(order_quotes(q, reqs, n));
    TRY(stage_args(q, reqs, q->order, n));
    rc = run_batch(q, &c->arena, n, 1, NULL, NULL, &st);
  } while (rc == 1);
  if (rc != TRJITT_GPU_OK) return rc;
  uint32_t lanes = c->arena.per * c->arena.levels;
  size_t trace_words = (size_t)lanes * ACO_TRACE_CAP;
  c->trace = (uint32_t *)malloc(trace_words * 4u);
  uint32_t hdr[PROFILE_LANES * 5];
  if (!c->trace) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
  arena_t keep = q->arena;
  q->arena = c->arena;
  rc = TRJITT_GPU_OK;
  for (uint32_t g = 0; g < lanes / 32u && rc == TRJITT_GPU_OK; g++) {
    rc = fetch(q, 0, ((uint64_t)g * c->arena.stride + 35u) * 32u, 32u);
    if (rc == TRJITT_GPU_OK) memcpy(hdr + g * 32u, q->down.map, 128u);
  }
  if (rc == TRJITT_GPU_OK) rc = fetch(q, 0, (uint64_t)lanes * c->arena.stride, trace_words);
  q->arena = keep;
  TRY(rc);
  memcpy(c->trace, q->down.map, trace_words * 4u);
  info->profile_ms = now_ms() - t0;
  if (q->trace_path[0]) {
    /* For analysis: lanes, words per lane, then each lane's length and its trace words */
    FILE *tf = fopen(q->trace_path, "wb");
    if (tf) {
      uint32_t th[2] = {lanes, ACO_TRACE_CAP};
      fwrite(th, 4, 2, tf);
      fwrite(hdr, 4, lanes, tf);
      for (uint32_t l = 0; l < lanes; l++) fwrite(c->trace + (size_t)l * ACO_TRACE_CAP, 4, hdr[l] < ACO_TRACE_CAP ? hdr[l] : ACO_TRACE_CAP, tf);
      fclose(tf);
    }
  }

  /* The driver may take minutes: hold no lane memory meanwhile. The next submission allocates its own. */
  free_arena(q, &c->arena);
  free_arena(q, &q->arena);
  q->last_lanes = 0;

  /* 2. Profiles and spans per program. A lane's trace changes program between callees. */
  double t1 = now_ms();
  for (uint32_t p = 0; p < q->n_progs; p++) {
    if (aco_jit_profile_init(&c->prof[p], q->progs[p].img.slot_count) != ACO_JIT_SUCCESS) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
  }
  uint32_t n_spans = 0, cap_spans = 0;
  uint32_t *span_prog = NULL;
  for (uint32_t l = 0; l < lanes; l++) {
    const uint32_t *w = c->trace + (size_t)l * ACO_TRACE_CAP;
    uint32_t len = hdr[l] < ACO_TRACE_CAP ? hdr[l] : ACO_TRACE_CAP;
    info->traced_insns += len;
    for (uint32_t t = 0; t < len;) {
      uint32_t p = ACO_TRACE_PROG(w[t]), s = t;
      if (p >= q->n_progs) { free(span_prog); return fail(q, TRJITT_GPU_ERR_STUCK, "corrupt trace"); }
      const aco_program_image_t *im = &q->progs[p].img;
      aco_profile_t *pf = &c->prof[p];
      while (t < len && ACO_TRACE_PROG(w[t]) == p && (t == s || ACO_TRACE_PC(w[t]) != im->entry_pc)) {
        uint32_t pc = ACO_TRACE_PC(w[t]);
        if (pc >= im->slot_count) { free(span_prog); return fail(q, TRJITT_GPU_ERR_STUCK, "corrupt trace"); }
        if (!pf->hot_pc_bitmap[pc]) info->hot_insns++;
        pf->hot_pc_bitmap[pc] = 1;
        pf->pc_hit_counts[pc]++;
        pf->addr_phase_mask[pc] |= (uint8_t)ACO_TRACE_PHASE(w[t]);
        pf->exact_mem[pc] |= (uint8_t)ACO_TRACE_EXACT(w[t]);
        if (ACO_TRACE_REGION(w[t])) pf->regions[pc] |= (uint8_t)(1u << ACO_TRACE_REGION(w[t]));
        if (im->text[pc].op == 0x8du && t + 1u < len) aco_jit_profile_record_callx(pf, pc, ACO_TRACE_PC(w[t + 1u]));
        t++;
      }
      if (n_spans == cap_spans) {
        cap_spans = cap_spans ? 2u * cap_spans : 256u;
        aco_trace_span_t *ns = (aco_trace_span_t *)realloc(c->spans, cap_spans * sizeof(*ns));
        uint32_t *np = ns ? (uint32_t *)realloc(span_prog, cap_spans * sizeof(*np)) : NULL;
        if (ns) c->spans = ns;
        if (!np) { free(span_prog); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
        span_prog = np;
      }
      c->spans[n_spans] = (aco_trace_span_t){w + s, t - s};
      span_prog[n_spans++] = p;
    }
  }

  /* 3. Cut each program's hot code into stages */
  uint32_t n_jobs = 0;
  aco_trace_span_t *mine = (aco_trace_span_t *)malloc((n_spans ? n_spans : 1u) * sizeof(*mine));
  if (!mine) { free(span_prog); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
  for (uint32_t p = 0; p < q->n_progs; p++) {
    uint32_t m = 0, slots = q->progs[p].img.slot_count;
    for (uint32_t s = 0; s < n_spans; s++) if (span_prog[s] == p) mine[m++] = c->spans[s];
    if (!m || n_jobs == q->o.max_stages) continue;
    uint32_t room = q->o.max_stages - n_jobs;
    uint8_t *maps[ACO_MAX_STAGES] = {0};
    c->part[p] = (uint8_t *)malloc(slots);
    int ok = c->part[p] != NULL;
    for (uint32_t i = 0; i < room; i++) ok &= (maps[i] = c->maps[n_jobs + i] = (uint8_t *)malloc(slots)) != NULL;
    uint64_t sw = 0;
    int k = ok ? aco_jit_partition_spans(slots, mine, m, q->o.stage_insns, room, maps, c->part[p], &sw) : ACO_JIT_ERR_NOMEM;
    if (k < 0) { free(mine); free(span_prog); return fail(q, TRJITT_GPU_ERR_NOMEM, "partitioning failed (%d)", k); }
    for (uint32_t i = (uint32_t)k; i < room; i++) { free(maps[i]); c->maps[n_jobs + i] = NULL; }
    info->set_switches += sw;
    /* Where a traced step leaves a stage, its target has to be enterable in the stage it belongs to */
    uint8_t *lead = c->leaders[p] = (uint8_t *)calloc(slots, 1);
    if (!lead) { free(mine); free(span_prog); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
    for (uint32_t s = 0; s < m; s++) {
      for (uint32_t t = 1; t < mine[s].len; t++) {
        uint32_t from = ACO_TRACE_PC(mine[s].words[t - 1u]), to = ACO_TRACE_PC(mine[s].words[t]);
        for (int i = 0; i < k && !lead[to]; i++) lead[to] = maps[i][from] && !maps[i][to];
      }
    }
    for (int i = 0; i < k; i++) {
      job_t *j = &c->jobs[n_jobs + (uint32_t)i];
      j->prog = p;
      j->stage = n_jobs + (uint32_t)i + 1u;
      j->bitmap = maps[i];
      j->entries = (uint8_t *)calloc(slots, 1);
      if (!j->entries) { free(mine); free(span_prog); return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory"); }
      for (uint32_t s = 0; s < slots; s++) j->insns += maps[i][s];
      info->compiled_insns += j->insns;
      aco_program_view_from_image(&q->progs[p].img, &c->prof[p], &j->view);
      j->view.hot_pc_bitmap = j->bitmap;
      j->view.leaders = lead;
      j->opts = (aco_emit_opts_t){.mode = ACO_EMIT_TIER1_ACO_HOT, .max_sb_insns = 48, .enable_cow_slabs = 1, .enable_pda_memo = 1,
                                  .stage = j->stage, .out_entries = j->entries, .prog_table_index = p,
                                  .zones = {q->o.stack_bytes / 4u, q->o.heap_bytes / 4u, frame_words(q), q->o.cow_lines},
                                  .ro_word = (q->progs[p].insn_vec + slots) * 4u};
      j->b.q = q;
    }
    /* parts are numbered per program; stages are global */
    for (uint32_t s = 0; s < slots; s++) if (c->part[p][s]) c->part[p][s] = (uint8_t)(c->part[p][s] + n_jobs);
    n_jobs += (uint32_t)k;
  }
  free(mine);
  free(span_prog);

  /* 4. Build them side by side */
  job_queue_t jq = {.jobs = c->jobs, .n = n_jobs};
  atomic_init(&jq.next, 0u);
  pthread_t th[64];
  uint32_t nt = q->o.compile_threads < n_jobs ? q->o.compile_threads : n_jobs, started = 0;
  if (nt > 64u) nt = 64u;
  for (uint32_t i = 1; i < nt; i++) if (pthread_create(&th[started], NULL, compile_worker, &jq) == 0) started++;
  compile_worker(&jq);
  for (uint32_t i = 0; i < started; i++) pthread_join(th[i], NULL);
  for (uint32_t i = 0; i < n_jobs; i++) {
    if (c->jobs[i].ms > info->slowest_stage_ms) info->slowest_stage_ms = c->jobs[i].ms;
    if (c->jobs[i].b.rc != TRJITT_GPU_OK) return fail(q, c->jobs[i].b.rc, "stage %u: %s", i + 1u, c->jobs[i].b.why);
  }

  /* 5. Install: pipelines, then the entry tags that send lanes to them */
  for (uint32_t i = 0; i < n_jobs; i++) {
    job_t *j = &c->jobs[i];
    q->stage[j->stage] = j->b.pipe;
    j->b.pipe = VK_NULL_HANDLE;
    uint32_t *d = (uint32_t *)(void *)(q->prog_buf.map + (size_t)q->progs[j->prog].insn_vec * 16u);
    for (uint32_t s = 0; s < q->progs[j->prog].img.slot_count; s++) {
      if (j->entries[s] && c->part[j->prog][s] == j->stage) d[4u * s] = q->progs[j->prog].img.decoded[s].tag | (j->stage << 16);
    }
  }
  q->n_tier1 = n_jobs;
  info->stages = n_jobs;
  info->build_ms = now_ms() - t1;
  return TRJITT_GPU_OK;
}

int trjitt_gpu_quote_compile(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n,
                             trjitt_gpu_compile_info_t *out_info) {
  if (!q || !reqs || !n || n > PROFILE_LANES) return TRJITT_GPU_ERR_ARGS;
  compile_t *c = (compile_t *)calloc(1, sizeof(*c));
  if (!c) return fail(q, TRJITT_GPU_ERR_NOMEM, "out of memory");
  trjitt_gpu_compile_info_t info;
  memset(&info, 0, sizeof(info));
  int rc = compile_all(q, c, reqs, n, &info);
  show_short_cuts(q, 1);
  for (uint32_t i = 0; i < ACO_MAX_STAGES; i++) {
    if (c->jobs[i].b.pipe) vkDestroyPipeline(q->device, c->jobs[i].b.pipe, NULL);
    free(c->jobs[i].entries);
    free(c->maps[i]);
  }
  for (uint32_t p = 0; p < MAX_PROGRAMS; p++) { aco_jit_profile_free(&c->prof[p]); free(c->part[p]); free(c->leaders[p]); }
  free(c->spans);
  free(c->trace);
  free_arena(q, &c->arena);
  free(c);
  q->rounds_hint = MAX_ROUNDS;
  plan_forget(q);
  if (rc == TRJITT_GPU_OK) save_cache(q);
  if (out_info) *out_info = info;
  return rc;
}
