#!/usr/bin/env python3
"""Lean direct RDNA 2 (gfx1031) binary splicer and Vulkan 1.3 benchmark runner.

Workflow:
1. Bootstraps one reusable carrier pipeline template in a Mesa multi-file disk cache
   (Wave64 compute pipeline with 1 SSBO binding at set=0, binding=0 and TGID_X enabled).
2. For each contract emitted directly by Lean (`compileSbpfToRdna2` -> raw `gfx1031` UInt32
   machine-code dwords + `Sbpf.runFuel` 512-case ground-truth oracle fixtures):
   - Verifies 100% byte-exact disassembly round-trip via `llvm-mc --disassemble --triple=amdgcn
     --mcpu=gfx1031 --mattr=+wavefrontsize64 --show-encoding` (0 glslc, 0 SPIR-V, 0 ACO).
   - Splices the exact Lean-emitted `gfx1031` dwords starting at PC=0 into a per-contract copy
     of the carrier zstd+`~crc32` pipeline cache entry (configuring 64 VGPRs in `rsrc1` and
     appending `s_code_end` 0xbf9f0000 icache prefetch padding).
   - Dispatches 65,536 and 262,144 Wave64 lanes on the physical RDNA 2 GPU via Vulkan 1.3
     timestamp queries, checking every lane's mutated 64-byte input slice, 64-bit `r0`,
     64-bit remaining `cu`, and `ExitCode` bit-for-bit against Lean's `Sbpf.runFuel` oracle.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import time
import zlib

ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"
S_ENDPGM = 0xBF810000
S_CODE_END = 0xBF9F0000
LANE_ROW_BYTES = 256
PATTERNS = 512
CASE_RECORD_BYTES = 64 + 8 + 8 + 8 + 64 + 8 + 8 + 4  # 172 bytes per oracle vector


def mesa_crc32(data: bytes) -> int:
    """Mesa `util_hash_crc32` (`src/util/crc32.c`): `~zlib.crc32(data) & 0xffffffff`."""
    return (~zlib.crc32(data)) & 0xFFFFFFFF


CARRIER_GLSL = """\
#version 460
#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require
layout(local_size_x = 64) in;
layout(set = 0, binding = 0, std430) buffer LaneArena { uint words[]; };
void main() {
    uint gid = gl_GlobalInvocationID.x;
    uint base = gid * 64u;
    uint acc = words[base] ^ words[base + 1u] ^ words[base + 2u] ^ words[base + 3u];
    words[base + 54u] = acc;
}
"""

RUNNER_C = r"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
    VkResult _r = (x);                                                         \
    if (_r != VK_SUCCESS) {                                                    \
      fprintf(stderr, "%s:%d: VkResult=%d\n", __FILE__, __LINE__, (int)_r);    \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)

enum {
  ROW_BYTES = 256,
  ROW_DWORDS = 64,
  PATTERNS = 512,
  ORACLE_REC_BYTES = 172
};

static double now_ms(void) {
  struct timespec t;
  CHECK(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
  return 1000.0 * (double)t.tv_sec + 1e-6 * (double)t.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

static double median(double *xs, unsigned n) {
  qsort(xs, n, sizeof(double), cmp_double);
  return xs[n / 2];
}

static void *load_bin(const char *path, size_t *out_sz) {
  FILE *f = fopen(path, "rb");
  CHECK(f && fseek(f, 0, SEEK_END) == 0);
  long sz = ftell(f);
  CHECK(sz > 0);
  rewind(f);
  void *buf = malloc((size_t)sz);
  CHECK(buf && fread(buf, 1, (size_t)sz, f) == (size_t)sz);
  fclose(f);
  *out_sz = (size_t)sz;
  return buf;
}

int main(int argc, char **argv) {
  // Modes:
  //   runner bootstrap <carrier.spv>
  //   runner bench <carrier.spv> <oracle.cases> <lanes> <reps> <cu_per_period_total>
  CHECK(argc == 3 || argc == 7);
  const int bootstrap = strcmp(argv[1], "bootstrap") == 0;
  const char *spv_path = argv[2];

  VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
                           .apiVersion = VK_API_VERSION_1_3};
  VkInstanceCreateInfo ic = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
                             .pApplicationInfo = &app};
  VkInstance instance;
  VK(vkCreateInstance(&ic, NULL, &instance));

  uint32_t dev_count = 0;
  VK(vkEnumeratePhysicalDevices(instance, &dev_count, NULL));
  CHECK(dev_count >= 1);
  VkPhysicalDevice devices[8];
  if (dev_count > 8) dev_count = 8;
  VK(vkEnumeratePhysicalDevices(instance, &dev_count, devices));
  VkPhysicalDevice gpu = devices[0];
  for (uint32_t i = 0; i < dev_count; i++) {
    VkPhysicalDeviceProperties p;
    vkGetPhysicalDeviceProperties(devices[i], &p);
    if (p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) {
      gpu = devices[i];
      break;
    }
  }

  VkPhysicalDeviceDriverProperties drv = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
  VkPhysicalDeviceProperties2 props2 = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &drv};
  vkGetPhysicalDeviceProperties2(gpu, &props2);
  CHECK(drv.driverID == VK_DRIVER_ID_MESA_RADV);

  VkQueueFamilyProperties qprops[32];
  uint32_t qcount = 32;
  vkGetPhysicalDeviceQueueFamilyProperties(gpu, &qcount, qprops);
  uint32_t qfam = 0;
  while (qfam < qcount &&
         (!(qprops[qfam].queueFlags & VK_QUEUE_COMPUTE_BIT) ||
          !qprops[qfam].timestampValidBits))
    qfam++;
  CHECK(qfam < qcount);
  uint64_t ts_mask = qprops[qfam].timestampValidBits == 64
                         ? UINT64_MAX
                         : ((1ULL << qprops[qfam].timestampValidBits) - 1ULL);
  double ts_period_ns = (double)props2.properties.limits.timestampPeriod;

  float prio = 1.0f;
  VkDeviceQueueCreateInfo qc = {
      .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
      .queueFamilyIndex = qfam,
      .queueCount = 1,
      .pQueuePriorities = &prio};
  VkPhysicalDeviceVulkan13Features f13 = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
      .subgroupSizeControl = VK_TRUE};
  VkPhysicalDeviceFeatures feats = {.shaderInt64 = VK_TRUE};
  VkDeviceCreateInfo dc = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
                           .pNext = &f13,
                           .queueCreateInfoCount = 1,
                           .pQueueCreateInfos = &qc,
                           .pEnabledFeatures = &feats};
  VkDevice dev;
  VK(vkCreateDevice(gpu, &dc, NULL, &dev));
  VkQueue queue;
  vkGetDeviceQueue(dev, qfam, 0, &queue);

  VkDescriptorSetLayoutBinding b0 = {
      .binding = 0,
      .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
      .descriptorCount = 1,
      .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT};
  VkDescriptorSetLayoutCreateInfo slci = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
      .bindingCount = 1,
      .pBindings = &b0};
  VkDescriptorSetLayout dsl;
  VK(vkCreateDescriptorSetLayout(dev, &slci, NULL, &dsl));
  VkPipelineLayoutCreateInfo plci = {
      .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
      .setLayoutCount = 1,
      .pSetLayouts = &dsl};
  VkPipelineLayout playout;
  VK(vkCreatePipelineLayout(dev, &plci, NULL, &playout));

  size_t spv_sz = 0;
  uint32_t *spv_words = (uint32_t *)load_bin(spv_path, &spv_sz);
  CHECK(spv_sz % 4 == 0);
  VkShaderModuleCreateInfo smci = {
      .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
      .codeSize = spv_sz,
      .pCode = spv_words};
  VkShaderModule smod;
  VK(vkCreateShaderModule(dev, &smci, NULL, &smod));

  VkPipelineShaderStageRequiredSubgroupSizeCreateInfo sgci = {
      .sType =
          VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
      .requiredSubgroupSize = 64};
  VkComputePipelineCreateInfo cpci = {
      .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
      .layout = playout,
      .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                .pNext = &sgci,
                .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                .module = smod,
                .pName = "main"}};

  double t_pipe0 = now_ms();
  VkPipeline pipe;
  VK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));
  double pipe_ms = now_ms() - t_pipe0;

  if (bootstrap) {
    printf("{\"device\":\"%s\",\"driver\":\"%s\",\"pipe_ms\":%.4f}\n",
           props2.properties.deviceName, drv.driverInfo, pipe_ms);
    vkDestroyPipeline(dev, pipe, NULL);
    vkDestroyShaderModule(dev, smod, NULL);
    vkDestroyPipelineLayout(dev, playout, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(instance, NULL);
    free(spv_words);
    return 0;
  }

  const char *oracle_path = argv[3];
  uint32_t lanes = (uint32_t)strtoul(argv[4], NULL, 10);
  uint32_t reps = (uint32_t)strtoul(argv[5], NULL, 10);
  uint64_t cu_period_sum = strtoull(argv[6], NULL, 10);
  CHECK(lanes >= 64 && lanes % 64 == 0 && reps >= 1 && reps <= 64);

  size_t oracle_sz = 0;
  uint8_t *oracle = (uint8_t *)load_bin(oracle_path, &oracle_sz);
  CHECK(oracle_sz == (size_t)PATTERNS * ORACLE_REC_BYTES);

  VkDeviceSize arena_bytes = (VkDeviceSize)lanes * ROW_BYTES;
  VkPhysicalDeviceMemoryProperties mprops;
  vkGetPhysicalDeviceMemoryProperties(gpu, &mprops);

  auto_alloc:;
  // Allocate DEVICE_LOCAL arena + HOST_VISIBLE|HOST_COHERENT|HOST_CACHED staging buffer
  VkBuffer dev_buf, stg_buf;
  VkDeviceMemory dev_mem, stg_mem;
  {
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = arena_bytes,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                 VK_BUFFER_USAGE_TRANSFER_DST_BIT |
                 VK_BUFFER_USAGE_TRANSFER_SRC_BIT};
    VK(vkCreateBuffer(dev, &bci, NULL, &dev_buf));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(dev, dev_buf, &req);
    uint32_t mt = 0;
    while (mt < mprops.memoryTypeCount &&
           (!(req.memoryTypeBits & (1u << mt)) ||
            !(mprops.memoryTypes[mt].propertyFlags &
              VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT)))
      mt++;
    CHECK(mt < mprops.memoryTypeCount);
    VkMemoryAllocateInfo mai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
                                .allocationSize = req.size,
                                .memoryTypeIndex = mt};
    VK(vkAllocateMemory(dev, &mai, NULL, &dev_mem));
    VK(vkBindBufferMemory(dev, dev_buf, dev_mem, 0));
  }
  uint8_t *stg_ptr = NULL;
  {
    VkBufferCreateInfo bci = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
                              .size = arena_bytes,
                              .usage = VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_DST_BIT};
    VK(vkCreateBuffer(dev, &bci, NULL, &stg_buf));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(dev, stg_buf, &req);
    VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                 VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                 VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
    uint32_t mt = 0;
    while (mt < mprops.memoryTypeCount &&
           (!(req.memoryTypeBits & (1u << mt)) ||
            (mprops.memoryTypes[mt].propertyFlags & want) != want))
      mt++;
    CHECK(mt < mprops.memoryTypeCount);
    VkMemoryAllocateInfo mai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
                                .allocationSize = req.size,
                                .memoryTypeIndex = mt};
    VK(vkAllocateMemory(dev, &mai, NULL, &stg_mem));
    VK(vkBindBufferMemory(dev, stg_buf, stg_mem, 0));
    VK(vkMapMemory(dev, stg_mem, 0, arena_bytes, 0, (void **)&stg_ptr));
  }

  // Prepare initial staging snapshot once for fast per-rep memcpy reset
  uint8_t *init_snap = (uint8_t *)calloc(lanes, ROW_BYTES);
  CHECK(init_snap != NULL);
  for (uint32_t i = 0; i < lanes; i++) {
    const uint8_t *rec = oracle + (size_t)(i % PATTERNS) * ORACLE_REC_BYTES;
    uint8_t *row = init_snap + (size_t)i * ROW_BYTES;
    memcpy(row + 0, rec + 0, 64);     // guest input [0..64)
    memcpy(row + 192, rec + 64, 8);   // r1_init
    memcpy(row + 200, rec + 72, 8);   // r2_init
    memcpy(row + 208, rec + 80, 8);   // cu_init
    uint32_t sentinel = 0xFFFFFFFFu;
    memcpy(row + 232, &sentinel, 4);  // sentinel exit_code before run
  }

  VkDescriptorPoolSize dps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1};
  VkDescriptorPoolCreateInfo dpci = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
      .maxSets = 1,
      .poolSizeCount = 1,
      .pPoolSizes = &dps};
  VkDescriptorPool dpool;
  VK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));
  VkDescriptorSetAllocateInfo dsai = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
      .descriptorPool = dpool,
      .descriptorSetCount = 1,
      .pSetLayouts = &dsl};
  VkDescriptorSet dset;
  VK(vkAllocateDescriptorSets(dev, &dsai, &dset));
  VkDescriptorBufferInfo dbi = {dev_buf, 0, arena_bytes};
  VkWriteDescriptorSet wds = {
      .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
      .dstSet = dset,
      .dstBinding = 0,
      .descriptorCount = 1,
      .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
      .pBufferInfo = &dbi};
  vkUpdateDescriptorSets(dev, 1, &wds, 0, NULL);

  VkCommandPoolCreateInfo cpool_ci = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
      .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
      .queueFamilyIndex = qfam};
  VkCommandPool cpool;
  VK(vkCreateCommandPool(dev, &cpool_ci, NULL, &cpool));
  VkCommandBufferAllocateInfo cbai = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
      .commandPool = cpool,
      .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
      .commandBufferCount = 1};
  VkCommandBuffer cmd;
  VK(vkAllocateCommandBuffers(dev, &cbai, &cmd));

  VkQueryPoolCreateInfo qpci = {.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                                .queryType = VK_QUERY_TYPE_TIMESTAMP,
                                .queryCount = 4};
  VkQueryPool qpool;
  VK(vkCreateQueryPool(dev, &qpci, NULL, &qpool));

  double up_samples[64], kern_samples[64], down_samples[64], wall_samples[64];

  for (uint32_t rep = 0; rep <= reps; rep++) {
    memcpy(stg_ptr, init_snap, (size_t)arena_bytes);
    VK(vkResetCommandBuffer(cmd, 0));
    VkCommandBufferBeginInfo bi = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    VK(vkBeginCommandBuffer(cmd, &bi));
    vkCmdResetQueryPool(cmd, qpool, 0, 4);

    VkBufferCopy copy_region = {0, 0, arena_bytes};
    vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, qpool, 0);
    vkCmdCopyBuffer(cmd, stg_buf, dev_buf, 1, &copy_region);

    VkMemoryBarrier mb_up = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                             .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
                             .dstAccessMask = VK_ACCESS_SHADER_READ_BIT |
                                              VK_ACCESS_SHADER_WRITE_BIT};
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                         VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb_up, 0,
                         NULL, 0, NULL);

    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, playout, 0, 1,
                            &dset, 0, NULL);
    vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, 1);
    vkCmdDispatch(cmd, lanes / 64, 1, 1);
    vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, 2);

    VkMemoryBarrier mb_dn = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                             .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                             .dstAccessMask = VK_ACCESS_TRANSFER_READ_BIT};
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                         VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb_dn, 0, NULL,
                         0, NULL);
    vkCmdCopyBuffer(cmd, dev_buf, stg_buf, 1, &copy_region);
    VkMemoryBarrier mb_host = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                               .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
                               .dstAccessMask = VK_ACCESS_HOST_READ_BIT};
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                         VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb_host, 0, NULL, 0,
                         NULL);
    vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qpool, 3);
    VK(vkEndCommandBuffer(cmd));

    VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
                       .commandBufferCount = 1,
                       .pCommandBuffers = &cmd};
    double t0 = now_ms();
    VK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(queue));
    double wall = now_ms() - t0;

    uint64_t ts[4] = {0};
    VK(vkGetQueryPoolResults(dev, qpool, 0, 4, sizeof(ts), ts, sizeof(uint64_t),
                             VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));

    // Verify 100% bit-exact lane parity against Lean's `Sbpf.runFuel` on warmup & final rep
    if (rep == 0 || rep == reps) {
      for (uint32_t i = 0; i < lanes; i++) {
        const uint8_t *rec = oracle + (size_t)(i % PATTERNS) * ORACLE_REC_BYTES;
        const uint8_t *row = stg_ptr + (size_t)i * ROW_BYTES;
        const uint8_t *exp_in = rec + 88;
        uint64_t exp_r0, exp_cu, got_r0, got_cu;
        uint32_t exp_code, got_code;
        memcpy(&exp_r0, rec + 152, 8);
        memcpy(&exp_cu, rec + 160, 8);
        memcpy(&exp_code, rec + 168, 4);
        memcpy(&got_r0, row + 216, 8);
        memcpy(&got_cu, row + 224, 8);
        memcpy(&got_code, row + 232, 4);
        if (memcmp(row, exp_in, 64) != 0 || got_r0 != exp_r0 ||
            got_cu != exp_cu || got_code != exp_code) {
          fprintf(stderr,
                  "MISMATCH at lane %u (pattern %u): got(r0=0x%" PRIx64
                  ", cu=%" PRIu64 ", code=%u) vs exp(r0=0x%" PRIx64
                  ", cu=%" PRIu64 ", code=%u) input_eq=%d\n",
                  i, i % PATTERNS, got_r0, got_cu, got_code, exp_r0, exp_cu,
                  exp_code, memcmp(row, exp_in, 64) == 0);
          exit(2);
        }
      }
    }

    if (rep > 0) {
      unsigned k = rep - 1;
      up_samples[k] = ((ts[1] - ts[0]) & ts_mask) * ts_period_ns * 1e-6;
      kern_samples[k] = ((ts[2] - ts[1]) & ts_mask) * ts_period_ns * 1e-6;
      down_samples[k] = ((ts[3] - ts[2]) & ts_mask) * ts_period_ns * 1e-6;
      wall_samples[k] = wall;
    }
  }

  double med_up = median(up_samples, reps);
  double med_kern = median(kern_samples, reps);
  double med_dn = median(down_samples, reps);
  double med_wall = median(wall_samples, reps);
  double total_cu = (double)cu_period_sum * ((double)lanes / (double)PATTERNS);
  double m_per_s = ((double)lanes * 1e-6) / (med_kern * 1e-3);
  double gcu_per_s = (total_cu * 1e-9) / (med_kern * 1e-3);

  printf("{\"lanes\":%u,\"pipe_cache_hit_ms\":%.4f,\"up_ms\":%.4f,"
         "\"kernel_ms\":%.5f,\"down_ms\":%.4f,\"wall_ms\":%.4f,"
         "\"m_per_s\":%.2f,\"gcu_per_s\":%.2f,\"mismatches\":0}\n",
         lanes, pipe_ms, med_up, med_kern, med_dn, med_wall, m_per_s,
         gcu_per_s);

  free(init_snap);
  free(oracle);
  free(spv_words);
  return 0;
}
"""


def find_vulkan_flags() -> list[str]:
    sdk = os.environ.get("VULKAN_SDK")
    if sdk and Path(sdk).is_dir():
        inc = Path(sdk) / "include"
        lib = Path(sdk) / "lib"
        return [f"-I{inc}", f"-L{lib}", f"-Wl,-rpath,{lib}", "-lvulkan"]
    return ["-lvulkan"]


def find_glslc() -> str:
    sdk = os.environ.get("VULKAN_SDK")
    if sdk:
        cand = Path(sdk) / "bin" / "glslc"
        if cand.is_file():
            return str(cand)
    found = shutil.which("glslc")
    if not found:
        raise RuntimeError("glslc not found (needed once to bootstrap carrier.spv)")
    return found


def build_runner(work_dir: Path) -> Path:
    c_path = work_dir / "direct_vulkan_runner.c"
    bin_path = work_dir / "direct_vulkan_runner"
    if not c_path.exists() or c_path.read_text() != RUNNER_C:
        c_path.write_text(RUNNER_C)
    if not bin_path.exists() or bin_path.stat().st_mtime < c_path.stat().st_mtime:
        cmd = ["cc", "-O2", "-std=c11", str(c_path), *find_vulkan_flags(), "-o", str(bin_path)]
        subprocess.run(cmd, check=True)
    return bin_path


def ensure_carrier_template(work_dir: Path, runner: Path) -> tuple[Path, Path]:
    """Build carrier.spv and populate the reusable Mesa multi-file carrier cache ONCE."""
    spv_path = work_dir / "carrier.spv"
    tmpl_cache = work_dir / "carrier_cache_template"
    if spv_path.exists() and tmpl_cache.exists():
        entries = [p for p in glob.glob(str(tmpl_cache / "mesa_shader_cache" / "??" / "*"))]
        if entries:
            return spv_path, tmpl_cache

    glsl_path = work_dir / "carrier.comp"
    glsl_path.write_text(CARRIER_GLSL)
    subprocess.run([find_glslc(), "--target-env=vulkan1.3", "-O", str(glsl_path), "-o", str(spv_path)],
                   check=True)
    if tmpl_cache.exists():
        shutil.rmtree(tmpl_cache)
    tmpl_cache.mkdir(parents=True)
    env = dict(os.environ, MESA_DISK_CACHE_MULTI_FILE="1", MESA_SHADER_CACHE_DIR=str(tmpl_cache))
    env.pop("RADV_DEBUG", None)
    env.pop("MESA_SHADER_CACHE_DISABLE", None)
    res = subprocess.run([str(runner), "bootstrap", str(spv_path)], env=env,
                         capture_output=True, text=True, check=True)
    print("Carrier template bootstrapped once:", res.stdout.strip())
    return spv_path, tmpl_cache


def splice_rdna2_words(tmpl_cache: Path, dst_cache: Path, words: list[int], vgprs: int = 64) -> dict:
    """Splice raw Lean-emitted gfx1031 dwords into a copy of the cached Mesa pipeline blob."""
    assert words and words[-1] == S_ENDPGM, "machine-code stream must end with s_endpgm (0xbf810000)"
    assert vgprs % 4 == 0 and 4 <= vgprs <= 256
    t0 = time.perf_counter()
    if dst_cache.exists():
        shutil.rmtree(dst_cache)
    shutil.copytree(tmpl_cache, dst_cache)

    exec_size = 4 * len(words)
    padded_words = words + [S_CODE_END] * 16
    data_size = 4 * len(padded_words)
    vgpr_blocks = (vgprs // 4) - 1

    # Carrier code always begins with s_mov_b32 s0, s3; s_movk_i32 s3, 0x8000; s_load_dwordx4
    carrier_sig = struct.pack("<III", 0xBE800303, 0xB0038000, 0xF4080101)
    hits = 0
    patched_path = ""
    for path in glob.glob(str(dst_cache / "mesa_shader_cache" / "??" / "*")):
        raw = Path(path).read_bytes()
        z = raw.find(ZSTD_MAGIC)
        if z < 8:
            continue
        crc, usize = struct.unpack("<II", raw[z - 8 : z])
        comp = raw[z:]
        if mesa_crc32(comp) != crc:
            continue
        blob = bytearray(
            subprocess.run(["zstd", "-d", "-q", "-c"], input=comp,
                           capture_output=True, check=True).stdout
        )
        assert len(blob) == usize
        at = blob.find(carrier_sig)
        if at < 0:
            continue
        # Validate Mesa 24.2.8 `radv_shader_binary_legacy` header offsets before splicing
        old_total, _, old_data, _ = struct.unpack_from("<IIII", blob, at - 32)
        assert old_total == len(blob) and at + old_data == old_total, (
            f"unexpected radv_shader_binary layout: at={at} total={old_total} data={old_data}"
        )
        struct.pack_into("<I", blob, 0x0008, vgprs)
        (rsrc1,) = struct.unpack_from("<I", blob, 0x002C)
        struct.pack_into("<I", blob, 0x002C, (rsrc1 & ~0x3F) | vgpr_blocks)
        new_total = at + data_size
        struct.pack_into("<I", blob, at - 32, new_total)
        struct.pack_into("<II", blob, at - 24, data_size, exec_size)
        patched = bytes(blob[:at]) + struct.pack(f"<{len(padded_words)}I", *padded_words)
        assert len(patched) == new_total
        comp2 = subprocess.run(["zstd", "-q", "-c", "-3"], input=patched,
                               capture_output=True, check=True).stdout
        new_raw = raw[: z - 8] + struct.pack("<II", mesa_crc32(comp2), len(patched)) + comp2
        Path(path).write_bytes(new_raw)
        patched_path = path
        hits += 1

    if hits != 1:
        raise RuntimeError(f"expected 1 carrier shader blob, matched {hits}")
    splice_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "cache_entry": patched_path,
        "dwords": len(words),
        "exec_bytes": exec_size,
        "splice_ms": round(splice_ms, 3),
    }


def verify_llvm_mc_disasm(mc_bin: str, words: list[int], asm_out: Path) -> list[str]:
    """Disassemble Lean-emitted gfx1031 bytes with LLVM 19 and check 100% byte round-trip."""
    raw_bytes = b"".join(struct.pack("<I", w) for w in words)
    hex_input = " ".join(f"0x{b:02x}" for b in raw_bytes)
    res = subprocess.run(
        [mc_bin, "--disassemble", "--triple=amdgcn", "--mcpu=gfx1031",
         "--mattr=+wavefrontsize64", "--show-encoding"],
        input=hex_input,
        text=True,
        capture_output=True,
        check=True,
    )
    if res.stderr.strip():
        diagnostics = asm_out.with_suffix(".stderr")
        diagnostics.write_text(res.stderr)
        raise RuntimeError(f"llvm-mc diagnostics saved to {diagnostics}")
    inst_lines: list[str] = []
    recovered = bytearray()
    for line in res.stdout.splitlines():
        s = line.strip()
        if not s or s.startswith("."):
            continue
        op, enc = s.split("; encoding: [", 1)
        bs = [int(tok, 16) for tok in enc.rstrip("]").split(",")]
        recovered.extend(bs)
        inst_lines.append(f"{op.strip():56s} ; {' '.join(f'{b:02x}' for b in bs)}")
    if bytes(recovered) != raw_bytes:
        raise RuntimeError(
            f"llvm-mc encoding mismatch: recovered {len(recovered)}B vs {len(raw_bytes)}B"
        )
    asm_out.write_text("\n".join(inst_lines) + "\n")
    return inst_lines


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest", type=Path, default=None,
                    help="JSON manifest produced by trjitt-emit-direct-rdna2 (auto-generated if omitted)")
    ap.add_argument("--work-dir", type=Path, default=Path(".lake/gpu-direct"))
    ap.add_argument("--mc", default="/usr/lib/llvm-19/bin/llvm-mc")
    ap.add_argument("--lanes", default="65536,262144")
    ap.add_argument("--reps", type=int, default=11)
    args = ap.parse_args()

    work = args.work_dir
    work.mkdir(parents=True, exist_ok=True)
    manifest_path = args.manifest
    if manifest_path is None:
        manifest_path = work / "manifest.json"
        emitter_bin = Path(".lake/build/bin/trjitt-emit-direct-rdna2")
        if not emitter_bin.is_file():
            subprocess.run(["lake", "build", "trjitt-emit-direct-rdna2"], check=True)
        subprocess.run([str(emitter_bin), str(work)], check=True)
    manifest = json.loads(manifest_path.read_text())
    lane_counts = [int(x) for x in args.lanes.split(",") if x.strip()]

    runner = build_runner(work)
    spv_path, tmpl_cache = ensure_carrier_template(work, runner)

    summary = []
    for item in manifest["contracts"]:
        name = item["name"]
        words_bin = Path(item["rdna2_bin"])
        oracle_cases = Path(item["oracle_cases"])
        raw = words_bin.read_bytes()
        assert len(raw) % 4 == 0
        words = list(struct.unpack(f"<{len(raw) // 4}I", raw))

        asm_path = work / f"{name}.gfx1031.asm"
        asm_lines = verify_llvm_mc_disasm(args.mc, words, asm_path)

        # Splice Lean-emitted raw gfx1031 machine code into carrier cache (0 glslc / 0 ACO!)
        spliced_cache = work / f"cache_{name}"
        splice_info = splice_rdna2_words(tmpl_cache, spliced_cache, words, vgprs=64)

        runs = []
        # Reuse the carrier SPIR-V with this contract’s private RADV cache.
        run_env = dict(
            os.environ,
            MESA_DISK_CACHE_MULTI_FILE="1",
            MESA_SHADER_CACHE_DIR=str(spliced_cache),
        )
        run_env.pop("RADV_DEBUG", None)
        run_env.pop("MESA_SHADER_CACHE_DISABLE", None)

        for nlanes in lane_counts:
            res = subprocess.run(
                [str(runner), "bench", str(spv_path), str(oracle_cases),
                 str(nlanes), str(args.reps), str(item["period_cu_total"])],
                env=run_env,
                capture_output=True,
                text=True,
                check=True,
            )
            metrics = json.loads(res.stdout.strip())
            runs.append(metrics)
            print(
                f"[{name:22s}] lanes={nlanes:7d} dwords={len(words):3d} "
                f"llvm-mc={len(asm_lines):3d} insts | "
                f"lean_emit={item['compile_us']:.1f} us | "
                f"splice={splice_info['splice_ms']:.2f} ms | "
                f"cache_hit={metrics['pipe_cache_hit_ms']:.3f} ms | "
                f"kernel={metrics['kernel_ms']:.5f} ms ({metrics['m_per_s']:.1f} M/s, "
                f"{metrics['gcu_per_s']:.2f} GCU/s) | mismatches={metrics['mismatches']}"
            )

        summary.append({
            "name": name,
            "sbpf_slots": item["sbpf_slots"],
            "compile_us": item["compile_us"],
            "rdna2_dwords": len(words),
            "rdna2_insts": len(asm_lines),
            "asm_file": str(asm_path),
            "splice": splice_info,
            "runs": runs,
        })

    out_json = work / "direct_rdna2_results.json"
    out_json.write_text(json.dumps({"results": summary}, indent=2) + "\n")
    print(f"Saved complete benchmark & parity report to {out_json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
