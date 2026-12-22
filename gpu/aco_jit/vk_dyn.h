#ifndef ACO_VK_DYN_H
#define ACO_VK_DYN_H
/* The Vulkan loader, opened at run time: a program that links the quote library starts on a machine
   without Vulkan, and trjitt_gpu_quote_open says so there. Every entry point the library calls is a
   core 1.3 function, which the loader exports by name for any instance and device. */

#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>
#include "platform.h"

#define VK_FUNCTIONS(X) \
  X(vkAllocateCommandBuffers) \
  X(vkAllocateDescriptorSets) \
  X(vkAllocateMemory) \
  X(vkBeginCommandBuffer) \
  X(vkBindBufferMemory) \
  X(vkCmdBindDescriptorSets) \
  X(vkCmdBindPipeline) \
  X(vkCmdCopyBuffer) \
  X(vkCmdDispatch) \
  X(vkCmdDispatchIndirect) \
  X(vkCmdFillBuffer) \
  X(vkCmdPipelineBarrier) \
  X(vkCmdPushConstants) \
  X(vkCmdResetQueryPool) \
  X(vkCmdUpdateBuffer) \
  X(vkCmdWriteTimestamp) \
  X(vkCreateBuffer) \
  X(vkCreateCommandPool) \
  X(vkCreateComputePipelines) \
  X(vkCreateDescriptorPool) \
  X(vkCreateDescriptorSetLayout) \
  X(vkCreateDevice) \
  X(vkCreateFence) \
  X(vkCreateInstance) \
  X(vkCreatePipelineCache) \
  X(vkCreatePipelineLayout) \
  X(vkCreateQueryPool) \
  X(vkCreateShaderModule) \
  X(vkDestroyBuffer) \
  X(vkDestroyCommandPool) \
  X(vkDestroyDescriptorPool) \
  X(vkDestroyDescriptorSetLayout) \
  X(vkDestroyDevice) \
  X(vkDestroyFence) \
  X(vkDestroyInstance) \
  X(vkDestroyPipeline) \
  X(vkDestroyPipelineCache) \
  X(vkDestroyPipelineLayout) \
  X(vkDestroyQueryPool) \
  X(vkDestroyShaderModule) \
  X(vkDeviceWaitIdle) \
  X(vkEndCommandBuffer) \
  X(vkEnumeratePhysicalDevices) \
  X(vkFreeMemory) \
  X(vkGetBufferMemoryRequirements) \
  X(vkGetDeviceQueue) \
  X(vkGetPhysicalDeviceFeatures2) \
  X(vkGetPhysicalDeviceMemoryProperties) \
  X(vkGetPhysicalDeviceProperties2) \
  X(vkGetPhysicalDeviceQueueFamilyProperties) \
  X(vkGetPipelineCacheData) \
  X(vkGetQueryPoolResults) \
  X(vkMapMemory) \
  X(vkQueueSubmit) \
  X(vkResetFences) \
  X(vkUnmapMemory) \
  X(vkUpdateDescriptorSets) \
  X(vkWaitForFences)

#define X(f) static PFN_##f f;
VK_FUNCTIONS(X)
#undef X

/* NULL, or what is missing. Safe to call from any thread, any number of times. */
static const char *vk_load(void) {
  static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
  static void *lib;
  static const char *missing;
  pthread_mutex_lock(&mu);
  if (!lib) {
    lib = plat_open_library("libvulkan.so.1", "vulkan-1.dll");
    missing = lib ? NULL : "the Vulkan loader is not installed";
#define X(f) if (lib && !(f = (PFN_##f)(uintptr_t)plat_symbol(lib, #f))) missing = "the Vulkan loader lacks " #f;
    VK_FUNCTIONS(X)
#undef X
  }
  const char *r = missing;
  pthread_mutex_unlock(&mu);
  return r;
}

#endif
