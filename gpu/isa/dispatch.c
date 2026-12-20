// Standalone one-wave Vulkan 1.3 probe. One coherent, in-place SSBO.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <vulkan/vulkan.h>

#define CHECK(x)                                                               \
  do {                                                                         \
    if (!(x)) {                                                                \
      fprintf(stderr, "Failed at %d: %s\n", __LINE__, #x);                     \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
#define VK(x) CHECK((x) == VK_SUCCESS)

int main(int argc, char **argv) {
  CHECK(argc == 2);
  VkInstance instance;
  VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
                           .apiVersion = VK_API_VERSION_1_3};
  VkInstanceCreateInfo ic = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
                             .pApplicationInfo = &app};
  VK(vkCreateInstance(&ic, NULL, &instance));
  VkPhysicalDevice gpu;
  uint32_t n = 1;
  VK(vkEnumeratePhysicalDevices(instance, &n, &gpu));
  CHECK(n == 1);
  VkPhysicalDeviceDriverProperties driver = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
  VkPhysicalDeviceProperties2 props = {
      .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
      .pNext = &driver};
  vkGetPhysicalDeviceProperties2(gpu, &props);
  printf("%s %s\n", props.properties.deviceName, driver.driverInfo);
  CHECK(driver.driverID == VK_DRIVER_ID_MESA_RADV);
  VkQueueFamilyProperties families[32];
  n = 32;
  vkGetPhysicalDeviceQueueFamilyProperties(gpu, &n, families);
  uint32_t family = 0;
  while (family < n && !(families[family].queueFlags & VK_QUEUE_COMPUTE_BIT))
    ++family;
  CHECK(family < n);
  float priority = 1;
  VkDeviceQueueCreateInfo qc = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
                                NULL,
                                0,
                                family,
                                1,
                                &priority};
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
  vkGetDeviceQueue(dev, family, 0, &queue);
  VkBuffer buffer;
  VkBufferCreateInfo bc = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
                           .size = 1024,
                           .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT};
  VK(vkCreateBuffer(dev, &bc, NULL, &buffer));
  VkMemoryRequirements req;
  vkGetBufferMemoryRequirements(dev, buffer, &req);
  VkPhysicalDeviceMemoryProperties mem;
  vkGetPhysicalDeviceMemoryProperties(gpu, &mem);
  unsigned t = 0, flags = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                          VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  while (t < mem.memoryTypeCount &&
         (!(req.memoryTypeBits & (1u << t)) ||
          (mem.memoryTypes[t].propertyFlags & flags) != flags))
    ++t;
  CHECK(t < mem.memoryTypeCount);
  VkMemoryAllocateInfo ma = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL,
                             req.size, t};
  VkDeviceMemory allocation;
  VK(vkAllocateMemory(dev, &ma, NULL, &allocation));
  VK(vkBindBufferMemory(dev, buffer, allocation, 0));
  uint64_t *rows;
  VK(vkMapMemory(dev, allocation, 0, 1024, 0, (void **)&rows));
  VkDescriptorSetLayoutBinding binding = {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                                          1, VK_SHADER_STAGE_COMPUTE_BIT, NULL};
  VkDescriptorSetLayoutCreateInfo sl = {
      VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, 1,
      &binding};
  VkDescriptorSetLayout dl;
  VK(vkCreateDescriptorSetLayout(dev, &sl, NULL, &dl));
  VkDescriptorPoolSize size = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1};
  VkDescriptorPoolCreateInfo pc = {
      VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 1, 1, &size};
  VkDescriptorPool dp;
  VK(vkCreateDescriptorPool(dev, &pc, NULL, &dp));
  VkDescriptorSetAllocateInfo sa = {
      VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, dp, 1, &dl};
  VkDescriptorSet set;
  VK(vkAllocateDescriptorSets(dev, &sa, &set));
  VkDescriptorBufferInfo info = {buffer, 0, 1024};
  VkWriteDescriptorSet wr = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                             .dstSet = set,
                             .descriptorCount = 1,
                             .descriptorType = binding.descriptorType,
                             .pBufferInfo = &info};
  vkUpdateDescriptorSets(dev, 1, &wr, 0, NULL);
  VkPipelineLayoutCreateInfo lc = {
      VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &dl, 0, NULL};
  VkPipelineLayout layout;
  VK(vkCreatePipelineLayout(dev, &lc, NULL, &layout));
  FILE *file = fopen(argv[1], "rb");
  uint32_t words[16384];
  CHECK(file);
  size_t bytes = fread(words, 1, sizeof words, file);
  CHECK(feof(file) && bytes && bytes % 4 == 0);
  fclose(file);
  VkShaderModuleCreateInfo mc = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
                                 NULL, 0, bytes, words};
  VkShaderModule shader;
  VK(vkCreateShaderModule(dev, &mc, NULL, &shader));
  VkPipelineShaderStageRequiredSubgroupSizeCreateInfo subgroup = {
      VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
      NULL, 64};
  VkComputePipelineCreateInfo cp = {
      .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
      .layout = layout,
      .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                .pNext = &subgroup,
                .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                .module = shader,
                .pName = "main"}};
  VkPipeline pipeline;
  VK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cp, NULL, &pipeline));
  VkCommandPoolCreateInfo cc = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
                                NULL, 0, family};
  VkCommandPool pool;
  VK(vkCreateCommandPool(dev, &cc, NULL, &pool));
  VkCommandBufferAllocateInfo ca = {
      VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, pool,
      VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
  VkCommandBuffer cmd;
  VK(vkAllocateCommandBuffers(dev, &ca, &cmd));
  VkCommandBufferBeginInfo begin = {
      .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
  VK(vkBeginCommandBuffer(cmd, &begin));
  vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
  vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1,
                          &set, 0, NULL);
  vkCmdDispatch(cmd, 1, 1, 1);
  VkMemoryBarrier mb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER, NULL,
                        VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
  vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                       VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
  VK(vkEndCommandBuffer(cmd));
  VkSubmitInfo sub = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
                      .commandBufferCount = 1,
                      .pCommandBuffers = &cmd};
  uint64_t s = 1, expected[128];
  for (unsigned k = 0; k < 128; k++) {
    for (unsigned i = 0; i < 128; i += 2) {
      s = s * 6364136223846793005ULL + 1;
      uint64_t x = k == 0 ? 0 : k == 1 ? UINT64_MAX : k == 2 ? (1ULL << 32) : s;
      s = s * 6364136223846793005ULL + 1;
      uint64_t y = k == 2 ? i / 2 : k == 3 && i % 4 ? x : s;
      rows[i] = x;
      rows[i + 1] = expected[i + 1] = y;
      uint64_t z = x;
      if (x >= y) {
        z -= y;
        uint64_t k = z < y ? x : y;
        if (z < y) {
          z ^= x;
          z += y;
        }
        z ^= k;
      }
      expected[i] = z;
    }
    VK(vkQueueSubmit(queue, 1, &sub, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(queue));
    for (unsigned i = 0; i < 128; i++)
      CHECK(rows[i] == expected[i]);
  }
  puts("128 x 64 lanes passed");
  vkDestroyCommandPool(dev, pool, NULL);
  vkDestroyPipeline(dev, pipeline, NULL);
  vkDestroyShaderModule(dev, shader, NULL);
  vkDestroyPipelineLayout(dev, layout, NULL);
  vkDestroyDescriptorPool(dev, dp, NULL);
  vkDestroyDescriptorSetLayout(dev, dl, NULL);
  vkUnmapMemory(dev, allocation);
  vkDestroyBuffer(dev, buffer, NULL);
  vkFreeMemory(dev, allocation, NULL);
  vkDestroyDevice(dev, NULL);
  vkDestroyInstance(instance, NULL);
}
