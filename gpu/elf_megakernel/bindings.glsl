#extension GL_GOOGLE_include_directive : require
#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require
#extension GL_EXT_control_flow_attributes : require
#extension GL_KHR_shader_subgroup_basic : require
#extension GL_KHR_shader_subgroup_arithmetic : require
#extension GL_KHR_shader_subgroup_ballot : require
#extension GL_KHR_shader_subgroup_vote : require
layout(local_size_x=32) in;
layout(push_constant) uniform Config { uint first,count,options,budget; } cfg;
layout(std430,binding=0) readonly buffer Programs {uvec4 cache[];};
layout(std430,binding=1) buffer Bank {uint bank[];};
layout(std430,binding=2) buffer Work {uint scratch[];};
