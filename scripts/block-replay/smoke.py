"""Small standalone regression for ELF text vs rodata and disjoint host input."""
import ctypes as c
import struct
import sys

lib = c.CDLL(sys.argv[1])
ptr, word = c.c_void_p, c.c_uint64
lib.lean_svm_jit_compile_program.argtypes = [c.c_char_p, word, c.POINTER(ptr)]
lib.lean_svm_jit_compile_program.restype = c.c_int64
lib.trjitt_host_exec_program.argtypes = [ptr, ptr]
lib.trjitt_host_exec_program.restype = c.c_int64
lib.lean_svm_jit_program_code_len.argtypes = [ptr]
lib.lean_svm_jit_program_code_len.restype = word
lib.lean_svm_jit_free_program.argtypes = [ptr]
lib.lean_svm_jit_free_program.restype = None


def ins(op, dst=0, src=0):
    return struct.pack('<BBhi', op, dst + 16 * src, 0, 0)


# callx r1, exit, r0 = *(u64 *)r2, r0 += r3, *(u64 *)r4 = r0, exit
code = ins(0x8d, 1) + ins(0x95) + ins(0x79, 0, 2) + ins(0x0f, 0, 3) + ins(0x7b, 4) + ins(0x95)
base = 1 << 32
header = struct.pack('<16sHHIQQQIHHHHHH', b'\x7fELF\x02\x01\x01', 3, 247, 1,
                     base, 64, 0, 3, 64, 56, 2, 0, 0, 0)
ro = struct.pack('<IIQQQQQQ', 1, 4, 176, 0, 0, 8, 8, 8)
text = struct.pack('<IIQQQQQQ', 1, 1, 184, base, base, len(code), len(code), 8)
elf = header + ro + text + struct.pack('<Q', 39) + code
handle = ptr()
assert lib.lean_svm_jit_compile_program(elf, len(elf), c.byref(handle)) == 0
try:
    assert lib.lean_svm_jit_program_code_len(handle) > 0
    assert lib.lean_svm_jit_program_code_len(None) == 0
    ctx_size = lib.trjitt_host_ctx_size()
    assert ctx_size == 0x918
    output = word()
    extra = (word * 4)(4 * base + 4096, 8, c.addressof(output), 0)
    for writable in (1, 0):
        ctx = (word * (ctx_size // 8))()
        ctx[1:5] = [base + 16, 0, 3, extra[0]]
        ctx[10:12] = [2 * base + 4096, 100]
        ctx[0xa8 // 8] = 123
        ctx[0x108 // 8:0x118 // 8] = [c.addressof(extra), 1]
        extra[3] = writable
        output.value = 0
        status = lib.trjitt_host_exec_program(handle, ctx)
        assert ctx[0x68 // 8:0x78 // 8] == [0, 0] and ctx[0xa8 // 8] == 123
        if writable:
            assert (status, ctx[0], ctx[11], output.value) == (0, 42, 94, 42)
        else:
            assert (status, output.value) == (3, 0)
finally:
    lib.lean_svm_jit_free_program(handle)
