#!/usr/bin/env python3
"""Direct structured lowering for the benchmark's verified v3 text.

Recognize single-entry loops with a JA latch. Duplicate forward tails,
including error exits. Reject other cycles and unknown reachable opcodes.
"""
import hashlib
import struct
import sys
from pathlib import Path

SLOT = struct.Struct("<BBhi")
PIN = "75df0a68b74f59f6d97d6bc7b9f6d530d66362be63840eb53251f362946405f4"


def market_text(path):
    elf = path.read_bytes()
    if hashlib.sha256(elf).hexdigest() != PIN:
        raise ValueError("market image differs from corpus/mainnet.sha256")
    shoff, flags = struct.unpack_from("<QI", elf, 40)
    entry, = struct.unpack_from("<Q", elf, 24)
    addr, offset, size = struct.unpack_from("<QQQ", elf, shoff + 64 + 16)
    assert entry == addr and flags == 3
    return elf[offset:offset + size]


def fee_text():
    # Fee per round depends on the low bits of the current balance.
    # Each round commits its result before the next budget check.
    slots = [
        (0x79, 0x10, 0, 0), (0x61, 0x12, 8, 0),
        (0x16, 2, 10, 0), (0xbf, 3, 0, 0), (0x57, 3, 0, 3),
        (0x15, 3, 2, 0), (0x17, 0, 0, 3), (0x05, 0, 1, 0),
        (0x17, 0, 0, 1), (0x7b, 1, 0, 0), (0x14, 2, 0, 1),
        (0xa7, 0, 0, 9), (0x05, 0, -11, 0), (0x95, 0, 0, 0),
    ]
    return b"".join(SLOT.pack(*slot) for slot in slots)


class Emitter:
    def __init__(self, text):
        self.ops = list(SLOT.iter_unpack(text))
        self.functions = {}
        self.locals = set()

    def function(self, start):
        name = f"fn{start}"
        if start in self.functions:
            if self.functions[start] is None:
                raise ValueError("recursive call")
            return name
        self.functions[start] = None
        lines = []

        def visit(pc, indent, seen, loop=None):
            def emit(s):
                lines.append("    " * indent + s)

            while True:
                if loop and pc == loop[1] + 1:
                    emit("break;")
                    return
                if pc in seen or not 0 <= pc < len(self.ops):
                    raise ValueError(f"unstructured edge to {pc}")
                op, regs, off, imm = self.ops[pc]
                d, s = regs & 15, regs >> 4
                a, b = f"r{d}", f"r{s}"
                if op in (0x15, 0x16, 0x35) and off > 0:
                    latch = pc + off
                    if self.ops[latch][:3] == (5, 0, -off-1) and not loop:
                        emit("for (;;) {")
                        visit(pc, indent+1, seen, (pc, latch))
                        emit("}")
                        pc = latch + 1
                        continue
                seen = seen | {pc}
                emit(f"if (!charge()) return; // slot {pc}")
                if op == 0x95:
                    emit("return;")
                    return
                if op == 0x85:
                    if s == 0:
                        emit("code = 7; return;")
                        return
                    if s != 1:
                        raise ValueError("bad call")
                    target = self.function(pc + 1 + imm)
                    emit("{")
                    emit("    uint64_t a6=r6, a7=r7, a8=r8, a9=r9, fp=r10;")
                    emit(f"    r10+=4096ul; {target}();")
                    emit("    if (code!=running) return;")
                    emit("    r6=a6; r7=a7; r8=a8; r9=a9; r10=fp;")
                    emit("}")
                elif op == 0x05:
                    if loop and pc == loop[1]:
                        emit("continue;")
                        return
                    pc += off+1
                    continue
                elif op in (0x15, 0x16, 0x35):
                    lhs = f"uint({a})" if op == 0x16 else a
                    rel = ">=" if op == 0x35 else "=="
                    emit(f"if ({lhs} {rel} {imm}ul) {{")
                    visit(pc+1+off, indent+1, seen, loop)
                    emit("}")
                elif op == 0x18:
                    hi = self.ops[pc+1][3]
                    literal = ((hi & 0xffffffff) << 32) | (imm & 0xffffffff)
                    emit(f"{a}={literal}ul;")
                    pc += 1
                elif op in (0x79, 0x7b, 0x61, 0x71):
                    store = op == 0x7b
                    width = {0x61: 4, 0x71: 1}.get(op, 8)
                    base = a if store else b
                    if base == "r10" and start == 0 and -4096 <= off < 0 and off % 8 == 0 and width == 8:
                        # The pinned entry uses only disjoint full-width spills.
                        tmp = f"slot{-off}"
                        self.locals.add(tmp)
                        emit(f"{tmp}={b};" if store else f"{a}={tmp};")
                    else:
                        addr = f"{base}+{off & ((1<<64)-1)}ul"
                        if store:
                            emit(f"memoryOp({addr},8u,true,{b},code);")
                            emit("if (code!=running) return;")
                        else:
                            emit(f"{{ uint64_t x=memoryOp({addr},{width}u,false,0ul,code);")
                            emit(f"  if (code!=running) return; {a}=x; }}")
                elif op == 0xbf:
                    emit(f"{a}={b};")
                elif op == 0x0f:
                    emit(f"{a}+={b};")
                elif op in (7, 0x17, 0x57, 0xa7, 0xb7):
                    sign = {7: '+=', 0x17: '-=', 0x57: '&=', 0xa7: '^=', 0xb7: '='}[op]
                    emit(f"{a}{sign}{imm & ((1<<64)-1)}ul;")
                elif op == 0x14:
                    emit(f"{a}=uint64_t(int64_t(int(uint({a})-{imm}u)));")
                else:
                    raise ValueError(f"no lowering for {op:#x} at {pc}")
                pc += 1

        visit(start, 1, set())
        self.functions[start] = f"void {name}() {{\n" + "\n".join(lines) + "\n}"
        return name

    def shader(self, entry):
        name = self.function(entry)
        declarations = ", ".join([f"r{i}" for i in range(11)] + sorted(self.locals))
        bodies = "\n".join(reversed(self.functions.values()))
        return f"""#version 460
#extension GL_GOOGLE_include_directive : require
#include "common.glsl"
uint64_t {declarations};
int64_t cu;
uint code;
bool charge() {{
    if (cu<=0) {{ code=1; return false; }}
    cu--;
    return true;
}}
{bodies}
void main() {{
    r0=r3=r4=r5=r6=r7=r8=r9=0ul;
    r1=inputBase; r2=inputBase+112ul; r10=stackBase+4096ul;
    cu=int64_t(readPair(inputWords));
    code=running;
    {name}();
    finish(code==running ? 0u : code,r0,cu);
}}
"""


if __name__ == "__main__":
    out = Path(sys.argv[1])
    market = market_text(Path("corpus/mainnet/lean_proof_market.so"))
    for label, code, entry in [("market", market, 0), ("helper", market, 777),
                               ("fee", fee_text(), 0)]:
        (out / f"{label}.bin").write_bytes(code)
        (out / f"{label}.comp").write_text(Emitter(code).shader(entry))
