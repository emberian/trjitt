# SPDX-License-Identifier: Apache-2.0
"""Run both compileFor images in Unicorn 2. Run from the repository root.

lake build Trjitt.Backend.SkewImageWitness
bash tests/run_lean.sh tests/SkewImage.lean "$out"
bash tests/run_lean.sh tests/SkewMeter.lean "$out"
python3 tests/skew_image.py "$out"
"""
from pathlib import Path
import struct
import sys

import unicorn as uc
from unicorn import arm64_const as arm, x86_const as x86


CODE, CTX, NATIVE, STACK, TABLE = 0x100000, 0x200000, 0x300000, 0x400000, 0x500000
HEADER, DATA, COPY = 0x501000, 0x502000, 0x503000
TRAMP, STOP = 0x600000, 0x600010
G0, G1 = 0x500000000, 0x500001000


def run(path, budget, visible=0, flags=10, cost=7, witness=True):
    x64 = path.name.startswith("x64-")
    m = uc.Uc(uc.UC_ARCH_X86, uc.UC_MODE_64) if x64 else uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
    code = path.read_bytes()
    m.mem_map(CODE, 0x10000)
    m.mem_write(CODE, code)
    m.mem_protect(CODE, 0x10000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    for base, length in [(CTX, 4096), (NATIVE, 0x10000), (STACK, 4096), (TABLE, 0x4000), (TRAMP, 4096)]:
        m.mem_map(base, length)
    m.mem_write(TRAMP, b"\xc3" if x64 else bytes.fromhex("c0035fd6"))

    def put(addr, fmt, *xs):
        m.mem_write(addr, struct.pack("<" + fmt, *xs))

    def val(addr, fmt="Q"):
        return struct.unpack("<" + fmt, m.mem_read(addr, struct.calcsize("<" + fmt)))[0]

    put(CTX, "11Qq", 0, G0, G1, *([0] * 7), 0x200000010, budget)
    put(CTX + 0x78, "QQ", STACK, 16)
    put(CTX + 0xc8, "QQ", STACK, 16)
    put(CTX + 0xb0, "Q", TRAMP)
    put(CTX + 0x108, "QQ", TABLE, 2)
    put(TABLE, "QQQII", G0, 8, HEADER, 0, 0)
    put(TABLE + 32, "QQQII", G1, visible, DATA, flags, 1)
    put(HEADER, "Q", 7)
    put(DATA, "Q", 11)
    sp = NATIVE + 0xff00
    if x64:
        put(sp - 8, "Q", STOP)
        m.reg_write(x86.UC_X86_REG_RSP, sp - 8)
        m.reg_write(x86.UC_X86_REG_RDI, CTX)
    else:
        m.reg_write(arm.UC_ARM64_REG_SP, sp)
        m.reg_write(arm.UC_ARM64_REG_LR, STOP)
        m.reg_write(arm.UC_ARM64_REG_X0, CTX)

    events = []
    read_touched = 0
    def on_read(_, access, addr, size, value, data):
        if addr in (HEADER, DATA, COPY):
            assert size == 8
            events.append(("header" if addr == HEADER else "data", val(addr)))

    def callback(_, pc, size, data):
        nonlocal read_touched
        assert m.reg_read(x86.UC_X86_REG_RDI if x64 else arm.UC_ARM64_REG_X0) == CTX
        assert val(CTX + 0x60, "I") == 0
        kind = val(CTX + 0x104, "I")
        if kind:
            assert val(CTX + 0xf8) == G1 and val(CTX + 0x100, "I") == 8
            assert val(TABLE + 48) == DATA
            if kind == 1:
                assert val(TABLE + 40) < 8 and val(TABLE + 56, "I") & 8
                read_touched |= 1 << val(TABLE + 60, "I")
                events.append(("open", val(CTX + 0x58, "q")))
                put(TABLE + 40, "Q", 8)
            else:
                assert kind == 2 and flags & 2 and val(TABLE + 40) == 8
                events.append(("cow", val(CTX + 0x58, "q")))
                if x64:
                    m.mem_write(COPY, bytes(m.mem_read(DATA, 8)))
                    put(TABLE + 48, "Q", COPY)
                put(TABLE + 56, "I", (flags & ~3) | 1)
            put(CTX + 0xf8, "QII", 0, 0, 0)
        else:
            assert val(CTX + 0x64, "I") == 0xabcd
            assert val(CTX) == 18 and val(CTX + 24) == 7
            assert val(val(TABLE + 48)) == 18
            cu = val(CTX + 0x58, "q")
            events.append(("syscall", cu))
            put(CTX + 0x58, "q", max(0, cu - 1))
            if cu < 1:
                put(CTX + 0x60, "I", 1)
        if x64:
            for reg in range(x86.UC_X86_REG_XMM0, x86.UC_X86_REG_XMM15 + 1):
                m.reg_write(reg, 0xdeadbeef)
        else:
            m.reg_write(arm.UC_ARM64_REG_X18, 0xdeadbeef)

    m.hook_add(uc.UC_HOOK_MEM_READ, on_read, begin=HEADER, end=COPY + 7)
    m.hook_add(uc.UC_HOOK_CODE, callback, begin=TRAMP, end=TRAMP)
    m.emu_start(CODE, STOP, count=100000)
    assert m.reg_read(x86.UC_X86_REG_RIP if x64 else arm.UC_ARM64_REG_PC) == STOP
    assert m.reg_read(x86.UC_X86_REG_RSP if x64 else arm.UC_ARM64_REG_SP) == sp
    status, cu = val(CTX + 0x60, "I"), val(CTX + 0x58, "q")
    print(path.name, budget, visible, flags, events, "read_touched", read_touched, "exit", status, "cu", cu)
    assert val(HEADER) == 7 and not any(m.mem_read(STACK, 16))
    assert status == (0 if budget >= cost else 1) and cu == max(0, budget - cost)
    if budget >= cost and witness:
        assert val(CTX) == 18 and val(CTX + 0xc0) == 5
        assert val(val(TABLE + 48)) == 18 and val(TABLE + 40) == 8
        if x64:
            assert val(DATA) == 11 and val(TABLE + 48) == COPY
        else:
            assert val(TABLE + 48) == DATA
        assert read_touched == (2 if visible < 8 else 0)
        expected = ["header"] + (["open"] if visible < 8 else []) + ["data", "cow", "syscall"]
        assert [tag for tag, _ in events] == expected
    return events, read_touched


def meter(root, target):
    """One unit pays for the load of account data. The block's debit also holds what follows the load, so the native
    meter is below zero at the load. The guest affords it: the row must open, and the run ends for want of units."""
    for label, budget, tags in [("data", 1, ["open", "data"]), ("data-header", 1, ["open", "data"]),
                                ("header-data", 2, ["header", "open", "data"])]:
        events, touched = run(root / f"{target}-meter-{label}.bin", budget, cost=budget + 1, witness=False)
        assert [tag for tag, _ in events][:len(tags)] == tags and touched == 2
        opened = [cu for tag, cu in events if tag == "open"]
        assert len(opened) == 1
        if target == "x64":
            assert opened[0] < 0
    # no unit for the load: the guest ends before it, whatever the image read ahead
    run(root / f"{target}-meter-data.bin", 0, cost=1, witness=False)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    for target in ("x64", "arm64"):
        meter(root, target)
    for target in ("x64", "arm64"):
        for preset in ("quick", "full"):
            image = root / f"{target}-{preset}.bin"
            for n in (0, 4, 8):
                run(image, 7, n)
            for budget in (0, 1, 2, 3, 4, 5, 6, 9):
                run(image, budget)
