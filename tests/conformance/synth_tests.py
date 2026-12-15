"""Cumulative ISA vectors. Each pass preserves the prior pass byte for byte."""

import json
import re
import struct
import sys
from pathlib import Path

import z3 as z

from isa import JCC, LOOKUP, OP

MASK = (1 << 64) - 1
STACK, HEAP = 2 << 32, 3 << 32
PATTERN = 0x91A2B3C4D5E6F708
cases = []


def ins(op, d=0, s=0, off=0, imm=0):
    return struct.pack(
        "<BBhI", OP[op] if isinstance(op, str) else op, d + 16 * s, off, imm & 0xFFFFFFFF
    )


EXIT = ins("EXIT")
MARK = ins("MOV64_IMM", imm=73)


def add(name, body, regs=(), *, version=3, budget=16, words=(), end=True, expect="ok", **meta):
    cases.append(
        dict(
            id=name,
            version=version,
            budget=budget,
            code=list(body + (EXIT if end else b"")),
            regs=[x & MASK for x in regs],
            words=list(words),
            expect=expect,
            **meta,
        )
    )


def solve(variables, *constraints):
    s = z.Solver()
    s.add(*constraints)
    if s.check() != z.sat:
        raise ValueError(constraints)
    m = s.model()
    return [m.eval(v, model_completion=True).as_long() for v in variables]


def alu(name, a, b, *, suffix="", version=3, expect="ok"):
    reg = name.endswith("_REG")
    add(
        name + suffix,
        ins(name, s=int(reg), imm=0 if reg else b),
        [a, b] if reg else [a],
        version=version,
        expect=expect,
    )


def arithmetic():
    for bits in (32, 64):
        a, b = z.BitVecs("a b", bits)
        for op in ["ADD", "SUB", "MUL", "DIV", "OR", "AND", "LSH", "RSH", "MOD", "XOR", "MOV", "ARSH"]:
            for kind in ("IMM", "REG"):
                name = f"{op}{bits}_{kind}"
                # Force a carry, borrow, sign bit, or interesting bit overlap per op.
                goal = {
                    "ADD": z.ULT(a + b, a),
                    "SUB": z.ULT(a, b),
                    "MUL": a * 3 < 0,
                    "DIV": a < 0,
                    "MOD": a < 0,
                    "MOV": b < 0,
                    "AND": a & b != 0,
                    "OR": a | b != a,
                    "XOR": a ^ b < 0,
                    "LSH": a << (bits - 1) != 0,
                    "RSH": a < 0,
                    "ARSH": a < 0,
                }[op]
                if op in ("LSH", "RSH", "ARSH"):
                    rhs = b == (bits - 1 if kind == "IMM" else 2 * bits + 1)
                elif op == "MOV":
                    rhs = b == -3
                else:
                    rhs = b == 3
                x, y = solve([a, b], goal, rhs, a != 0)
                alu(name, x, y)
        add(f"NEG{bits}", ins(f"NEG{bits}"), [1 << (bits - 1)])
        for op in ("DIV", "MOD"):
            # For ALU32 a nonzero high half must not affect the low-word zero test.
            x, y = solve([a, b], a > 0, b == 0)
            alu(f"{op}{bits}_REG", x, y + (1 << bits), suffix=".zero", expect="zero")
            alu(f"{op}{bits}_IMM", x, 0, suffix=".invalid", expect="reject")
        alu(f"LSH{bits}_IMM", 1, bits, suffix=".invalid", expect="reject")
    for op in ("LE", "BE"):
        for size in (16, 32, 64):
            add(f"{op}.{size}", ins(op, imm=size), [PATTERN])
    add("BE.invalid", ins("BE", imm=8), expect="reject")
    a, b = z.BitVecs("a b", 64)
    x, y = solve([a, b], a < 0, a == -a, b == -1)
    alu("SDIV64_REG", x, y, version=2, expect="overflow", suffix=".overflow")


def branch(name):
    cond, width, form = re.fullmatch(r"J(\w+?)(32|64)_(IMM|REG)", name).groups()
    bits = int(width)
    a, b = z.BitVecs("a b", bits)
    pred = {
        "EQ": a == b,
        "NE": a != b,
        "SET": (a & b) != 0,
        "GT": z.UGT(a, b),
        "GE": z.UGE(a, b),
        "LT": z.ULT(a, b),
        "LE": z.ULE(a, b),
        "SGT": a > b,
        "SGE": a >= b,
        "SLT": a < b,
        "SLE": a <= b,
    }[cond]
    imm = form == "IMM"
    for taken in (False, True):
        goals = [pred == taken]
        if cond not in ("EQ", "NE", "SET"):
            goals.append((a < 0) != (b < 0))  # signed and unsigned order disagree
        if imm and bits == 64:
            goals.append(b == z.SignExt(32, z.Extract(31, 0, b)))
        x, y = solve([a, b], *goals)
        if bits == 32:
            x |= 0x8765432100000000
        add(
            f"{name}.{int(taken)}",
            ins(name, 1, 0 if imm else 2, 1, y if imm else 0) + MARK,
            [0, x] if imm else [0, x, y],
            taken=taken,
        )


def memory(width, version):
    tag = f"{width}B" if version == 2 else {1: "B", 2: "H", 4: "W", 8: "DW"}[width]
    off = z.Int("off")
    # Place the access at the end of a watched word, inside the heap.
    (delta,) = solve([off], off >= 0, off + width == 8)
    for op in (f"LD_{tag}_REG", f"ST_{tag}_REG", f"ST_{tag}_IMM"):
        load = op.startswith("LD")
        store_reg = op.endswith("REG") and not load
        body = ins(
            op,
            0 if load else 1,
            1 if load else 2 if store_reg else 0,
            delta,
            -2 if op.endswith("IMM") else 0,
        )
        add(op, body, [0, HEAP, 0x123456789ABCDEF0], version=version, words=[(HEAP, PATTERN)])


def baseline():
    arithmetic()
    for name in sorted(JCC):
        if "64_REG" in name:
            branch(name)
    memory(8, 3)
    for v in (0, 3):
        add(f"frame.v{v}", ins("LD_DW_REG", 0, 10, -8), version=v, words=[(STACK + 4088, PATTERN)])
        add(f"fixed-r10.v{v}", ins("ADD64_IMM", 10, imm=-64), version=v, expect="reject")
    for n in range(3):
        add(f"budget.{n}", MARK, budget=n, expect="ok" if n == 2 else "budget")
    add("invalid.dst", ins("MOV64_IMM", d=11), expect="reject")
    add("invalid.src", ins("ADD64_REG", s=11), expect="reject")
    add("invalid.jump", ins("JA", off=1), expect="reject")
    add("invalid.opcode", ins(0xFF), expect="reject")


def pqr():
    # Signed quotient truncation vs floor, unsigned high-bit immediates, wide products.
    for bits in (32, 64):
        a, b = z.BitVecs("a b", bits)
        ops = ["LMUL", "UDIV", "UREM", "SDIV", "SREM"]
        if bits == 64:
            ops += ["SHMUL", "UHMUL"]
        for op in ops:
            for form in ("REG", "IMM"):
                name = f"{op}{bits}_{form}"
                if op.startswith("S"):
                    x, y = solve([a, b], a < -4, a >= -13, b == 3, z.SRem(a, b) != 0)
                else:
                    x, y = solve(
                        [a, b], a < 0, a != -1, b == -3, z.UGT(a, 0xFFFFFFFF - 4 if bits == 64 else 123)
                    )
                alu(name, x, y, version=2)
                if op.endswith(("DIV", "REM")):
                    if form == "REG":
                        alu(name, x, 0, version=2, suffix=".zero", expect="zero")
                    else:
                        alu(name, x, 0, version=2, suffix=".invalid", expect="reject")
                    if op.startswith("S") and name != "SDIV64_REG":
                        lo, neg = solve([a, b], a < 0, a + a == 0, b + 1 == 0)
                        alu(name, lo, neg, suffix=".overflow", version=2, expect="overflow")
        alu(f"SUB{bits}_IMM", 9, 2, suffix=".v2", version=2)
    alu("MOV32_REG", 0, 0x80000000, suffix=".v2", version=2)
    alu("HOR64_IMM", 0xABCDEF, 0x87654321, version=2)


def frames():
    # Direct calls use the V3 relative ABI. CALL_REG uses different fields across versions.
    callee = ins("MOV64_REG", 0, 10) + ins("MOV64_IMM", 6, imm=99) + EXIT
    for v in range(4):
        target = (1 << 32) + 2 * 8
        call = ins("CALL_REG", d=int(v == 3), s=int(v == 2), imm=int(v < 2))
        add(f"callx.v{v}", call + EXIT + callee, [0, target, 0, 0, 0, 0, 17], version=v, end=False)
    call = ins("CALL_IMM", s=1, imm=1)
    add("local.frame", call + EXIT + callee, [0, 0, 0, 0, 0, 0, 17], end=False)
    # Two alternating internal calls reach depth 64, without an implicit self-label.
    add("local.depth", call + EXIT + ins("CALL_IMM", s=1, imm=-3), budget=65, expect="depth")
    for v in (1, 2):
        bump = z.Int("bump")
        (aligned,) = solve([bump], bump < 0, bump >= -96, bump % 64 == 0)
        (unaligned,) = solve([bump], bump < 0, bump >= -96, bump % 64 != 0)
        add(f"manual.v{v}", ins("ADD64_IMM", 10, imm=aligned), version=v)
        add(f"manual.invalid.v{v}", ins("ADD64_IMM", 10, imm=unaligned), version=v, expect="reject")
    for v in (0, 3):
        add(
            f"stack.store.v{v}",
            ins("ST_DW_REG", 10, 1, -8) + ins("LD_DW_REG", 0, 10, -8),
            [0, PATTERN],
            words=[(STACK + 4088, 0)],
            version=v,
        )


def refine(summary):
    missing = set(summary["uncovered"])
    for name in sorted(missing & JCC):
        branch(name)
    for width in (1, 2, 4, 8):
        memory(width, 2)
        if width != 8:
            memory(width, 3)
    pqr()
    frames()
    # Loads/stores starting inside the heap, either ending exactly there or one byte past.
    offset = z.Int("offset")
    for excess in (0, 1):
        (delta,) = solve([offset], offset >= 0, offset < 32768, offset + 8 == 32768 + excess)
        for op in ("LD_DW_REG", "ST_DW_REG"):
            load = op.startswith("LD")
            add(
                f"{op}.boundary.{excess}",
                ins(op, 0 if load else 1, 1 if load else 2, delta),
                [0, HEAP, PATTERN],
                words=[(HEAP + 32760, 1234)],
                expect="access" if excess else "ok",
            )
    add(
        "unaligned",
        ins("ST_W_REG", 1, 2, 5) + ins("LD_W_REG", 0, 1, 5),
        [0, HEAP, PATTERN],
        words=[(HEAP, 0), (HEAP + 8, MASK)],
    )
    add("jump", ins("JA", off=1) + MARK)
    wide = ins("LD_DW_IMM", imm=PATTERN) + ins(0, imm=PATTERN >> 32)
    for n in (1, 2):
        add(f"wide.{n}", wide, budget=n, expect="ok" if n == 2 else "budget")
    add("falloff", MARK, end=False, expect="overrun")
    add("meter.loop", ins("JA", off=-1), budget=7, expect="budget")
    # Remaining validation classes in RequisiteVerifier, plus explicit version gates.
    for name, body in [
        ("truncated", wide[:8]),
        ("incomplete", wide[:8] + EXIT),
        ("middle", ins("JA", off=1) + wide + EXIT),
        ("length", EXIT[:7]),
        ("empty", b""),
        ("callx", ins("CALL_REG", 10)),
        ("shift.negative", ins("RSH64_IMM", imm=-1)),
    ]:
        add("invalid." + name, body, end=False, expect="reject")
    for name, body, v in [
        ("lddw", wide, 2),
        ("neg32", ins("NEG32"), 2),
        ("le", ins("LE", imm=16), 2),
        ("jmp32", ins("JEQ32_IMM"), 0),
    ]:
        add("gated." + name, body, version=v, expect="reject")
    # Test the explicit versioned decode claim in Trjitt/Sbpf.lean:459.
    add("exit.v3", EXIT, end=False)
    for v in range(4):
        add(f"return.v{v}", ins(0x9D), version=v, end=False, expect="reject")


def version_matrix():
    # Reuse successful single-operation fixtures, keyed by mnemonic (not byte,
    # since PQR and memory encodings overlap other versions' instructions).
    templates = {}
    for c in cases:
        if c["expect"] == "ok":
            name = LOOKUP[c["version"], c["code"][0]]
            templates.setdefault((name, c.get("taken")), c)
    measured = json.loads(Path("out/2/summary.json").read_text())
    for v, names in enumerate(measured["missing_by_version"]):
        for name in names:
            for outcome in ((False, True) if name in JCC else (None,)):
                src = templates[name, outcome]
                copy = dict(src, id=f"matrix.v{v}.{src['id']}", version=v)
                if name == "CALL_IMM":
                    # Legacy Rust uses a registry key. Put the same callee at
                    # the relative slot described by the Lean text format.
                    assert v < 3 and src["id"] == "local.frame"
                    copy["legacy_call"] = True
                cases.append(copy)


def mapped_words():
    # Exercise both Rust mapping implementations with the same guest layout.
    # Multi-byte operations straddle watched words inside a single allocation.
    off = z.Int("offset")
    for width, legacy in [(1, "B"), (2, "H"), (4, "W"), (8, "DW")]:
        (delta,) = solve([off], off + width <= 16, off >= 0,
                         off + width == 8 + width // 2 + int(width > 2))
        for v in range(4):
            tag = f"{width}B" if v == 2 else legacy
            for base, area in [(HEAP, "heap"), (STACK + 256, "stack"), (0, "rodata")]:
                if base == 0 and v != 3:
                    continue
                words = [(base, PATTERN), (base + 8, MASK ^ PATTERN)]
                body = ins(f"LD_{tag}_REG", 0, 1, delta)
                mask = (1 << (8 * width)) - 1
                if base:
                    body = ins(f"ST_{tag}_REG", 1, 2, delta) + body
                    expected = 0xF00123456789ABCD & mask
                else:
                    expected = ((PATTERN | ((MASK ^ PATTERN) << 64)) >> (8 * delta)) & mask
                name = f"mapped.v{v}.{area}.{width}"
                for aligned in (False, True):
                    add(name + (".aligned" if aligned else ""), body,
                        [0, base, 0xF00123456789ABCD], version=v, words=words,
                        aligned=aligned, expected_r0=expected)


def call_sequences():
    forward = ins("CALL_IMM", s=1, imm=1)
    backward = ins("CALL_IMM", s=1, imm=-3)
    for v in range(4):
        indirect = ins("CALL_REG", d=int(v == 3), s=int(v == 2), imm=int(v < 2))
        add(f"indirect.depth.v{v}", indirect, [0, 1 << 32], version=v, budget=65,
            expect="depth")
        if v < 3:
            add(f"local.depth.v{v}", forward + EXIT + backward, version=v,
                budget=65, expect="depth", legacy_call=True)
        for name, call in [("relative", forward), ("indirect", indirect)]:
            for budget in range(1, 5):
                add(f"meter.v{v}.{name}.{budget}", call + EXIT + MARK,
                    [0, (1 << 32) + 16], version=v, budget=budget,
                    legacy_call=v < 3 and name == "relative",
                    expect="ok" if budget == 4 else "budget")
        log = ins("CALL_IMM", imm=0x5C2A3178)
        units = ins("CALL_IMM", imm=0x52BA5096)
        for count, body in [(1, log), (2, log + units)]:
            add(f"builtin.log{count}.v{v}", body, [5, 11, 22, 33, 44, 55],
                version=v, budget=101*count+1, syscalls=True, syscall_cu=100*count,
                expected_r0=0)
        add(f"builtin.abort.v{v}", ins("CALL_IMM", imm=0xB6FC1A11), version=v,
            syscalls=True, expect="syscall")


def write(path, rows):
    with path.open("w") as f:
        for r in rows:
            print(json.dumps(r, separators=(",", ":")), file=f)


if __name__ == "__main__":
    iteration = int(sys.argv[1])
    baseline()
    if iteration >= 2:
        refine(json.loads(Path("out/1/summary.json").read_text()))
    if iteration >= 3:
        version_matrix()
    if iteration >= 4:
        mapped_words()
    if iteration >= 5:
        call_sequences()
    if iteration > 1:
        prev = Path(f"out/{iteration-1}/cases.jsonl").read_text().splitlines()
        assert json.loads(json.dumps(cases[:len(prev)])) == list(map(json.loads, prev))
    assert len(cases) == len({x["id"] for x in cases})
    assert len(cases) == len(
        {json.dumps([r[k] for k in ("code", "version", "budget", "words", "regs")] +
                    [r.get("aligned", False)]) for r in cases}
    )
    write(Path(f"out/{iteration}/cases.jsonl"), cases)
