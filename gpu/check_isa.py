#!/usr/bin/env python3
"""Capture fresh pipelines or audit saved RADV logs, one stage per check."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def run(*args, stdin=None, **kw):
    res = subprocess.run(args, text=True, input=stdin, capture_output=True, **kw)
    if res.returncode or res.stderr:
        raise RuntimeError(f"{args}: {res.stdout[-300:]} {res.stderr[-500:]}")
    return res.stdout


def extract(args, name, entry):
    out = args.out
    stem = out / f"{name}-{args.width}"
    log = stem.with_suffix(".log")
    engines = ["naive", "masked", name]
    if not args.saved:
        with log.open("w") as f:
            subprocess.run([out / "run", name, "262144", args.width, "1",
                            out / f"{name}.bin", str(entry), out / f"{name}.cases",
                            *(out / f"{e}.spv" for e in engines)],
                           check=True, stderr=f, env=dict(os.environ,
                           MESA_SHADER_CACHE_DISABLE="true", RADV_DEBUG="shaders,shaderstats"))
    plan = dict(graph=name, workgroupSize=128,
                stages=[dict(file=e, threads=262144) for e in engines])
    meta = stem.with_suffix(".json")
    meta.write_text(json.dumps(plan))
    dump = stem.with_suffix(".isa")
    run(sys.executable, args.tools / "isa_extract.py", log, meta, dump, "gfx1031")
    records = dump.read_text().split("## stage ")[1:]
    if len(records) != len(engines):
        raise ValueError("missing shader")
    for engine, block in zip(engines, records):
        yield engine, "## stage 0 " + block.split(" ", 1)[1]


def canonical(text):
    if text.startswith("<unrendered "):
        return text.split()[1].lower()
    return re.sub(r'_(e32|e64|dpp|sdwa)$', '', text.split()[0])


def mask32(line):
    """Adapt only predicate operands of the reference 64-lane printer."""
    op, _, rest = line.partition(" ")
    if op.startswith("v_cmp_"):
        masks = [0]
    elif op.startswith(("v_add_co_", "v_sub_co_")):
        masks = [1, -1] if "_ci_" in op else [1]
    elif op.startswith("v_cndmask_"):
        masks = [-1]
    else:
        return line
    operands = rest.split(", ")
    for i in masks:
        pair = re.fullmatch(r"s\[(\d+):(\d+)\]", operands[i])
        if pair and int(pair[2]) == int(pair[1])+1:
            operands[i] = "s" + pair[1]
        elif operands[i] == "vcc":
            operands[i] = "vcc_lo"
    return op + " " + ", ".join(operands)


def audit(args, engine, block):
    prefix = args.out / f"isa-{engine}-{args.width}"
    dump = prefix.with_suffix(".txt")
    dump.write_text(block)
    lines = [l.split("\t; ")[0].strip() for l in block.splitlines() if l.startswith("\t")]
    if not lines or not any(l.startswith("s_endpgm") for l in lines):
        raise ValueError("empty or incomplete ISA")
    raw = run(sys.executable, args.tools / "isa_words.py", dump)
    options = [args.mc, "--disassemble", "--triple=amdgcn", "--mcpu=gfx1031"]
    if args.mattr:
        options.append("--mattr=" + args.mattr)
    # LLVM must reproduce the actual words, including all operand modifiers.
    listing = run(*options, "--show-encoding", stdin=raw)
    raw_lines = raw.splitlines()
    mc = []
    for row in listing.splitlines():
        if not row.strip() or row.lstrip().startswith("."):
            continue
        op, encoding = row.strip().split("; encoding: [")
        if encoding[:-1].split(",") != raw_lines[len(mc)].split():
            raise ValueError(f"{engine}: LLVM byte mismatch at {len(mc)}")
        mc.append(op.strip())
    prefix.with_suffix(".llvm").write_text("\n".join(mc)+"\n")
    if len(mc) != len(lines):
        raise ValueError(f"{engine}: LLVM length mismatch")
    if not args.checker:
        print(block.splitlines()[0], "LLVM", len(mc))
        return
    decoded = run(args.checker, "decode", dump).splitlines()
    prefix.with_suffix(".decoded").write_text("\n".join(decoded)+"\n")
    if len(decoded) != len(lines) or any(t.startswith(("<width", "<undecoded")) for t in decoded):
        raise ValueError(f"{engine}: decode failed or width disagrees")
    diff = [(i, a, b) for i, (a, b) in enumerate(zip(mc, decoded)) if a != b]
    bad = [t for t in diff if canonical(t[1]) != canonical(t[2])]
    print(f"{engine}-{args.width}  XML widths {len(decoded)}, LLVM identical text "
          f"{len(decoded)-len(diff)}, mnemonic mismatches {len(bad)}", flush=True)
    if bad:
        raise ValueError(bad[:3])
    unresolved = []
    for i, llvm, xml in diff:
        if xml.startswith(("<unrendered V_MIN_U32 in VOP2_VOP_DPP16>",
                           "<unrendered V_CMP_EQ_I32 in VOPC_VOP_SDWA_SDST_ENC>",
                           "<unrendered V_CMPX_EQ_I32 in VOPC_VOP_SDWA_SDST_ENC>")):
            unresolved.append(i)
            continue
        adapted = mask32(xml) if args.width == "32" else xml
        if llvm == adapted:
            continue
        # The renderer loses the distinction between an inline negative
        # integer and NEG applied to positive one. Count this as a gap.
        if (llvm.startswith("v_cmp_class_f32_e64 ") and "neg(1)" in llvm and
                llvm.replace("neg(1)", "-1") == adapted):
            unresolved.append(i)
            continue
        raise ValueError(f"{engine} operand mismatch at {i}: {llvm} vs {xml}")
    print("  operand rendering gaps at indices", unresolved)
    result = run(args.checker, "waitcnt", dump)
    if "1 stages:" not in result:
        raise ValueError(result)
    print(result.strip())
    # Require an actual load hazard on the same formerly accepted stream.
    # The CLI also exits zero for malformed mutations, which do not count.
    tests = [("vmcnt", "vector load"), ("lgkmcnt", "scalar load")]
    if engine == "masked":
        tests.append(("lgkmcnt", "LDS read"))
    for counter, hazard in tests:
        for i, op in enumerate(lines):
            if hazard == "LDS read" and not lines[i-1].startswith("ds_read"):
                continue
            if op.startswith("s_waitcnt ") and counter in op:
                test = subprocess.run([args.checker, "waitcnt", dump, "--nop", f"0:{i}"],
                                      capture_output=True, text=True)
                if (test.returncode == 0 and hazard + " to it is outstanding" in test.stdout and
                        f"at 0:{i} refused:" in test.stdout):
                    print(test.stdout.strip())
                    break
        else:
            raise ValueError(f"{engine}: no detected {counter} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(".lake/gpu"))
    parser.add_argument("--tools", type=Path, required=True, help="obend hardware/gpu directory")
    parser.add_argument("--checker", help="obend-rdna2 executable (omit for LLVM only)")
    parser.add_argument("--mc", default="llvm-mc-19")
    parser.add_argument("--width", default="32", choices=["32", "64"])
    parser.add_argument("--mattr")
    parser.add_argument("--saved", action="store_true")
    args = parser.parse_args()
    stages = {}
    for case, pc in [("market", 0), ("helper", 777), ("fee", 0)]:
        for engine, block in extract(args, case, pc):
            if stages.setdefault(engine, block) != block:
                raise ValueError(f"{engine} differs across runs")
    failures = []
    for engine, block in stages.items():
        try:
            audit(args, engine, block)
        except (ValueError, RuntimeError) as problem:
            failures.append(str(problem))
    if failures:
        raise SystemExit("\n".join(failures))


if __name__ == "__main__":
    main()
