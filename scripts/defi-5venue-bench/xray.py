#!/usr/bin/env python3
"""Where does one program's replay time go inside emitted code?

    xray.py PREPARED RECORDS PROGRAM ENGINE OUT [ROUNDS]

PREPARED and RECORDS are as for run.sh; RECORDS may be a venue basket. PROGRAM is a program id
prefix (the runner replays only invocations of programs that start with it) and ENGINE one of
the runner's engine names (Quick, Trjitt, Compact, Agave, ...).

1. `perf record` samples retired user-mode instructions while the runner replays, gated by the
   runner so that only the timed passes of ENGINE are sampled (not loading, compilation or
   the comparison with the recording).
2. The samples are split by module: emitted code (no file backs it), the trjitt library, the
   replay host, libc.
3. The emitted code is read back from a second run of the same process under gdb, with address
   randomization off in both runs so the addresses agree, and the hottest 64-byte lines are
   disassembled with the sample count of every instruction.

Needs Linux, perf with user PMU access, gdb, objdump and setarch. Run it under the same core
pinning as the benchmark. Emitted code of the lazy modes spans several mappings; the dump
covers the mapping that holds the hottest sample.
"""
import collections
import os
import re
import subprocess
import sys
from pathlib import Path


def main():
    prepared, records, program, engine, out = sys.argv[1:6]
    rounds = sys.argv[6] if len(sys.argv) > 6 else "40"
    prepared, out = Path(prepared).resolve(), Path(out)
    out.mkdir(parents=True, exist_ok=True)
    lib = os.environ.get("TRJITT_LIBDIR", str(prepared / "trjitt/.lake/build/lib"))
    env = dict(os.environ, LD_LIBRARY_PATH=lib, TRJITT_LIB=f"{lib}/libleansvm_jit.so",
               SBPF_JIT_BACKEND="trjitt-sem", BLOCK_ENGINES=engine)
    runner = [str(prepared / "bench/target/release/block-replay"), records]

    ctl, send = os.pipe()
    recv, ack = os.pipe()
    data = out / "perf.data"
    subprocess.run(
        ["setarch", "-R", "perf", "record", "-q", "-o", str(data), "-D", "-1",
         "--control", f"fd:{ctl},{ack}", "-e", "instructions:u", "-c", "100003", "--",
         *runner, rounds, program],
        env=dict(env, BLOCK_STAT=engine, PERF_CTL=str(send), PERF_ACK=str(recv)),
        pass_fds=(ctl, send, recv, ack), check=True, stdout=open(out / "record.log", "w"))

    script = subprocess.run(["perf", "script", "-i", str(data), "-F", "ip,dso"],
                            capture_output=True, text=True, check=True).stdout
    modules, ips = collections.Counter(), collections.Counter()
    for line in script.splitlines():
        f = line.split(None, 1)
        if len(f) < 2:
            continue
        dso = f[1].strip("()")
        emitted = dso.startswith("/tmp/perf-") or dso in ("[unknown]", "//anon")
        modules["emitted code" if emitted else os.path.basename(dso)] += 1
        if emitted:
            ips[int(f[0], 16)] += 1
    total = sum(modules.values())
    report = [f"{program} under {engine}: {total} samples of 100,003 retired instructions", ""]
    for name, n in modules.most_common(8):
        report.append(f"{100.0 * n / total:6.2f}%  {name}")
    if not ips:
        (out / "xray.txt").write_text("\n".join(report) + "\n")
        print("\n".join(report))
        return

    hottest = ips.most_common(1)[0][0]
    gdb = subprocess.run(
        ["setarch", "-R", "gdb", "-q", "-batch", "-ex", "set pagination off",
         "-ex", "break native_free", "-ex", "run", "-ex", "info proc mappings", "--args",
         *runner, "1", program],
        env=dict(env, BLOCK_STAT="off"), capture_output=True, text=True).stdout
    span = None
    for line in gdb.splitlines():
        m = re.match(r"\s*(0x[0-9a-f]+)\s+(0x[0-9a-f]+)\s+\S+\s+\S+\s+r-xp\s*$", line)
        if m and int(m[1], 16) <= hottest < int(m[2], 16):
            span = (int(m[1], 16), int(m[2], 16))
    if span is None:
        report.append("\nno anonymous executable mapping holds the hottest sample")
        (out / "xray.txt").write_text("\n".join(report) + "\n")
        print("\n".join(report))
        return
    code = out / "code.bin"
    subprocess.run(
        ["setarch", "-R", "gdb", "-q", "-batch", "-ex", "set pagination off",
         "-ex", "break native_free", "-ex", "run",
         "-ex", f"dump binary memory {code} {span[0]:#x} {span[1]:#x}", "--args",
         *runner, "1", program],
        env=dict(env, BLOCK_STAT="off"), capture_output=True, text=True, check=True)

    emitted = sum(ips.values())
    lines = collections.Counter()
    for ip, n in ips.items():
        lines[ip >> 6] += n
    report += ["", f"emitted code mapping {span[0]:#x}..{span[1]:#x}, {emitted} samples in "
               f"{len(lines)} 64-byte lines; hottest lines:", ""]
    acc = 0
    top = lines.most_common(12)
    for line, n in top:
        acc += n
        report.append(f"  +{(line << 6) - span[0]:#09x}  {100.0 * n / emitted:5.2f}%  cumulative "
                      f"{100.0 * acc / emitted:5.2f}%")
    for line, n in top[:6]:
        # Decode from a sampled address: samples are instruction starts.
        start = min(ip for ip in ips if ip >> 6 == line)
        dis = subprocess.run(
            ["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", f"--adjust-vma={span[0]:#x}",
             f"--start-address={start:#x}", f"--stop-address={(line << 6) + 96:#x}",
             str(code)], capture_output=True, text=True, check=True).stdout
        report += ["", f"line +{(line << 6) - span[0]:#x} ({100.0 * n / emitted:.2f}% of emitted-code samples)"]
        for row in dis.splitlines():
            m = re.match(r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} )+)\s*(.*)", row)
            if m:
                a = int(m[1], 16)
                report.append(f"  {ips.get(a, 0):6d}  +{a - span[0]:#09x}  {m[3]}")
    (out / "xray.txt").write_text("\n".join(report) + "\n")
    print("\n".join(report))


if __name__ == "__main__":
    main()
