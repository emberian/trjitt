#!/usr/bin/env python3
"""Run both execution stages against the same preverified SVMPROD1 files."""

import argparse
import csv
import os
from pathlib import Path
import subprocess

# SHA-256 of all pair-local account keys, owners, lamports and data in wire order.
# Independently checked against the GPU workload's reference implementation.
EXPECTED = {
    "W1": ("90fce4e9384ced77a413f0a4d3994a5a438910269c3639466ccf78bc235f555f", 32000),
    "W2": ("c0744ae486257ec06f0cbe6e3abf42091d43d9b971564a01420052ba2a2f2097", 40000),
}
MODES = {"stock": -1, "quick": 2, "compact": 4, "lazy": 1, "full": 0}


def run(cmd, env, log):
    with log.open("w") as out:
        subprocess.run(cmd, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)
    return log.read_text().splitlines()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--agave", default="target/release/litesvm-prod-bench")
    p.add_argument("--fd", default="target/fd-producer")
    p.add_argument("--corpus", default="../../corpus/mainnet")
    p.add_argument("--router", default="target/sbf/cpi_router.so")
    p.add_argument("--trjitt-lib", type=Path, default=Path("../../.lake/build/lib/libleansvm_jit.so"))
    p.add_argument("--out", type=Path, default=Path("target/producer-results"))
    p.add_argument("--bench-mode", help="optional isolated-core launcher for 1T")
    p.add_argument("--cpu", default="1")
    p.add_argument("--cpus", default="4-11")
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--threads", type=int, nargs="+", choices=[1, 8], default=[1, 8])
    args = p.parse_args()
    if args.repeat < 1 or args.repeat % 2 == 0:
        p.error("--repeat must be positive and odd")

    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    lib = args.trjitt_lib.resolve(strict=True)
    env = dict(os.environ, TRJITT_LIB=str(lib), SBPF_JIT_BACKEND="agave", TRJITT_STATS="1",
               FD_LOG_PATH="")
    env["LD_LIBRARY_PATH"] = os.pathsep.join(filter(None, (str(lib.parent), env.get("LD_LIBRARY_PATH"))))
    env.pop("TRJITT_THREADS", None)
    multi = ["taskset", "-c", args.cpus]
    single = ([args.bench_mode, "exec", "--cpu", args.cpu, "--"] if args.bench_mode
              else ["taskset", "-c", args.cpu])
    lines = run([*multi, args.agave, "producer", "prepare", args.corpus, args.router, "94", out],
                env, out / "verify.log")
    for line in lines:
        if line.startswith("sigverify,"):
            print(line, flush=True)

    with (out / "producer.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["workload", "runtime", "threads", "mode", "ms", "tps", "p50_ms",
                         "p95_ms", "cu", "state_sha256", "cu_sha256", "calls"])
        for workload, (expected, calls) in EXPECTED.items():
            fixture = out / f"{workload}.bin"
            parity = None
            for threads in args.threads:
                prefix = single if threads == 1 else multi
                for runtime in ("agave", "fd"):
                    modes = list(MODES) if runtime == "agave" else list(MODES)[:-1]
                    samples = {mode: [] for mode in modes}
                    for i in range(args.repeat):
                        for mode in modes:
                            run_env = env.copy()
                            if threads == 1:
                                run_env["TRJITT_THREADS"] = "1"
                            if runtime == "agave":
                                cmd = [args.agave, "producer", fixture, str(threads)]
                                if mode != "stock":
                                    run_env.update(SBPF_JIT_BACKEND="trjitt", TRJITT_OPT_PRESET=mode)
                            else:
                                cmd = [args.fd, fixture, str(threads), str(MODES[mode])]
                            log = out / f"{workload}-{runtime}-{threads}-{mode}-{i}.log"
                            lines = run([*prefix, *cmd], run_env, log)
                            row, = [s.split(",")[1:] for s in lines if s.startswith("producer,")]
                            if parity is None:
                                parity = row[4:]
                            if row[4:] != parity or row[5] != expected or int(row[7]) != calls:
                                raise SystemExit(f"State, CU or VM call mismatch in {log}")
                            samples[mode].append(row)
                    for mode, rows in samples.items():
                        # Retain a single complete stream, including its own latency percentiles.
                        median = sorted(rows, key=lambda r: float(r[0]))[len(rows) // 2]
                        result = [workload, runtime, threads, mode, *median]
                        writer.writerow(result)
                        file.flush()
                        print(",".join(map(str, result)), flush=True)


if __name__ == "__main__":
    main()
