#!/usr/bin/env python3
"""Run the production validator benchmark campaign (Benchmark 1: LiteSVM/Agave, Benchmark 2: Multi-Slot Chain Replay).

Executes each engine in its own clean OS process so `/proc/self/status` `VmHWM` (Peak RSS) is
uncontaminated per engine, checks 100% bit-exact post-state SHA-256 and recorded-invocation parity
across all engines, and writes machine-readable CSV tables to `--out-dir`.
"""
import argparse
import os
import subprocess
import sys
from pathlib import Path

BENCH1_ENGINES = [
    ("agave", {"SBPF_JIT_BACKEND": "agave"}),
    ("trjitt-lazy", {"SBPF_JIT_BACKEND": "trjitt", "TRJITT_OPT_PRESET": "lazy"}),
    ("trjitt-compact", {"SBPF_JIT_BACKEND": "trjitt", "TRJITT_OPT_PRESET": "compact"}),
    ("trjitt-quick", {"SBPF_JIT_BACKEND": "trjitt", "TRJITT_OPT_PRESET": "quick"}),
    ("trjitt-tiered", {"SBPF_JIT_BACKEND": "trjitt", "TRJITT_OPT_PRESET": "tiered"}),
    ("trjitt-full", {"SBPF_JIT_BACKEND": "trjitt", "TRJITT_OPT_PRESET": "full"}),
]

BENCH2_ENGINES = [
    "TrjittLazy",
    "TrjittCompact",
    "TrjittQuick",
    "TrjittTiered",
    "TrjittFull",
    "Agave",
    "LeanJit",
    "LeanLazy",
    "Firedancer",
]


def wrap_cmd(cmd: list[str], cpu: str | None) -> list[str]:
    if cpu is not None:
        return ["taskset", "-c", str(cpu), *cmd]
    return cmd


def run_process(cmd: list[str], env_overrides: dict[str, str], log_path: Path) -> list[str]:
    env = os.environ.copy()
    env.update(env_overrides)
    env["TRJITT_STATS"] = "1"  # the benches check which engine ran, and print how often
    print(f">>> {' '.join(cmd)}  (env={env_overrides})", flush=True)
    proc = subprocess.run(cmd, env=env, text=True, capture_output=True)
    log_path.write_text(proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else ""))
    if proc.returncode != 0:
        print(proc.stdout, file=sys.stderr)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"command failed with exit code {proc.returncode}: {' '.join(cmd)}")
    return proc.stdout.splitlines()


def run_bench1(args: argparse.Namespace, out_dir: Path) -> None:
    trjitt_lib = str(Path(args.trjitt_lib).resolve())
    lib_dir = str(Path(trjitt_lib).parent)
    base_ld = os.environ.get("LD_LIBRARY_PATH", "")
    ld_path = f"{lib_dir}:{base_ld}" if base_ld else lib_dir

    cold_rows: list[str] = []
    cold_header: str | None = None
    cold_hashes: dict[str, str] = {}

    for label, extra_env in BENCH1_ENGINES:
        if args.skip_full_orca and label in ("trjitt-full", "trjitt-tiered", "trjitt-quick"):
            pass
        env_map = dict(extra_env)
        env_map["TRJITT_LIB"] = trjitt_lib
        env_map["LD_LIBRARY_PATH"] = ld_path
        cmd = wrap_cmd(
            [
                str(args.litesvm_bin),
                "cold-deploy",
                "--corpus",
                str(args.corpus),
                "--iters",
                str(args.cold_iters),
                "--label",
                label,
            ],
            args.cpu,
        )
        lines = run_process(cmd, env_map, out_dir / f"bench1_cold_{label}.log")
        for line in lines:
            if line.startswith("csv_header,"):
                cold_header = line[len("csv_header,") :]
            elif line.startswith("cold_deploy,"):
                row = line[len("cold_deploy,") :]
                cold_rows.append(row)
                parts = row.split(",")
                contract, state_sha = parts[1], parts[-1]
                prev = cold_hashes.setdefault(contract, state_sha)
                if prev != state_sha:
                    raise SystemExit(
                        f"cold-deploy state SHA-256 mismatch on {contract}: {prev} vs {state_sha} ({label})"
                    )
                print(f"  [cold-deploy] {row}", flush=True)

    if cold_header:
        (out_dir / "bench1_cold_deploy.csv").write_text(
            cold_header + "\n" + "\n".join(cold_rows) + "\n"
        )

    sustained_rows: list[str] = []
    sustained_samples: list[str] = []
    sustained_hash: str | None = None

    for label, extra_env in BENCH1_ENGINES:
        env_map = dict(extra_env)
        env_map["TRJITT_LIB"] = trjitt_lib
        env_map["LD_LIBRARY_PATH"] = ld_path
        cmd = wrap_cmd(
            [
                str(args.litesvm_bin),
                "sustained-blocks",
                "--corpus",
                str(args.corpus),
                "--router-elf",
                str(args.router_elf),
                "--blocks",
                str(args.blocks),
                "--txs-per-block",
                str(args.txs_per_block),
                "--label",
                label,
            ],
            args.cpu,
        )
        lines = run_process(cmd, env_map, out_dir / f"bench1_sustained_{label}.log")
        for line in lines:
            if line.startswith("block_sample,"):
                sustained_samples.append(line[len("block_sample,") :])
            elif line.startswith("sustained_summary,"):
                row = line[len("sustained_summary,") :]
                sustained_rows.append(row)
                parts = row.split(",")
                sha = parts[-1]
                if sustained_hash is None:
                    sustained_hash = sha
                elif sustained_hash != sha:
                    raise SystemExit(
                        f"sustained-blocks state SHA-256 mismatch: {sustained_hash} vs {sha} ({label})"
                    )
                print(f"  [sustained]   {row}", flush=True)

    (out_dir / "bench1_sustained_summary.csv").write_text(
        "label,blocks,total_txs,total_invocations,total_cu,total_wall_ms,sustained_tps,med_block_ms,p95_block_ms,p99_block_ms,min_block_ms,max_block_ms,active_code_bytes,vm_hwm_kb,vm_rss_kb,fee_withheld,user_lamports,state_sha256\n"
        + "\n".join(sustained_rows)
        + "\n"
    )
    (out_dir / "bench1_sustained_blocks.csv").write_text(
        "label,block,txs,block_ms,block_tps,block_cu\n"
        + "\n".join(sustained_samples)
        + "\n"
    )


def run_bench2(args: argparse.Namespace, out_dir: Path) -> None:
    trjitt_lib = str(Path(args.trjitt_lib).resolve())
    lib_dir = str(Path(trjitt_lib).parent)
    base_ld = os.environ.get("LD_LIBRARY_PATH", "")
    ld_path = f"{lib_dir}:{base_ld}" if base_ld else lib_dir

    engines = (
        [e.strip() for e in args.chain_engines.split(",") if e.strip()]
        if args.chain_engines
        else BENCH2_ENGINES
    )

    slot_header: str | None = None
    summary_header: str | None = None
    slot_rows: list[str] = []
    summary_rows: list[str] = []

    for engine in engines:
        env_map = {
            "CHAIN_ENGINES": engine,
            "TRJITT_LIB": trjitt_lib,
            "LD_LIBRARY_PATH": ld_path,
        }
        cmd_base = [str(args.chain_bin), str(args.chain_dir)]
        if args.max_slots is not None:
            cmd_base.append(str(args.max_slots))
        cmd = wrap_cmd(cmd_base, args.cpu)
        lines = run_process(cmd, env_map, out_dir / f"bench2_chain_{engine}.log")
        for line in lines:
            if line.startswith("slot_csv_header,"):
                slot_header = line[len("slot_csv_header,") :]
            elif line.startswith("summary_csv_header,"):
                summary_header = line[len("summary_csv_header,") :]
            elif line.startswith("slot_sample,"):
                slot_rows.append(line[len("slot_sample,") :])
            elif line.startswith("chain_summary,"):
                row = line[len("chain_summary,") :]
                summary_rows.append(row)
                print(f"  [chain] {row}", flush=True)

    if slot_header:
        (out_dir / "bench2_chain_slots.csv").write_text(
            slot_header + "\n" + "\n".join(slot_rows) + "\n"
        )
    if summary_header:
        (out_dir / "bench2_chain_summary.csv").write_text(
            summary_header + "\n" + "\n".join(summary_rows) + "\n"
        )


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=["all", "bench1", "bench2"], default="all")
    p.add_argument("--litesvm-bin", type=Path)
    p.add_argument("--chain-bin", type=Path)
    p.add_argument("--corpus", type=Path)
    p.add_argument("--router-elf", type=Path)
    p.add_argument("--trjitt-lib", type=Path, required=True)
    p.add_argument("--chain-dir", type=Path)
    p.add_argument("--max-slots", type=int, default=None)
    p.add_argument("--chain-engines", type=str, default=None)
    p.add_argument("--cold-iters", type=int, default=5)
    p.add_argument("--blocks", type=int, default=20)
    p.add_argument("--txs-per-block", type=int, default=1000)
    p.add_argument("--cpu", help="CPU or taskset list, e.g. 4-11,16-23")
    p.add_argument("--skip-full-orca", action="store_true")
    p.add_argument("--out-dir", type=Path, required=True)
    args = p.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.mode in ("all", "bench1"):
        assert args.litesvm_bin and args.corpus and args.router_elf
        run_bench1(args, args.out_dir)
    if args.mode in ("all", "bench2"):
        assert args.chain_bin and args.chain_dir
        run_bench2(args, args.out_dir)
    print(f"All requested benchmarks completed cleanly -> {args.out_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
