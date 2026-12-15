"""Inventory dispatch arms in solana-sbpf, keeping V2 opcode aliases distinct."""

import json
import os
import re
import subprocess
from pathlib import Path


def _find_sbpf_src() -> Path:
    if env := os.environ.get("SBPF_SRC"):
        return Path(env)
    meta = json.loads(
        subprocess.check_output(
            ["cargo", "metadata", "--format-version", "1", "--manifest-path",
             str(Path(__file__).parent / "rust-oracle" / "Cargo.toml")],
            text=True,
        )
    )
    for pkg in meta["packages"]:
        if pkg["name"] == "solana-sbpf":
            return Path(pkg["manifest_path"]).parent / "src"
    raise RuntimeError("Could not locate solana-sbpf package via cargo metadata; set SBPF_SRC")


SRC = _find_sbpf_src()
OP = {}
for name, expr in re.findall(
    r"^pub const (\w+): u8 = (.*?);", (SRC / "ebpf.rs").read_text(), re.MULTILINE
):
    value = 0
    for term in expr.split(" | "):
        value |= OP[term] if term in OP else int(term, 0)
    OP[name] = value

ARMS = {}
for line, src in enumerate((SRC / "interpreter.rs").read_text().splitlines(), 1):
    m = re.match(r"\s+ebpf::(\w+)\s+(?:if .*?)?=>", src)
    if m:
        ARMS[m[1]] = line
JCC = {n for n in ARMS if n.startswith("J") and n != "JA"}


def enabled(name, version):
    if re.match(r"^(?:[SU]HMUL|[SU]DIV|[SU]REM|LMUL|HOR|(?:LD|ST)_\dB)", name):
        return version == 2
    if name in JCC and "32" in name:
        return version == 3
    if re.match(r"^(?:LD_|ST_|MUL|DIV|MOD|NEG|LE$)", name):
        return version != 2
    return True


LOOKUP = {}
for v in range(4):
    for n in ARMS:
        if enabled(n, v):
            key = v, OP[n]
            assert key not in LOOKUP, (n, key)
            LOOKUP[key] = n
assert len(ARMS) == 150 and len(JCC) == 44, "Reference solana-sbpf changed dispatch"
