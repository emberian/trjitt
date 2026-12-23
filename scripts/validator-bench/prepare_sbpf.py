#!/usr/bin/env python3
"""Stage the `solana-sbpf` trees the validator benchmarks build against.

`litesvm 0.18.3` and `solana-program-runtime 4.3.2` pin `solana-sbpf = "=0.23.0"`: `.sbpf-0.23.0/` is a
copy of `adapters/agave-4.3-sbpf-0.23`. Given a `solana-sbpf` 0.28 checkout, `.sbpf-0.28/` is staged for
`chain-replay` too.

    prepare_sbpf.py [SBPF_028_REPO]
"""
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ADAPTER = HERE.parents[1] / "adapters" / "agave-4.3-sbpf-0.23"
DEST = HERE / ".sbpf-0.23.0"


def stage_sbpf_023() -> None:
    if DEST.exists():
        shutil.rmtree(DEST)
    shutil.copytree(ADAPTER, DEST)
    print(f"Copied {ADAPTER.name} to {DEST}")


def stage_sbpf_028(sbpf_028: str | None) -> None:
    if sbpf_028 is None:
        return
    src_repo = Path(sbpf_028).resolve()
    dest28 = HERE / ".sbpf-0.28"
    if dest28.exists():
        shutil.rmtree(dest28)
    dest28.mkdir(parents=True, exist_ok=True)
    ct28 = (src_repo / "Cargo.toml").read_text().split("\n[[bench]]")[0] + "\n"
    ct28 = ct28.replace(
        'git = "https://github.com/aeyakovenko/lean-svm-jit", branch = "main"',
        'git = "https://github.com/aeyakovenko/lean-svm-jit", rev = "423fc4adb2ee86c25664fa6180cca1e23cf3912c"',
    )
    (dest28 / "Cargo.toml").write_text(ct28)
    shutil.copytree(src_repo / "src", dest28 / "src")
    # Expose actual guest r0 on JIT/interpreter error (required for exact mainnet error-return parity).
    for file_stem, marker, statement in [
        (
            "jit",
            "        self.set_anchor(ANCHOR_THROW_EXCEPTION_UNCHECKED);",
            """        self.emit_ins(X86Instruction::store(OperandSize::S64, REGISTER_MAP[0],
            REGISTER_PTR_TO_VM, X86IndirectAccess::Offset(self.slot_in_vm(RuntimeEnvironmentSlot::Registers))));""",
        ),
        (
            "vm",
            "    while interpreter.step() {}",
            "    interpreter.vm.registers[0] = interpreter.reg[0];",
        ),
    ]:
        p = dest28 / "src" / f"{file_stem}.rs"
        s = p.read_text()
        if marker + "\n" + statement not in s:
            assert s.count(marker) == 1, f"{p}: missing {marker}"
            p.write_text(s.replace(marker, marker + "\n" + statement))

    block_lock = HERE.parent / "block-replay" / "Cargo.lock"
    if block_lock.is_file():
        lock_txt = block_lock.read_text().replace('name = "block-replay"', 'name = "chain-replay-bench"')
        (HERE / "chain-replay" / "Cargo.lock").write_text(lock_txt)
    print(f"Prepared patched solana-sbpf 0.28 at {dest28}")


def main() -> int:
    stage_sbpf_023()
    stage_sbpf_028(sys.argv[1] if len(sys.argv) > 1 else None)
    return 0


if __name__ == "__main__":
    sys.exit(main())
