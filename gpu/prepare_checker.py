#!/usr/bin/env python3
"""Copy just the decode and waitcnt CLI dependency slice into fresh scratch.

The full driver also imports graph certificates. Retain the original commands,
dump parser, Program type, generated tables, decoder and counter analysis.
"""
import shutil
import sys
from pathlib import Path


def fragment(src, start, end):
    lo = src.index(start)
    return src[lo:src.index(end, lo)]


def prepare(repo, dest):
    if dest == repo or repo in dest.parents:
        raise ValueError("choose a new directory outside the reference checkout")
    dest.mkdir(parents=True, exist_ok=False)
    lean = repo / "lean"
    rdna = Path("Obend/Hardware/Gpu/Rdna2")
    for path in [Path("Obend/Codec/Hex.lean"),
                 *(rdna / f"{module}.lean" for module in
                   ["Spec", "Encodings", "Decode", "Waitcnt", "Insts/Scalar",
                    "Insts/Vector", "Insts/Memory"])]:
        (dest / path.parent).mkdir(parents=True, exist_ok=True)
        shutil.copyfile(lean / path, dest / path)
    for script in ["isa_extract.py", "isa_words.py"]:
        shutil.copyfile(repo / "hardware/gpu" / script, dest / script)
    check = (lean / rdna / "Check.lean").read_text()
    sem = (lean / rdna / "Semantics.lean").read_text()
    (dest / rdna / "Check.lean").write_text(
        "module\npublic import Obend.Hardware.Gpu.Rdna2.Decode\nimport Obend.Codec.Hex\n"
        "public section\nnamespace Obend.Hardware.Gpu.Rdna2\n"
        + fragment(sem, "abbrev Program :=", "\n") + "\n"
        + fragment(check, "/-- Instruction dumps", "/-- Read-only constant data")
        + "end Obend.Hardware.Gpu.Rdna2\n")
    cli = (lean / "tools/rdna2/Rdna2.lean").read_text()
    (dest / "Rdna2.lean").write_text(
        fragment(cli, "import Obend.Hardware.Gpu.Rdna2.Decode", "import Obend.Hardware.Gpu.Rdna2.Cert")
        + fragment(cli, "open Obend.Hardware.Gpu.Rdna2", "/-- Is bit")
        + fragment(cli, "def cmdWaitcnt", "/-- Where the certificate")
        + fragment(cli, "def main (args", '  | ["cert"')
        + fragment(cli, '  | ["waitcnt", p]', '  | ["gem5"')
        + fragment(cli, '  | ["decode", p]', '  | ["flip"')
        + "  | _ => IO.eprintln usage; return 2\n")
    (dest / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (dest / "lakefile.toml").write_text(
        'name = "scratch"\n[[lean_lib]]\nname = "Obend"\n[[lean_exe]]\n'
        'name = "obend-rdna2"\nroot = "Rdna2"\n')


if __name__ == "__main__":
    prepare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
