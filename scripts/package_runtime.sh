#!/usr/bin/env bash
# Package a self-contained, zero-Lean-install-required `trjitt-runtime/` bundle:
#
#   <out_dir>/
#     include/
#       lean_svm_jit.h
#       trjitt_host.h
#       trjitt_token.h
#       trjitt_token_kernel.h
#       trjitt_early.h                  (may a result that waits be taken; stands alone)
#       trjitt_simd_batch.h
#       trjitt_sim_engine.h              (provider simulation engine; includes the other three)
#     lib/
#       libleansvm_jit.{so,dylib}        (patched to $ORIGIN:$ORIGIN/runtime / @loader_path)
#       runtime/
#         libleanshared.{so,dylib} ...   (complete non-system transitive runtime closure)
#     LICENSES/
#       LICENSE
#       [NOTICE]
#     manifest.json                      (abi_version, target_triple, glibc_baseline, sha256)
#
# Usage:
#   ./scripts/package_runtime.sh [output_dir] [path_to_libleansvm_jit]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${1:-$REPO_ROOT/trjitt-runtime}"

OS_NAME="$(uname -s)"
ARCH_NAME="$(uname -m)"

if [[ "$OS_NAME" == "Darwin" ]]; then
  LIB_EXT="dylib"
else
  LIB_EXT="so"
fi

SRC_LIB="${2:-$REPO_ROOT/.lake/build/lib/libleansvm_jit.$LIB_EXT}"
if [[ ! -f "$SRC_LIB" ]]; then
  echo "error: shared library not found at $SRC_LIB (run 'lake build libleansvm_jit' first)" >&2
  exit 1
fi

rm -rf "$OUT_DIR"
mkdir -p "$OUT_DIR/include" "$OUT_DIR/lib/runtime" "$OUT_DIR/LICENSES"

for header in lean_svm_jit.h trjitt_host.h trjitt_simd_batch.h trjitt_sim_engine.h trjitt_token.h trjitt_token_kernel.h trjitt_early.h; do
  cp "$REPO_ROOT/include/$header" "$OUT_DIR/include/"
done
if [[ -f "$REPO_ROOT/LICENSE" ]]; then
  cp "$REPO_ROOT/LICENSE" "$OUT_DIR/LICENSES/"
fi
if [[ -f "$REPO_ROOT/NOTICE" ]]; then
  cp "$REPO_ROOT/NOTICE" "$OUT_DIR/LICENSES/"
fi

MAIN_LIB="$OUT_DIR/lib/libleansvm_jit.$LIB_EXT"
cp -L "$SRC_LIB" "$MAIN_LIB"
chmod 0755 "$MAIN_LIB"

python3 - "$OS_NAME" "$ARCH_NAME" "$SRC_LIB" "$OUT_DIR" <<'PY'
import ctypes
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

os_name, arch_name, src_lib_s, out_dir_s = sys.argv[1:5]
src_lib = Path(src_lib_s).resolve()
out_dir = Path(out_dir_s).resolve()
lib_dir = out_dir / "lib"
rt_dir = lib_dir / "runtime"

SYSTEM_LIB_PREFIXES_LINUX = (
    "linux-vdso.so",
    "ld-linux",
    "libc.so",
    "libm.so",
    "libdl.so",
    "libpthread.so",
    "librt.so",
    "libgcc_s.so",
    "libstdc++.so",
    "libresolv.so",
    "libutil.so",
)


def is_system_linux_lib(soname: str, resolved: str) -> bool:
    if soname.startswith(SYSTEM_LIB_PREFIXES_LINUX):
        return True
    if resolved.startswith(("/lib/", "/lib64/", "/usr/lib/", "/usr/lib64/")):
        return True
    return False


def patch_elf64_runpath(elf_path: Path, new_runpath: str) -> None:
    patchelf = shutil.which("patchelf")
    new_bytes = new_runpath.encode("ascii")
    raw = bytearray(elf_path.read_bytes())
    if raw[:4] != b"\x7fELF" or raw[4] != 2 or raw[5] != 1:
        raise RuntimeError(f"{elf_path}: expected 64-bit little-endian ELF")

    (
        _ident,
        _etype,
        _emachine,
        _eversion,
        _eentry,
        _ephoff,
        e_shoff,
        _eflags,
        _eehsize,
        _ephentsize,
        _ephnum,
        e_shentsize,
        e_shnum,
        _eshstrndx,
    ) = struct.unpack_from("<16sHHIQQQIHHHHHH", raw, 0)

    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        shdrs.append(struct.unpack_from("<IIQQQQIIQQ", raw, off))

    patched = False
    for sh in shdrs:
        sh_type = sh[1]
        if sh_type != 6:  # SHT_DYNAMIC
            continue
        dyn_off, dyn_sz, dyn_link = sh[4], sh[5], sh[6]
        str_sh = shdrs[dyn_link]
        str_base, str_sz = str_sh[4], str_sh[5]
        for pos in range(dyn_off, dyn_off + dyn_sz, 16):
            d_tag, d_val = struct.unpack_from("<qQ", raw, pos)
            if d_tag == 0:  # DT_NULL
                break
            if d_tag in (15, 29):  # DT_RPATH, DT_RUNPATH
                if d_val >= str_sz:
                    raise RuntimeError(f"{elf_path}: invalid dynstr offset {d_val}")
                abs_str = str_base + d_val
                nul_idx = raw.index(0, abs_str, str_base + str_sz)
                cap = nul_idx - abs_str
                if len(new_bytes) <= cap:
                    # Normalize tag to DT_RUNPATH (29) and zero-wipe trailing producer characters.
                    struct.pack_into("<qQ", raw, pos, 29, d_val)
                    raw[abs_str : abs_str + cap + 1] = new_bytes + (
                        b"\x00" * (cap + 1 - len(new_bytes))
                    )
                    patched = True
                elif patchelf:
                    subprocess.run(
                        [patchelf, "--set-rpath", new_runpath, str(elf_path)],
                        check=True,
                    )
                    return
                else:
                    raise RuntimeError(
                        f"{elf_path}: existing RUNPATH slot ({cap} B) smaller than `{new_runpath}` ({len(new_bytes)} B) and patchelf not installed"
                    )
    if not patched:
        if patchelf:
            subprocess.run([patchelf, "--set-rpath", new_runpath, str(elf_path)], check=True)
            return
        raise RuntimeError(f"{elf_path}: no DT_RUNPATH/DT_RPATH entry found to patch")
    elf_path.write_bytes(bytes(raw))


def require_declared_symbols(exported: set[str]) -> None:
    """Every function a shipped header declares to a host must be exported by the shipped library."""
    missing = set()
    for header in sorted((out_dir / "include").glob("*.h")):
        # What the host's compiler sees, with the bodies of inline functions emptied.
        seen = subprocess.check_output(
            [os.environ.get("CC", "cc"), "-E", "-P", "-I", str(out_dir / "include"), "-x", "c", str(header)], text=True
        )
        kept, depth = [], 0
        for c in seen:
            if c == "}":
                depth -= 1
            if depth == 0:
                kept.append(c)
            if c == "{":
                depth += 1
        text = "".join(kept)
        for m in re.finditer(r"\b((?:lean_svm_jit|litesvm|trjitt)_\w+)\s*\([^;{}]*\)\s*;", text):
            if m.group(1) not in exported:
                missing.add(f"{header.name}: {m.group(1)}")
    if missing:
        raise SystemExit("error: declared but not exported:\n  " + "\n  ".join(sorted(missing)))


def bundle_linux() -> tuple[str, int]:
    main_so = lib_dir / "libleansvm_jit.so"
    queue = [src_lib]
    seen: set[str] = set()
    while queue:
        cur = queue.pop(0)
        ldd_out = subprocess.check_output(["ldd", str(cur)], text=True)
        for line in ldd_out.splitlines():
            line = line.strip()
            m = re.match(r"^(\S+)\s+=>\s+(\S+)\s+\(0x[0-9a-fA-F]+\)$", line)
            if not m:
                continue
            soname, resolved = m.group(1), m.group(2)
            if resolved == "not" or is_system_linux_lib(soname, resolved):
                continue
            if soname in seen:
                continue
            seen.add(soname)
            resolved_p = Path(resolved).resolve()
            dst = rt_dir / soname
            shutil.copy2(resolved_p, dst)
            os.chmod(dst, 0o755)
            patch_elf64_runpath(dst, "$ORIGIN")
            queue.append(resolved_p)

    patch_elf64_runpath(main_so, "$ORIGIN:$ORIGIN/runtime")

    # Determine highest required GLIBC_x.y(.z) symbol version across bundled ELF closure.
    max_ver: tuple[int, ...] = (2, 17)
    for elf in [main_so, *sorted(rt_dir.glob("*.so*"))]:
        out = subprocess.check_output(["objdump", "-T", str(elf)], text=True)
        for m in re.finditer(r"GLIBC_(\d+(?:\.\d+)+)", out):
            tup = tuple(int(x) for x in m.group(1).split("."))
            if tup > max_ver:
                max_ver = tup

    nm_out = subprocess.check_output(["nm", "-D", "--defined-only", str(main_so)], text=True)
    require_declared_symbols({l.split()[-1].split("@")[0] for l in nm_out.splitlines() if l.strip()})
    sym_count = sum(1 for l in nm_out.splitlines() if l.strip())
    glibc_str = "glibc-" + ".".join(str(x) for x in max_ver)
    return glibc_str, sym_count


def macos_rpaths(binary: Path) -> list[str]:
    out = subprocess.check_output(["otool", "-l", str(binary)], text=True)
    rpaths = []
    lines = out.splitlines()
    for i, line in enumerate(lines):
        if "cmd LC_RPATH" in line:
            for j in range(i + 1, min(i + 6, len(lines))):
                m = re.search(r"path\s+(\S+)\s+\(offset", lines[j])
                if m:
                    rpaths.append(m.group(1))
                    break
    return rpaths


def bundle_macos() -> tuple[str, int]:
    main_dylib = lib_dir / "libleansvm_jit.dylib"
    seed_rpaths = [
        p
        for p in macos_rpaths(src_lib)
        if not p.startswith(("@loader_path", "@executable_path", "@rpath"))
    ]
    queue: list[Path] = [src_lib]
    seen: set[str] = set()

    while queue:
        cur = queue.pop(0)
        otool_out = subprocess.check_output(["otool", "-L", str(cur)], text=True)
        for line in otool_out.splitlines()[1:]:
            dep = line.strip().split(" (", 1)[0].strip()
            if not dep or dep.startswith(("/usr/lib/", "/System/")):
                continue
            name = Path(dep).name
            if name == main_dylib.name or name in seen:
                continue
            resolved: Path | None = None
            if dep.startswith("@rpath/"):
                rel = dep[len("@rpath/") :]
                for rp in seed_rpaths:
                    cand = Path(rp) / rel
                    if cand.is_file():
                        resolved = cand.resolve()
                        break
            elif Path(dep).is_file():
                resolved = Path(dep).resolve()
            if resolved is None:
                continue
            seen.add(name)
            dst = rt_dir / name
            shutil.copy2(resolved, dst)
            os.chmod(dst, 0o755)
            for rp in macos_rpaths(dst):
                if rp.startswith("/"):
                    subprocess.run(
                        ["install_name_tool", "-delete_rpath", rp, str(dst)],
                        check=False,
                    )
            subprocess.run(
                ["install_name_tool", "-add_rpath", "@loader_path", str(dst)],
                check=False,
                stderr=subprocess.DEVNULL,
            )
            queue.append(resolved)

    for rp in macos_rpaths(main_dylib):
        if rp.startswith("/"):
            subprocess.run(
                ["install_name_tool", "-delete_rpath", rp, str(main_dylib)],
                check=True,
            )
    nm_out = subprocess.check_output(["nm", "-gU", str(main_dylib)], text=True)
    require_declared_symbols({l.split()[-1].removeprefix("_") for l in nm_out.splitlines() if l.strip()})
    sym_count = sum(1 for l in nm_out.splitlines() if l.strip())
    return "macos-libSystem", sym_count


if os_name == "Darwin":
    libc_baseline, exported_symbols = bundle_macos()
    triple = f"{arch_name}-apple-darwin"
else:
    libc_baseline, exported_symbols = bundle_linux()
    triple = f"{arch_name}-unknown-linux-gnu"

files_manifest = []
for p in sorted(out_dir.rglob("*")):
    if p.is_file() and p.name != "manifest.json":
        rel = p.relative_to(out_dir).as_posix()
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        files_manifest.append(
            {
                "path": rel,
                "size_bytes": p.stat().st_size,
                "sha256": digest,
            }
        )

# What a host compares before it trusts its own copy of the structures: asked of the library, not written here.
library = ctypes.CDLL(str(src_lib))
for name in ("lean_svm_jit_abi_version", "trjitt_host_ctx_size"):
    getattr(library, name).restype = ctypes.c_uint64

manifest = {
    "bundle_format": 1,
    "abi_version": f"0x{library.lean_svm_jit_abi_version():016x}",
    "ctx_size_bytes": library.trjitt_host_ctx_size(),
    "target_triple": triple,
    "libc_baseline": libc_baseline,
    "exported_symbol_count": exported_symbols,
    "files": files_manifest,
}
(out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(
    f"Packaged portable trjitt-runtime at {out_dir} "
    f"(target={triple}, baseline={libc_baseline}, exported_symbols={exported_symbols}, files={len(files_manifest)})"
)
PY
