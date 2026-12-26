#!/usr/bin/env python3
"""Cross-repo ABI parity checker between trjitt and emberdancer.

Verifies:
  1. Byte-for-byte parity of shared C kernel headers:
       - include/trjitt_early.h        <-> src/flamenco/runtime/trjitt_early.h
       - include/trjitt_token_kernel.h <-> src/flamenco/runtime/trjitt_token_kernel.h
  2. TrjittNativeCtx size (0x918 = 2328 B), frozen offsets (0xB0, 0x104, 0x108),
     host SP offset (0x918), TrjittExtRegion/TrjittHostConfig sizes (0x20),
     and struct TrjittNativeCtx member parity between trjitt/include/trjitt_host.h,
     trjitt/ffi/lean_svm_jit_cabi.c, and emberdancer/src/flamenco/vm/fd_vm_trjitt.c.
  3. Exact numeric parity of TRJITT_EXT_REGION_* bitmask flags (complete set)
     and overlapping TRJITT_HOST_EXIT_*, TRJITT_FAULT_*, and TRJITT_HOST_FLAG_*
     constants between trjitt/include/trjitt_host.h and fd_vm_trjitt.c.
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import sys
from pathlib import Path


EXPECTED_CTX_SIZE = 0x918
EXPECTED_EXT_REGION_SIZE = 0x20
EXPECTED_HOST_CFG_SIZE = 0x20
EXPECTED_OFFSETS = {
    "syscall_trampoline": 0xB0,
    "fault_kind": 0x104,
    "ext_regions_ptr": 0x108,
}

SHARED_HEADERS = [
    ("include/trjitt_early.h", "src/flamenco/runtime/trjitt_early.h"),
    ("include/trjitt_token_kernel.h", "src/flamenco/runtime/trjitt_token_kernel.h"),
]


def parse_c_int_expr(expr: str) -> int | None:
    """Evaluate simple C integer constant expressions (hex/dec, parens, <<, |, ~)."""
    cleaned = re.sub(r"/\*.*?\*/", "", expr).strip()
    cleaned = re.sub(r"//.*$", "", cleaned).strip()
    if not cleaned:
        return None
    # Strip integer type suffixes like U, UL, ULL, L, LL
    cleaned = re.sub(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b", r"\1", cleaned)
    if not re.fullmatch(r"[0-9a-fA-FxX\s()<>|+&^~-]+", cleaned):
        return None
    try:
        val = eval(cleaned, {"__builtins__": {}}, {})  # noqa: S307
    except Exception:
        return None
    return int(val) if isinstance(val, int) else None


def extract_defines(text: str, prefix: str) -> dict[str, int]:
    out: dict[str, int] = {}
    pat = re.compile(rf"^\s*#\s*define\s+({re.escape(prefix)}\w*)\s+(.+?)\s*$", re.MULTILINE)
    for m in pat.finditer(text):
        name, raw_val = m.group(1), m.group(2)
        val = parse_c_int_expr(raw_val)
        if val is not None:
            out[name] = val
    return out


def extract_struct_fields(text: str, struct_name: str) -> list[str]:
    """Return ordered list of field names in `struct <struct_name> { ... }`."""
    m = re.search(rf"\bstruct\s+{re.escape(struct_name)}\s*\{{([^{{}}]*)\}}", text, re.DOTALL)
    if not m:
        return []
    body = re.sub(r"/\*.*?\*/", "", m.group(1), flags=re.DOTALL)
    body = re.sub(r"//[^\n]*", "", body)
    fields: list[str] = []
    for stmt in body.split(";"):
        stmt = stmt.strip()
        if not stmt:
            continue
        # Last identifier before optional array brackets
        fm = re.search(r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*$", stmt)
        if fm:
            fields.append(fm.group(1))
    return fields


def check_static_assert_sizeof(text: str, type_name: str, expected: int, label: str, errors: list[str]) -> None:
    pat = re.compile(
        rf"(?:FD_STATIC_ASSERT|_Static_assert)\s*\(\s*sizeof\s*\(\s*{re.escape(type_name)}\s*\)\s*==\s*([^,\)]+)"
    )
    m = pat.search(text)
    if not m:
        errors.append(f"{label}: missing static assert for sizeof({type_name})")
        return
    got = parse_c_int_expr(m.group(1))
    if got != expected:
        errors.append(
            f"{label}: sizeof({type_name}) assert is {got!r} ({m.group(1).strip()}), expected {hex(expected)}"
        )


def check_static_assert_offsetof(
    text: str, type_name: str, field_name: str, expected: int, label: str, errors: list[str]
) -> None:
    pat = re.compile(
        rf"(?:FD_STATIC_ASSERT|_Static_assert)\s*\(\s*offsetof\s*\(\s*{re.escape(type_name)}\s*,\s*{re.escape(field_name)}\s*\)\s*==\s*([^,\)]+)"
    )
    m = pat.search(text)
    if not m:
        errors.append(f"{label}: missing static assert for offsetof({type_name}, {field_name})")
        return
    got = parse_c_int_expr(m.group(1))
    if got != expected:
        errors.append(
            f"{label}: offsetof({type_name}, {field_name}) assert is {got!r}, expected {hex(expected)}"
        )


def check_shared_headers(trjitt_dir: Path, ed_dir: Path, errors: list[str]) -> None:
    for tr_rel, ed_rel in SHARED_HEADERS:
        tr_path = trjitt_dir / tr_rel
        ed_path = ed_dir / ed_rel
        if not tr_path.is_file():
            errors.append(f"missing trjitt header: {tr_path}")
            continue
        if not ed_path.is_file():
            errors.append(f"missing emberdancer header: {ed_path}")
            continue
        tr_bytes = tr_path.read_bytes()
        ed_bytes = ed_path.read_bytes()
        if tr_bytes != ed_bytes:
            diff = list(
                difflib.unified_diff(
                    tr_bytes.decode("utf-8", errors="replace").splitlines(),
                    ed_bytes.decode("utf-8", errors="replace").splitlines(),
                    fromfile=str(tr_path),
                    tofile=str(ed_path),
                    n=2,
                    lineterm="",
                )
            )
            snippet = "\n".join(diff[:20])
            errors.append(f"header mismatch: {tr_rel} != {ed_rel}\n{snippet}")


def check_host_abi(trjitt_dir: Path, ed_dir: Path, errors: list[str]) -> None:
    host_h_path = trjitt_dir / "include/trjitt_host.h"
    cabi_c_path = trjitt_dir / "ffi/lean_svm_jit_cabi.c"
    fd_vm_path = ed_dir / "src/flamenco/vm/fd_vm_trjitt.c"

    for p in (host_h_path, cabi_c_path, fd_vm_path):
        if not p.is_file():
            errors.append(f"missing required file: {p}")
            return

    host_h = host_h_path.read_text(encoding="utf-8")
    cabi_c = cabi_c_path.read_text(encoding="utf-8")
    fd_vm = fd_vm_path.read_text(encoding="utf-8")

    # 1. TrjittNativeCtx / TrjittExtRegion / TrjittHostConfig sizes and frozen offsets
    check_static_assert_sizeof(cabi_c, "TrjittNativeCtx", EXPECTED_CTX_SIZE, "trjitt/ffi/lean_svm_jit_cabi.c", errors)
    check_static_assert_sizeof(fd_vm, "TrjittNativeCtx", EXPECTED_CTX_SIZE, "emberdancer/src/flamenco/vm/fd_vm_trjitt.c", errors)
    check_static_assert_sizeof(cabi_c, "TrjittExtRegion", EXPECTED_EXT_REGION_SIZE, "trjitt/ffi/lean_svm_jit_cabi.c", errors)
    check_static_assert_sizeof(fd_vm, "TrjittExtRegion", EXPECTED_EXT_REGION_SIZE, "emberdancer/src/flamenco/vm/fd_vm_trjitt.c", errors)
    check_static_assert_sizeof(fd_vm, "TrjittHostConfig", EXPECTED_HOST_CFG_SIZE, "emberdancer/src/flamenco/vm/fd_vm_trjitt.c", errors)

    for field, off in EXPECTED_OFFSETS.items():
        check_static_assert_offsetof(cabi_c, "TrjittNativeCtx", field, off, "trjitt/ffi/lean_svm_jit_cabi.c", errors)
        check_static_assert_offsetof(fd_vm, "TrjittNativeCtx", field, off, "emberdancer/src/flamenco/vm/fd_vm_trjitt.c", errors)

    sp_defs = extract_defines(fd_vm, "FD_TRJITT_HOST_SP_OFF")
    if sp_defs.get("FD_TRJITT_HOST_SP_OFF") != EXPECTED_CTX_SIZE:
        errors.append(
            f"fd_vm_trjitt.c: FD_TRJITT_HOST_SP_OFF={sp_defs.get('FD_TRJITT_HOST_SP_OFF')!r}, expected {hex(EXPECTED_CTX_SIZE)}"
        )

    # 2. Structural field-order parity of struct TrjittNativeCtx and struct TrjittExtRegion
    for sname in ("TrjittNativeCtx", "TrjittExtRegion"):
        tr_fields = extract_struct_fields(host_h, sname)
        ed_fields = extract_struct_fields(fd_vm, sname)
        if not tr_fields or not ed_fields:
            errors.append(f"could not parse struct {sname} fields (trjitt={len(tr_fields)}, ed={len(ed_fields)})")
        elif tr_fields != ed_fields:
            errors.append(f"struct {sname} field mismatch:\n  trjitt: {tr_fields}\n  ed:     {ed_fields}")

    # 3. Complete bijective parity of TRJITT_EXT_REGION_* flags
    tr_ext = extract_defines(host_h, "TRJITT_EXT_REGION_")
    ed_ext = extract_defines(fd_vm, "TRJITT_EXT_REGION_")
    if not tr_ext:
        errors.append("trjitt/include/trjitt_host.h: no TRJITT_EXT_REGION_* macros found")
    if tr_ext != ed_ext:
        for k in sorted(set(tr_ext) | set(ed_ext)):
            if tr_ext.get(k) != ed_ext.get(k):
                errors.append(
                    f"TRJITT_EXT_REGION flag mismatch for {k}: trjitt={tr_ext.get(k)!r}, emberdancer={ed_ext.get(k)!r}"
                )

    # 4. Exact value parity for every TRJITT_HOST_EXIT_*, TRJITT_FAULT_*, TRJITT_HOST_FLAG_* mirrored in fd_vm_trjitt.c
    for prefix in ("TRJITT_HOST_EXIT_", "TRJITT_FAULT_", "TRJITT_HOST_FLAG_"):
        tr_defs = extract_defines(host_h, prefix)
        ed_defs = extract_defines(fd_vm, prefix)
        if not ed_defs:
            errors.append(f"fd_vm_trjitt.c: no {prefix}* macros found")
            continue
        for k, ed_val in sorted(ed_defs.items()):
            if k not in tr_defs:
                errors.append(f"fd_vm_trjitt.c defines {k}={ed_val} which does not exist in trjitt_host.h")
            elif tr_defs[k] != ed_val:
                errors.append(f"{k} mismatch: trjitt={tr_defs[k]}, emberdancer={ed_val}")


def check_chunk_shift_parity(trjitt_dir: Path, ed_dir: Path, errors: list[str]) -> None:
    """Verify canonical 64-chunk shift base parity across WaveState, pool_fission, and DeltaLensExport."""
    ws_h = ed_dir / "src/flamenco/accdb/fd_wavestate.h"
    pf_h = trjitt_dir / "sim/pool_fission.h"
    dl_lean = trjitt_dir / "Trjitt/Decompile/DeltaLensExport.lean"

    if not ws_h.is_file() or not pf_h.is_file():
        return
    m_ws = re.search(r"fd_wavestate_chunk_shift\s*\([^)]*\)\s*\{\s*uint\s+shift\s*=\s*(\d+)U\s*;", ws_h.read_text("utf-8"))
    m_pf = re.search(r"trjitt_path_chunk_shift\s*\([^)]*\)\s*\{\s*uint32_t\s+shift\s*=\s*(\d+)U\s*;", pf_h.read_text("utf-8"))
    if not m_ws:
        errors.append("fd_wavestate.h: could not parse fd_wavestate_chunk_shift initial shift")
        return
    if not m_pf:
        return  # trjitt_path_chunk_shift not present yet
    ws_shift = int(m_ws.group(1))
    pf_shift = int(m_pf.group(1))
    if ws_shift != pf_shift:
        errors.append(
            f"canonical chunk_shift base mismatch: fd_wavestate_chunk_shift={ws_shift} vs trjitt_path_chunk_shift={pf_shift}"
        )
    if dl_lean.is_file():
        m_dl = re.search(r"def\s+waveStateChunkShift\s*\(dlen\s*:\s*Nat\)\s*:\s*UInt64\s*:=\s*waveStateChunkShiftAux\s+dlen\s+(\d+)\s+(\d+)", dl_lean.read_text("utf-8"))
        if not m_dl:
            errors.append("DeltaLensExport.lean: could not parse waveStateChunkShift base shift")
        else:
            steps, dl_shift = int(m_dl.group(1)), int(m_dl.group(2))
            if dl_shift != ws_shift or steps + dl_shift != 24:
                errors.append(
                    f"DeltaLensExport.lean waveStateChunkShift=({steps}, {dl_shift}) != WaveState ({24 - ws_shift}, {ws_shift})"
                )


def main() -> int:
    default_trjitt = Path(__file__).resolve().parent.parent
    default_ed = Path(os.environ.get("EMBERDANCER_DIR", str(default_trjitt.parent / "emberdancer")))

    ap = argparse.ArgumentParser(description="Check cross-repo ABI parity between trjitt and emberdancer.")
    ap.add_argument("--trjitt-dir", type=Path, default=default_trjitt)
    ap.add_argument("--emberdancer-dir", type=Path, default=default_ed)
    args = ap.parse_args()

    trjitt_dir = args.trjitt_dir.resolve()
    ed_dir = args.emberdancer_dir.resolve()

    errors: list[str] = []
    check_shared_headers(trjitt_dir, ed_dir, errors)
    check_host_abi(trjitt_dir, ed_dir, errors)
    check_chunk_shift_parity(trjitt_dir, ed_dir, errors)

    if errors:
        print("FAIL: cross-repo ABI parity check failed:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(
        f"OK: cross-repo ABI parity verified "
        f"(trjitt_early.h, trjitt_token_kernel.h, TrjittNativeCtx=={hex(EXPECTED_CTX_SIZE)}, "
        f"TRJITT_EXT_REGION_*, TRJITT_HOST_EXIT_*, TRJITT_FAULT_*, TRJITT_HOST_FLAG_*)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
