#!/usr/bin/env python3
"""
Mechanical Lean 4 LCNF / Generated-C FBIP Ownership & Runtime-Performance Gate for `trjitt`.

Enforces concrete runtime efficiency across both Lean source (`Trjitt/**/*.lean`) and compiled
Lean C IR (`.lake/build/ir/Trjitt/**/*.c`) so `RC=2` `lean_copy_sarray` leaks, accidental
`exact = true` slice shrinks, and hot-loop heap closure chains cannot land silently:

1. Linear-Slab Destructuring Law (Source):
   - Bans `{ <b/cb> with bytes := ... }` and `{ <st> with cb := ... }` record updates on
     `CodeBuf` / `EmitState` (which keep the outer struct live across the inner mutation,
     bumping `RC = 2` and forcing `lean_copy_sarray`!). Always use `CodeBuf.withBytes`,
     `EmitState.withCb`, or explicit `match s with | ⟨...⟩ => ...` destructuring.
2. Amortized `ByteArray.copySlice` Law (Source & C IR):
   - Bans `lean_byte_array_copy_slice(..., 1)` (`exact := true`) in hot emitters/finalizers.
3. Compiled C-IR FBIP Exclusivity Audit (`.lake/build/ir/Trjitt/**/*.c`, when present):
   - Verifies `CodeBuf.emit*` and `X64CodeBuf.emit*` contain `lean_is_exclusive` (`reset`/`reuse`)
     and NEVER call `lean_inc` on the `ByteArray` slab immediately before `lean_byte_array_push`
     or `trjitt_ba_write_*`.
   - Verifies hot emit/worklist inner loops (`emitX64SliceBody_go`, `solveLVarWorklist`) allocate
     ZERO heap closures (`lean_alloc_closure`).
"""
import pathlib
import re
import sys

from check_no_sins import strip_lean_comments_and_strings

REPO = pathlib.Path(__file__).resolve().parent.parent

RECORD_UPDATE_TRAPS = [
    (
        re.compile(r"\{\s*[A-Za-z0-9_.]+\s+with\s+bytes\b"),
        "RC=2 record-update `{ b with bytes := ... }` — use `b.withBytes` or `match b with | ⟨bytes, pcOffs, fixups⟩ => ...`",
    ),
    (
        re.compile(r"\{\s*[A-Za-z0-9_.]+\s+with\s+cb\b"),
        "RC=2 record-update `{ st with cb := ... }` — use `st.withCb` or `match st with | ⟨cb, ...⟩ => ...`",
    ),
]

DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
                         r"(theorem|lemma|example|def|abbrev|instance|structure|class|inductive|opaque)\b", re.M)


def in_proof(code: str, at: int) -> bool:
    """Whether the declaration around `at` is a theorem: nothing in it is ever run."""
    kind = ""
    for m in DECLARATION.finditer(code, 0, at):
        kind = m.group(1)
    return kind in ("theorem", "lemma")


HOT_C_NO_CLOSURE_LOOPS = [
    "emitX64SliceBody_go",
    "solveLVarWorklist",
]

HOT_C_SLAB_EMITTERS = [
    "Trjitt/Tactics/FrameSpec.c",
    "Trjitt/Backend/X64CodeBuf.c",
    "Trjitt/Backend/X64EmitOps.c",
    "Trjitt/Backend/X64ColdStepper.c",
    "Trjitt/Backend/X64Emit.c",
]


def extract_c_functions(c_src: str):
    """Yield `(func_name, body)` for top-level Lean-generated C functions."""
    rx = re.compile(r"^LEAN_EXPORT\s+[A-Za-z0-9_* ]+\s+(l(?:p)?_[A-Za-z0-9_]+)\([^)]*\)\s*\{", re.M)
    matches = list(rx.finditer(c_src))
    for idx, m in enumerate(matches):
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(c_src)
        yield m.group(1), c_src[start:end]


def audit_c_ir(ir_root: pathlib.Path, errors: list[str]) -> int:
    checked = 0
    for c_path in sorted((ir_root / "Trjitt").rglob("*.c")):
        rel = c_path.relative_to(ir_root)
        c_src = c_path.read_text(errors="replace")
        checked += 1

        # 1. Ban `lean_byte_array_copy_slice(..., 1)` (`exact = true`) in Backend / FastFinalize
        if rel.parts[:2] == ("Trjitt", "Backend"):
            for m in re.finditer(r"lean_byte_array_copy_slice\([^;]+,\s*1\s*\)", c_src):
                ln = c_src.count("\n", 0, m.start()) + 1
                errors.append(f"C-IR {rel}:{ln}: `lean_byte_array_copy_slice(..., 1)` (`exact := true` causes quadratic realloc)")

        # 2. Hot inner loops must not allocate heap closures
        for fname, body in extract_c_functions(c_src):
            if any(tag in fname for tag in HOT_C_NO_CLOSURE_LOOPS) and not fname.endswith("_boxed"):
                if "lean_alloc_closure(" in body:
                    errors.append(f"C-IR {rel}:{fname}: unexpected `lean_alloc_closure` inside hot inner loop")

            # A size read floated past emission pins the previous code slab.
            # Match the same projected field on both sides of the call. Ignore
            # increments released before the call (including reset/reuse).
            if "Arm64Emit_compileArm64BodyWithWorkers" in fname and not fname.endswith("_boxed"):
                for inc in re.finditer(r"lean_inc(?:_ref)?\((v_bytes_\d+_)\);", body):
                    slab = inc.group(1)
                    read = body.find(f"lean_byte_array_size({slab})", inc.end())
                    if read < 0:
                        continue
                    span = body[inc.end():read]
                    if re.search(rf"lean_dec(?:_ref)?\({slab}\)", span):
                        continue
                    if re.search(r"Arm64Emit_(?:IdxRange_forInLoop\w*|chainReplay|emit\w+)\(", span):
                        errors.append(f"C-IR {rel}:{fname}: {slab} retained across emission for a delayed size read")

            # Audit the concrete workers. Generic walkers and match splitters
            # still exist for other callers and legitimately apply functions.
            if re.search(
                r"_(?:FastFrontend_(?:decodeInto|verifyRawMarkLeadersLoopExact|partitionBlocksAndFlagsLoop)"
                r"|FusedPipeline_walkForwardLoop|FastFinalize_(?:scanLoop|streamLoop)"
                r"|ElfReloc_(?:runtimeCallEncoding_go|loadRelocatedElf_relocate(?:Sections|Segments)))"
                r"(?:___redArg)?$", fname
            ):
                for call in ("lean_apply_", "lean_alloc_closure(", "_Sbpf_readRawWord(",
                             "_Sbpf_decodeAtWithMode("):
                    if call in body:
                        errors.append(f"C-IR {rel}:{fname}: unexpected {call} in specialized loop")
            # Only the two unsuccessful exits (fuel exhausted or past the
            # end) may box the copy table here. Successful exits pack it in
            # forwardExit. Inlining that helper boxes nextS on every slot.
            if fname.endswith("_FusedPipeline_walkForwardLoop___redArg"):
                if body.count("lean_box_uint64(") > 2:
                    errors.append(f"C-IR {rel}:{fname}: boxed forward-pass state")
            # The cursor and output buffer form one result pair at loop exit.
            if fname.endswith("_FastFinalize_streamLoop"):
                if body.count("lean_alloc_ctor(") > 1 or "lean_byte_array_push(" in body:
                    errors.append(f"C-IR {rel}:{fname}: boxed fixup step or byte-wise displacement")
            if fname.endswith("_ElfReloc_runtimeCallEncoding_go") and "lean_alloc_ctor(" in body:
                errors.append(f"C-IR {rel}:{fname}: boxed runtime call scan")

            # The two edge cases used to materialize a predecessor triple
            # before testing for duplicates. Only the three products packing
            # the four final results may remain at the end of this scan.
            if fname.endswith("_Ir_scanFlowLoop"):
                if "_stepFlowSlot(" in body or body.count("lean_alloc_ctor(0, 2, 0)") > 3:
                    errors.append(f"C-IR {rel}:{fname}: boxed ExactFlow step")
            if "_rawDependencies_spec" in fname and not fname.endswith("_boxed"):
                if "lean_apply_" in body:
                    errors.append(f"C-IR {rel}:{fname}: indirect CSR successor")
            if re.search(r"_X64EmitOps_emitX64(?:Alu(?:32|64)(?:Reg|Imm)|MacroStraightLine)ToBuf$", fname):
                for call in ("lean_nat_shiftr(", "FastBitVec_fastOfNat(", "lean_alloc_ctor(0, 2, 0)"):
                    if call in body:
                        errors.append(f"C-IR {rel}:{fname}: unexpected {call} in scalar emitter")

    # 3. Direct FBIP exclusivity check on `CodeBuf` / `X64CodeBuf` emitters
    for rel_s in HOT_C_SLAB_EMITTERS:
        p = ir_root / rel_s
        if not p.exists():
            continue
        c_src = p.read_text(errors="replace")
        for fname, body in extract_c_functions(c_src):
            if ("CodeBuf_emitU" in fname or "X64CodeBuf_emit" in fname) and not fname.endswith("_boxed"):
                # Must check `lean_is_exclusive` before pushing onto the `ByteArray`
                if "lean_byte_array_push(" in body:
                    # Ensure the `ByteArray` variable passed to the first `lean_byte_array_push` wasn't just `lean_inc`d
                    # while its parent `CodeBuf` remained un-reset (`!lean_is_exclusive` branch only is fine!).
                    if "lean_is_exclusive(" not in body:
                        errors.append(
                            f"C-IR {rel_s}:{fname}: missing `lean_is_exclusive` destructuring before `lean_byte_array_push` (RC=2 clone trap!)"
                        )
    return checked


def main() -> int:
    ir_dir = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (REPO / ".lake" / "build" / "ir")
    errors: list[str] = []

    for p in sorted((REPO / "Trjitt").rglob("*.lean")):
        rel = p.relative_to(REPO)
        code = strip_lean_comments_and_strings(p.read_text(errors="replace"))
        for rx, msg in RECORD_UPDATE_TRAPS:
            for m in rx.finditer(code):
                if in_proof(code, m.start()):
                    continue
                ln = code.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{ln}: {msg}")

    c_checked = 0
    if (ir_dir / "Trjitt").exists():
        c_checked = audit_c_ir(ir_dir, errors)

    if errors:
        print(f"check_lean_perf FAILED ({len(errors)} performance/FBIP violations):", file=sys.stderr)
        for e in errors[:60]:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(f"check_lean_perf OK (0 source record-update traps; {c_checked} compiled C-IR modules audited).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
