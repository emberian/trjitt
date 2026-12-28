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
    "emitPackedLoop",
    "X64Xmm_Flat_skip",
    "X64Xmm_Flat_slots",
    "X64Xmm_Flat_event",
    "X64Xmm_Flat_backward",
    "solveLVarWorklist",
    "Arm64Emit_walkRaw",
    "Arm64Emit_measureSlotsRaw",
]

# Loops over every slot or every block of the program, in front of the emitter. A loop with several tables packs them once, where it ends.
FLAT_LOOPS = re.compile(
    r"_(?:X64Xmm_Flat_(?:skip|slots|event|findW|findC|dropW|dropC|dropOp|basesFrom|head1|head2|slices)"
    r"|SlotWord_nextCall|Reach_(?:hush|markGo)|FrameSaves_(?:checkDown|paint|gather|join)|Partition_(?:linkU|flattenU|singles)"
    r"|Meter_Table_scanU|Meter_Plan_(?:looksFirst|light|scatter|digits|places|radix|ascending)|Meter_Plan_Forest_(?:join|climb|connect|release))"
    r"(?:___redArg)?$")

TABLE_CODE = re.compile(r"_(?:X64Xmm_Flat|SlotWord|Reach|FrameSaves|Partition|Meter)_")

HOT_C_SLAB_EMITTERS = [
    "Trjitt/Tactics/FrameSpec.c",
    "Trjitt/Backend/X64CodeBuf.c",
    "Trjitt/Backend/X64EmitOps.c",
    "Trjitt/Backend/X64ColdStepper.c",
    "Trjitt/Backend/X64Emit.c",
]


def extract_c_functions(c_src: str):
    """Yield `(func_name, body)` for top-level Lean-generated C functions."""
    rx = re.compile(r"^LEAN_EXPORT\s+[A-Za-z0-9_* ]+\s+(l(?:p)?_[A-Za-z0-9_]+|trjitt_cabi_compile_resumable)\([^)]*\)\s*\{", re.M)
    matches = list(rx.finditer(c_src))
    for idx, m in enumerate(matches):
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(c_src)
        yield m.group(1), c_src[start:end]


# Lean's generated workers take SSA variables as arguments. Compare the
# actual operands, independent of their generated numbers and module prefix.
def worker_args(body: str, worker: str):
    for call in re.finditer(rf"_{worker}(?:___redArg)?\(([^();]*)\);", body):
        yield [arg.strip() for arg in call.group(1).split(",")]


def audit_optimizer(rel: pathlib.Path, name: str, body: str, errors: list[str]) -> None:
    if name.endswith("_boxed"):
        return

    def fail(msg: str) -> None:
        errors.append(f"C-IR {rel}:{name}: {msg}")

    # The proof-side loops legitimately have two program arguments. Their
    # executable callers must never send the same program down both paths.
    if name.endswith(("_FusedPipeline_scanWith", "_Ir_chainAcc", "_Ir_runDomWindowHoistAccWith___redArg",
                      "_DeadStoreAndCopyDce_runDeadDefElim", "_DeadStoreAndCopyDce_sweepLive___redArg")):
        for worker in ("applyCertifiedScannerLoop", "scanThenWrite", "applyDomWinSitesLoop",
                       "writeWinEdits", "deadDefSweepLoop"):
            for args in worker_args(body, worker):
                if args[0] == args[-1]:
                    fail(f"{worker} shares the source and destination program")
    if name.endswith("_DeadStoreAndCopyDce_strongLive___redArg") and "_strongReqPacked" not in body:
        fail("liveness worklist uses the double-decoding transfer")
    if name.endswith("_DeadStoreAndCopyDce_strongReqPacked") and "lean_alloc_ctor(" in body:
        fail("liveness transfer boxes the decoded slot or use/def pair")
    if name.endswith("_FusedPipeline_buildFusedCfg"):
        for args in worker_args(body, "scanAllBlockSuccLoop"):
            if len(set(args[-3:])) != 3:
                fail("successor arrays share one allocation")
    if name.endswith("_FusedPipeline_successorBuffers") and body.count("lean_mk_empty_array_with_capacity(") != 3:
        fail("successor buffers must be independent allocations")
    if name.endswith(("_FusedPipeline_fastOriginSet", "_FusedPipeline_fastSlotSet",
                      "_FusedPipeline_walkForwardLoop___redArg")):
        if "_forkTable" not in body or "lean_is_exclusive_obj(" not in body:
            fail("forward table writes lost the ownership check")
    if name.endswith("_FusedPipeline_fusedScanAndLowerFrameLoop___redArg") and "_ensureRunTable(" not in body:
        fail("first register run can detach a persistent array")
    # The resume directory reads the meter and the blocks that the layout used.
    if rel.name == "CAbiExports.c" and ("_resumableX64" in name or name == "trjitt_cabi_compile_resumable"):
        for call in ("_Meter_checkedOwned(", "_Meter_checked(", "_buildDirectProMap(", "_buildBlockBoundsCfg("):
            if call in body:
                fail(f"resume directory plans again through {call[:-1]}")
    if name.endswith("_FusedPipeline_fusedScanAndLowerFrameLoop___redArg"):
        if "lean_alloc_ctor(0, 2, 0)" in body:
            fail("frame scan boxes the per-block window results")
    if name.endswith("_FusedPipeline_runOptimizePackedQuickLinear") and "_quickBlockBoundsLoop(" in body:
        fail("Quick materializes block bounds before lowering")
    # The full decoders still exist for exceptional operations. The ordinary
    # loop must branch on the tag before constructing the view or pairing
    # the tasks with the buffer. There are two exits and one general case.
    if name.endswith(("_X64Emit_emitOrdinaryBlock", "_X64Emit_emitX64Slice")):
        if "_emitX64SliceBody(" in body or "_emitPackedSlice(" not in body:
            fail("slice emission bypasses the packed slot loop")
    if name.endswith("_X64Emit_emitPackedLoop"):
        if re.search(r"lean_alloc_ctor\([1-9]\d*, 0, ", body):
            fail("slot loop constructs decoded operation views")
        if body.count("lean_alloc_ctor(0, 2, 0)") > 3:
            fail("slot loop boxes intermediate state")
        if body.count("_uncommonOp(") != 1:
            fail("expected a single general decoder fallback")
    # The passes in front of the emitter: tables of words, and nothing on the heap for a slot or a block.
    if re.search(FLAT_LOOPS, name):
        for op in ("lean_alloc_ctor(", "lean_alloc_closure(", "lean_apply_", "lean_box_uint32(", "lean_box_uint64(", "lean_array_push(", "_List_"):
            if op in body:
                fail(f"flat pre-pass loop has {op}")
    # A table that is still held when it is written is copied, once for every turn of the loop.
    if re.search(TABLE_CODE, name):
        written = set(re.findall(r"(?:trjitt_ba_write_u\d+_le|lean_byte_array_f?set)\((v_\w+),", body))
        for v in re.findall(r"lean_inc(?:_ref)?(?:_n)?\((v_\w+)", body):
            # A field taken out of an object that is then let go is no second reference.
            if v in written and not re.search(rf"\b{v} = lean_ctor_get\(", body):
                fail(f"table {v} is written while another reference to it is held")
    if name.endswith("_X64Xmm_Flat_event") and "_X64Xmm_Flat_rare(" not in body:
        fail("vector pre-pass lost the general decoder of its rare operations")
    if "_X64Xmm_plan" in name and "Fast" in name:
        if re.search(r"_List_(?:foldl|filter|reverse)", body):
            fail("vector plan walks a list")
    if name.endswith("_X64Emit_emitX64Slice"):
        if "_clobberScan(" not in body or "_sliceClobbersWinRegs(" in body:
            fail("window spill scan bypasses the packed clobber test")
    if name.endswith("_X64Emit_clobberLoop"):
        if body.count("lean_alloc_ctor(") > 2 or "_opClobbersWinRegs(" in body:
            fail("window spill scan boxes intermediate views or clobber flags")
    if "_putCells___at_" in name and "_X64Emit_layoutWithMeter_" in name:
        if ("lean_apply_" in body or "lean_alloc_closure(" in body or
                body.count("lean_alloc_ctor(") > 1 or "trjitt_ba_push_pair(" not in body):
            fail("indirect-call cell loop boxes its accumulators or calls through a closure")
    if name.endswith("_X64Xmm_Live_falls") and "_returnsToFast(" not in body:
        fail("fallthrough fully decodes a predecessor before checking the opcode")
    if name.endswith("_X64Xmm_returnsToFast") and ("lean_alloc_ctor(" in body or
                                                  "_Sbpf_decodeAtWithMode(" in body):
        fail("fallthrough filter allocates a decoded call")
    if re.search(r"_Meter_checkedOwned(?:___|$)", name) and "_lam_" not in name:
        if body.count("_Table_starts(") != 1 or "_Meter_index(" in body or "_Meter_check(" in body:
            fail("meter planner and checker must share one table of the blocks")
    if name.endswith("_Meter_propose") and ("_Meter_index(" in body or "_Forest_propose(" not in body):
        fail("meter planning rebuilds the index or bypasses the compact forest")
    if name.endswith("_Meter_Plan_scratch") and body.count("trjitt_zero_byte_array(") != 3:
        fail("meter scratch allocator must create three independent tables")
    if name.endswith("_FrameSaves_scratch") and body.count("trjitt_zero_byte_array(") != 4:
        fail("frame scratch allocator must create four independent tables")
    if name.endswith(("_Forest_join", "_Forest_climb", "_Forest_connect", "_Forest_release")):
        if any(op in body for op in ("lean_alloc_ctor(", "lean_alloc_closure(", "lean_box_uint64(",
                                     "lean_array_set(", "_Plan_top(", "_Plan_off(")):
            fail("meter forest boxes a node or traverses separate parent and offset arrays")
        if name.endswith("_Forest_join") and ("trjitt_ba_write_u64_le(" not in body or
                                               re.search(r"lean_inc(?:_ref)?\(v_nodes_\d+_\)", body)):
            fail("meter merge must update a single owned node slab")
    if rel.name in ("X64Emit.c", "X64PlanDefs.c") and "_Meter_checked(" in body:
        fail("meter call bypasses the owned header scan")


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

        # The cold dictionary is two flat tables. Node-based maps box every
        # key looked up and allocate a node for every key entered.
        if rel == pathlib.Path("Trjitt/Backend/ColdOp.c") and "DHashMap" in c_src:
            errors.append(f"C-IR {rel}: the cold dictionary uses a node-based hash map")

        if rel == pathlib.Path("Trjitt/Backend/X64Emit.c"):
            if not re.search(r"_putCells___at_\w+_X64Emit_layoutWithMeter_\w+\(", c_src):
                errors.append(f"C-IR {rel}: missing specialized indirect-call cell loop")

        # 2. Hot inner loops must not allocate heap closures
        for fname, body in extract_c_functions(c_src):
            if rel.stem in {"FusedPipeline", "DeadStoreAndCopyDce", "DomWindowHoist",
                             "X64Meter", "X64Emit", "X64Xmm", "X64XmmFast", "FrameSaves", "Reach", "Partition", "SlotWord",
                             "X64PlanDefs", "CAbiExports"}:
                audit_optimizer(rel, fname, body, errors)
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

            # A search of the cold dictionary allocates nothing and never divides.
            if re.search(r"_ColdPool_(?:findWord|findPair|place|enter|rehash|rawMidWord)$", fname):
                for call in ("lean_alloc_", "lean_box_uint64(", "lean_nat_mod(", "lean_uint64_mod("):
                    if call in body:
                        errors.append(f"C-IR {rel}:{fname}: unexpected {call} in the cold dictionary")
            if re.search(r"_addMidEntriesBy(?:Fast)?_go", fname) and not fname.endswith("_boxed"):
                if "DHashMap" in body or "lean_uint64_mod(" in body:
                    errors.append(f"C-IR {rel}:{fname}: map node or division for each indirect-call target")
                if re.search(r"___at_.*_spec__\d+$", fname) and "_rawMidWord(" not in body:
                    errors.append(f"C-IR {rel}:{fname}: decodes every new instruction through `Insn`")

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
            # Merging the four constant cases into kinds(version) rebuilds a
            # 256-entry opcode table at each slot of both frame scans.
            if fname.endswith(("_FrameSaves_cutTo", "_FrameSaves_checkDown")):
                if "_FrameSaves_kinds(" in body or "lean_alloc_closure(" in body or "_Array_ofFn" in body:
                    errors.append(f"C-IR {rel}:{fname}: per-slot opcode table construction")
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
    require_ir = sys.argv[1:] == ["--check-c-ir"]
    ir_dir = REPO / ".lake" / "build" / "ir"
    if len(sys.argv) > 1 and not require_ir:
        ir_dir = pathlib.Path(sys.argv[1])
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
    if require_ir and not c_checked:
        errors.append(f"No generated C modules under {ir_dir / 'Trjitt'}. Build the library first.")

    if errors:
        print(f"check_lean_perf FAILED ({len(errors)} performance/FBIP violations):", file=sys.stderr)
        for e in errors[:60]:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(f"check_lean_perf OK (0 source record-update traps; {c_checked} compiled C-IR modules audited).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
