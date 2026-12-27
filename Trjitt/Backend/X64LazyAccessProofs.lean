import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyWidthSteps
import Trjitt.Backend.X64LazyEmitProofs

/-!
# Memory accesses of the lazy and compact x86-64 emitters

`X64Lazy.emitOp` turns a guest load or store into one of three things: a direct `[rbp + disp]`
frame access, an access through a pointer in `rdx` obtained from a probe helper, or the eager
backend's slow path. This file states which one it picks, and proves over `ZellicX86` that the
first two leave the host in the state related to the guest step, for every access width.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.IndexedWinGuard

/-! ## Which code `emitOp` emits -/

/-- The test `emitOp` applies before using a direct frame access: the base is `r10` itself, the
    program has fixed 4 KiB frames, and the access lies inside `[r10 - 4096, r10)`. -/
def frameOk (ir : PackedIrProg) (base : Sbpf.Reg) (off : Int16) (w : MemWidth) : Bool :=
  base == 10 && fixedFrame4K ir.version ir.cfg &&
    off.toInt ≥ -4096 && off.toInt + w.bytes.toNat ≤ 0

/-- The ops `emitOp` handles itself; every other op goes to the eager per-op emitter. -/
def lazyOwned : IrOpView → Bool
  | .ldx .. | .stx .. | .stImm .. | .callImm .. | .callReg .. | .exit => true
  | _ => false

theorem emitOp_ordinary (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (op : IrOpView) (direct : Bool) (h : lazyOwned op = false) :
    emitOp ir plan st pc refund op direct = emitX64Op ir plan st pc op (refund + 1) 0 false false := by
  cases op <;> simp only [lazyOwned, reduceCtorEq] at h <;> rfl

theorem emitOp_ldx_frame (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (d r : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = true) :
    emitOp ir plan st pc refund (.ldx w d r off) direct =
      st.withCb fun b => emitX64FastFrameLoad b w d off := by
  unfold frameOk at h
  simp only [emitOp, h, ↓reduceIte]

theorem emitOp_ldx_far (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (d r : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = false)
    (hpc : pc ≥ 0x400000) :
    emitOp ir plan st pc refund (.ldx w d r off) direct =
      emitX64Op ir plan st pc (.ldx w d r off) (refund + 1) 0 false false := by
  unfold frameOk at h
  simp only [emitOp, h, hpc, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_ldx_probe (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (d r : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = false)
    (hpc : pc < 0x400000) :
    emitOp ir plan st pc refund (.ldx w d r off) direct =
      memory st pc refund false w r off fun b => emitX64FastWinLoad b 0 w d 0 := by
  unfold frameOk at h
  have hpc' : ¬ pc ≥ 0x400000 := by omega
  simp only [emitOp, h, hpc', Bool.false_eq_true, ↓reduceIte]

theorem emitOp_stx_frame (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r src : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = true) :
    emitOp ir plan st pc refund (.stx w r src off) direct =
      st.withCb fun b => emitX64FastFrameStoreReg b w src off := by
  unfold frameOk at h
  simp only [emitOp, h, ↓reduceIte]

theorem emitOp_stx_far (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r src : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = false)
    (hpc : pc ≥ 0x400000) :
    emitOp ir plan st pc refund (.stx w r src off) direct =
      emitX64Op ir plan st pc (.stx w r src off) (refund + 1) 0 false false := by
  unfold frameOk at h
  simp only [emitOp, h, hpc, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_stx_probe (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r src : Sbpf.Reg) (off : Int16) (direct : Bool) (h : frameOk ir r off w = false)
    (hpc : pc < 0x400000) :
    emitOp ir plan st pc refund (.stx w r src off) direct =
      memory st pc refund true w r off fun b => emitX64FastWinStoreReg b 0 w src 0 := by
  unfold frameOk at h
  have hpc' : ¬ pc ≥ 0x400000 := by omega
  simp only [emitOp, h, hpc', Bool.false_eq_true, ↓reduceIte]

theorem emitOp_stImm_frame (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (imm : Int32) (direct : Bool)
    (h : frameOk ir r off w = true) :
    emitOp ir plan st pc refund (.stImm w r off imm) direct =
      st.withCb fun b => emitX64FastFrameStoreImm b w off imm := by
  unfold frameOk at h
  simp only [emitOp, h, ↓reduceIte]

theorem emitOp_stImm_far (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (imm : Int32) (direct : Bool)
    (h : frameOk ir r off w = false) (hpc : pc ≥ 0x400000) :
    emitOp ir plan st pc refund (.stImm w r off imm) direct =
      emitX64Op ir plan st pc (.stImm w r off imm) (refund + 1) 0 false false := by
  unfold frameOk at h
  simp only [emitOp, h, hpc, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_stImm_probe (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (imm : Int32) (direct : Bool)
    (h : frameOk ir r off w = false) (hpc : pc < 0x400000) :
    emitOp ir plan st pc refund (.stImm w r off imm) direct =
      memory st pc refund true w r off fun b => emitX64FastWinStoreImm b 0 w 0 imm := by
  unfold frameOk at h
  have hpc' : ¬ pc ≥ 0x400000 := by omega
  simp only [emitOp, h, hpc', Bool.false_eq_true, ↓reduceIte]

/-- A call whose target is out of range or the second half of an `LDDW` takes the eager path,
    which emits the `invalidCallTarget` trap. -/
theorem emitOp_callImm_unresolved (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (dest : UInt32) (direct : Bool)
    (h : (decide (dest.toNat ≥ ir.numSlots) || ir.rawText.get! (8 * dest.toNat) == 0) = true) :
    emitOp ir plan st pc refund (.callImm dest) direct =
      emitX64Op ir plan st pc (.callImm dest) (refund + 1) 0 false false := by
  simp only [emitOp, h, ↓reduceIte]

theorem emitOp_callImm_direct (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (dest : UInt32)
    (h : (decide (dest.toNat ≥ ir.numSlots) || ir.rawText.get! (8 * dest.toNat) == 0) = false) :
    emitOp ir plan st pc refund (.callImm dest) true =
      st.withCb fun b =>
        emitCallFixup (emitMov32ri (emitLeaRipFixup b rdx dest) rcx pc.toUInt32)
          st.targets.coldMidShared := by
  simp only [emitOp, h, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_callImm_resolve (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (dest : UInt32)
    (h : (decide (dest.toNat ≥ ir.numSlots) || ir.rawText.get! (8 * dest.toNat) == 0) = false) :
    emitOp ir plan st pc refund (.callImm dest) false =
      st.withCb fun b =>
        emitCallFixup (emitMov32ri (emitMov32ri b rdx dest) rcx pc.toUInt32)
          st.targets.winExtLoad := by
  simp only [emitOp, h, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_callReg (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (reg : Sbpf.Reg) (direct : Bool) :
    emitOp ir plan st pc refund (.callReg reg) direct =
      st.withCb fun b =>
        emitCallFixup (emitMov32ri (emitLoadGuestReg b rdx reg) rcx pc.toUInt32)
          st.targets.winExtStore := rfl

theorem emitOp_exit (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (direct : Bool) :
    emitOp ir plan st pc refund .exit direct =
      st.withCb fun b => emitJmpFixup (emitMov32ri b rcx pc.toUInt32) st.targets.oocPureWide := rfl

/-! ### The lowered forms `emitRunLoop` hands to `emitOp` -/

theorem x64FrameDisp_zero (adj : Int16) : x64FrameDisp 0 adj = adj := by
  unfold x64FrameDisp
  simp

theorem initial_frameBias (n : Nat) : (initial n).targets.frameBias = 0 := rfl

theorem mkFixedTargets_frameBias (n : Nat) : (mkFixedTargets n).frameBias = 0 := rfl

theorem emitOp_fastFrameLoad (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (w : MemWidth) (d : Sbpf.Reg) (adj : Int16) (direct : Bool)
    (hbias : st.targets.frameBias = 0) :
    emitOp ir plan st pc refund (.fastFrameLoad w d adj) direct =
      st.withCb fun b => emitX64FastFrameLoad b w d adj := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte, hbias, x64FrameDisp_zero]

theorem emitOp_fastFrameStoreReg (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (w : MemWidth) (src : Sbpf.Reg) (adj : Int16) (direct : Bool)
    (hbias : st.targets.frameBias = 0) :
    emitOp ir plan st pc refund (.fastFrameStoreReg w src adj) direct =
      st.withCb fun b => emitX64FastFrameStoreReg b w src adj := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte, hbias, x64FrameDisp_zero]

theorem emitOp_fastFrameStoreImm (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (w : MemWidth) (adj : Int16) (imm : Int32) (direct : Bool)
    (hbias : st.targets.frameBias = 0) :
    emitOp ir plan st pc refund (.fastFrameStoreImm w adj imm) direct =
      st.withCb fun b => emitX64FastFrameStoreImm b w adj imm := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte, hbias, x64FrameDisp_zero]

theorem emitOp_fastWinLoad (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (ws : UInt8) (w : MemWidth) (dst base : Sbpf.Reg) (origOff : Int16)
    (delta : UInt16) (direct : Bool) :
    emitOp ir plan st pc refund (.fastWinLoad ws w dst base origOff delta) direct =
      st.withCb fun b => emitX64FastWinLoad b ws w dst delta := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_fastWinStoreReg (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (ws : UInt8) (w : MemWidth) (base src : Sbpf.Reg) (origOff : Int16)
    (delta : UInt16) (direct : Bool) :
    emitOp ir plan st pc refund (.fastWinStoreReg ws w base src origOff delta) direct =
      st.withCb fun b => emitX64FastWinStoreReg b ws w src delta := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte]

theorem emitOp_fastWinStoreImm (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (ws : UInt8) (w : MemWidth) (base : Sbpf.Reg) (origOff : Int16)
    (delta : UInt16) (imm : Int32) (direct : Bool) :
    emitOp ir plan st pc refund (.fastWinStoreImm ws w base origOff delta imm) direct =
      st.withCb fun b => emitX64FastWinStoreImm b ws w delta imm := by
  rw [emitOp_ordinary _ _ _ _ _ _ _ rfl]
  simp only [emitX64Op, Bool.false_eq_true, ↓reduceIte]

/-! ## One load, one store: any width, any base register, any guest region -/

/-- A `w`-byte load through a host register that points `regOff` bytes into guest region `rid`
    sets guest register `dst` to `readRegionBytes` there. Nothing else in the process changes,
    and no host register other than `hostReg dst`. -/
theorem memLoadWidth_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (vm : VmState) (s : State)
    (w : MemWidth) (dst : Fin 10) (base : X64Reg) (disp : Int32) (rid : MemRegionId)
    (regOff : Nat)
    (hem : EmittedAt b (emitMemLoadWidth b w (hostReg dst) base disp) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .read)
    (hin : regOff + w.bytes.toNat ≤ (getRegion vm.mem rid).data.size)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 =
      Addr.add (arena.regionPtr rid) regOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitMemLoadWidth b w (hostReg dst) base disp).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst.val.toUInt8 (readRegionBytes (getRegion vm.mem rid) w regOff)) s' ∧
      s'.cpu.rflags.ac = false ∧
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      ∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMemLoadWidth_bytes b w (hostReg dst) base disp)
  have hrgn := hmap.region_synced rid
  have hlenR : (getRegion vm.mem rid).data.size = arena.regionLen rid := hrgn.1
  refine (step_memLoadWidth_ac prof s w (hostReg dst) base disp (arena.regionSpan rid) regOff
    hrel.1 hac hperm (by dsimp only [NativeArena.regionSpan]; omega) hea
    (by rw [hrip]; exact hb)).mono fun s' ⟨hst1, hfl1⟩ => ?_
  have hval := readBytesW_of_regionSynced (arena.regionPtr rid) (getRegion vm.mem rid)
    s.proc.mm.mem w regOff hrgn.2 hin
  refine ⟨by rw [hst1.rip_eq, hrip, addr_add_add, hsz],
          loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq,
          x64SimRel_setReg hrel (fin10_lt10 dst) _ hst1.tf_false
            (by rw [hst1.gprs_eq, show (⟨dst.val.toUInt8.toNat, fin10_lt10 dst⟩ : Fin 10) = dst from
                    Fin.ext (fin10_toUInt8_toNat dst), gprs_get_set_self]; exact hval)
            (fun i hi => by
              have hne : hostReg dst ≠ hostReg i := hostReg_ne_of_ne (fun h => by
                subst h; rw [fin10_toUInt8_toNat] at hi; exact hi rfl)
              rw [hst1.gprs_eq, gprs_get_set_ne _ hne]),
          by rw [hfl1]; exact hac,
          hst1.proc_eq, hst1.pkru_eq,
          fun r hr => by rw [hst1.gprs_eq, gprs_get_set_ne _ (Ne.symm hr)]⟩

/-- What a host store leaves behind: code still loaded, the guest memory image updated by the
    guest-side write, every access permission as before, and every register as before, except
    `rax` when the store had to materialize an immediate in it (`scratch = true`). -/
structure StoreDone (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (m' : GuestMem) (s s' : State) (rip' : Addr) (scratch : Bool) : Prop where
  rip    : s'.cpu.rip = rip'
  loaded : CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  noAlias : X86PrivNoAlias s'.proc.mm.mem
  mapped : X86GuestMemMapped arena m' s'.proc.mm.mem
  gpr    : ∀ r : X64Reg, (scratch = true → r ≠ rax) → s'.cpu.gpr.get r = s.cpu.gpr.get r
  pkru   : s'.cpu.pkru = s.cpu.pkru
  perm   : ∀ (sp : HostSpan) (acc : Access),
    X86SpanPerm prof.feat s sp acc → X86SpanPerm prof.feat s' sp acc

/-- A store keeps the guest registers in place. -/
theorem StoreDone.simRel {prof : Profile} {arena : NativeArena} {buf : ByteArray} {m' : GuestMem}
    {s s' : State} {rip' : Addr} {scratch : Bool} {vm : VmState}
    (h : StoreDone prof arena buf m' s s' rip' scratch) (hrel : X64SimRel vm s) :
    X64SimRel vm s' :=
  ⟨h.tf, hrel.2.1, fun i => by rw [h.gpr _ (fun _ => hostReg_ne_rax i)]; exact hrel.2.2 i⟩

/-- A `w`-byte store of the low bytes of `val`, held in host register `src`, through a host
    register that points `regOff` bytes into a writable guest region `rid`. -/
theorem memStoreWidth_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (m : GuestMem) (s : State)
    (w : MemWidth) (src : X64Reg) (val : UInt64) (base : X64Reg) (disp : Int32)
    (rid : MemRegionId) (hneRo : rid ≠ .rodata) (regOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitMemStoreWidth b w base disp src) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena m s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : regOff + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hsrc : s.cpu.gpr.get src = val.toBitVec)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 =
      Addr.add (arena.regionPtr rid) regOff) :
    ExecSteps prof 1 s (fun s' =>
      StoreDone prof arena buf (writeRegionBytes m rid regOff w val) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitMemStoreWidth b w base disp src).bytes.size - b.bytes.size))) false) := by
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMemStoreWidth_bytes b w base disp src)
  have hrgn := hmap.region_synced rid
  have hlenR : (getRegion m rid).data.size = arena.regionLen rid := hrgn.1
  have hw8 := (memWidth_bytes_pos w).2
  refine (step_memStoreWidth prof s w base disp src (arena.regionSpan rid) regOff htf hac hperm
    (by dsimp only [NativeArena.regionSpan]; omega) hea (by rw [hrip]; exact hb)).mono
    fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr'⟩ => ?_
  have hblen : (ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * w.bytes.toNat)) w.bytes.toNat).length =
      w.bytes.toNat := zellicX86_toBytesLE_length _ _
  have hbs : ∀ k (hk : k < (ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * w.bytes.toNat))
        w.bytes.toNat).length),
      (ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * w.bytes.toNat)) w.bytes.toNat)[k] =
        (u64ByteLE val k).toBitVec := fun k hk =>
    zellicX86_toBytesLE_setWidth_eq_u64ByteLE val w.bytes.toNat k hw8 (by rw [hblen] at hk; exact hk)
  have hmem' : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (arena.regionPtr rid) regOff)
      (ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * w.bytes.toNat)) w.bytes.toNat) := by
    rw [hproc, ← hsrc]; rfl
  generalize ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * w.bytes.toNat)) w.bytes.toNat = bs
    at hblen hbs hmem'
  have hmapped : ∀ k, k < w.bytes.toNat →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) regOff) k))).isSome = true := by
    intro k hk
    have hchk := (hperm (regOff + k) (by dsimp only [NativeArena.regionSpan]; omega)).2
    rw [← addr_add_add] at hchk
    exact x86_mapped_of_check_none hchk
  have h1 : s'.cpu.rip = Addr.add arena.codeSpan.base
      (off + ((emitMemStoreWidth b w base disp src).bytes.size - b.bytes.size)) := by
    rw [hrip', hrip, addr_add_add, hsz]
  have hinT : regOff + bs.length ≤ (arena.regionSpan rid).len := by
    rw [hblen]; dsimp only [NativeArena.regionSpan]; omega
  have h2 : CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf :=
    loadedX64_writeBytes_disjoint_span (targetSpan := arena.regionSpan rid)
      (codeSpan := arena.codeSpan) (off := regOff) (bs := bs) hmem' hpkru hna
      (hdisj.region_canonical rid) hdisj.code_canonical (hdisj.region_disjoint_code rid)
      hinT hbufLen hload
  have h3 : X86PrivNoAlias s'.proc.mm.mem := by
    rw [hmem']; exact x86_writeBytes_preserves_noAlias _ _ _ hna
  have h4 : X86GuestMemMapped arena (writeRegionBytes m rid regOff w val) s'.proc.mm.mem := by
    rw [hmem']
    exact x86_guestMemMapped_writeRegionW arena m s.proc.mm.mem rid hneRo regOff w val bs hblen hbs
      hdisj hna hmap hin hmapped
  have h5 : ∀ (sp : HostSpan) (acc : Access),
      X86SpanPerm prof.feat s sp acc → X86SpanPerm prof.feat s' sp acc := by
    intro sp acc hp i hi
    obtain ⟨hcan, hchk⟩ := hp i hi
    refine ⟨hcan, ?_⟩
    rw [hmem', hpkru, x86_writeBytes_preserves_check _ prof.feat _ acc _ _ bs hna]
    exact hchk
  exact ⟨h1, h2, htf', hac', h3, h4, fun r _ => by rw [hgpr'], hpkru, h5⟩


/-! ## Storing an immediate -/

/-- `XOR r32, r32` keeps `AC`. -/
theorem step_xor32rr_ac (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr .xor dst dst)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (alu32rr .xor dst dst).length)
        (s.cpu.gpr.set dst 0#64) (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f .xor dst dst) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [Rflags.arith, hac]

/-- `MOV r64, simm32` keeps every flag but `RF`. -/
theorem step_mov64ri32_flags (prof : Profile) (s : State) (dst : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64ri32 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 7) (s.cpu.gpr.set dst (imm.toBitVec.signExtend 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64ri32 prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp [hsext, heq, setWidth_64_self]

/-- `emitSext32Compact` leaves `sext32To64 imm` in `dst`, the process untouched and `AC` clear. -/
theorem sext32Compact_step (prof : Profile) (s : State) (b : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (dst : X64Reg) (imm : Int32)
    (hem : EmittedAt b (emitSext32Compact b dst imm) buf off)
    (hrip : s.cpu.rip = base.add off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (base.add (off + ((emitSext32Compact b dst imm).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set dst (sext32To64 imm).toBitVec) ∧ s'.cpu.rflags.ac = false) := by
  unfold emitSext32Compact at hem ⊢
  by_cases hi0 : (imm == 0) = true
  · have hi0' : imm = 0 := beq_iff_eq.mp hi0
    subst hi0'
    simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitAlu32rr_bytes b .xor dst dst)
    refine (step_xor32rr_ac prof s dst htf hac (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_
    refine ⟨⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz], hst.tf_false, ?_, hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩, hfl⟩
    rw [hst.gprs_eq]; rfl
  · simp only [hi0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    by_cases hnn : imm.toInt ≥ 0
    · simp only [hnn, ↓reduceIte] at hem ⊢
      obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov32ri_bytes b dst imm.toUInt32)
      have hsext_eq : imm.toUInt32.toBitVec.setWidth 64 = (sext32To64 imm).toBitVec := by
        rw [sext32To64_toBitVec]
        have hmsb : imm.toBitVec.msb = false := by
          rw [BitVec.msb_eq_toInt]
          have hnn' : ¬ (imm.toBitVec.toInt < 0) := by change ¬ (imm.toInt < 0); omega
          exact decide_eq_false hnn'
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_signExtend, hmsb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rfl
      refine (step_mov32ri_flags prof s dst imm.toUInt32 htf (by rw [hrip]; exact hb)).mono
        fun s' ⟨hst, hfl⟩ => ?_
      refine ⟨⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz], hst.tf_false, ?_, hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩,
        by rw [hfl]; exact hac⟩
      rw [hst.gprs_eq, hsext_eq]
    · simp only [hnn, ↓reduceIte] at hem ⊢
      obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64ri32_bytes b dst imm)
      have hlen7 : (mov64ri32 dst imm).length = 7 := rfl
      refine (step_mov64ri32_flags prof s dst imm htf (by rw [hrip]; exact hb)).mono
        fun s' ⟨hst, hfl⟩ => ?_
      refine ⟨⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz, hlen7], hst.tf_false, ?_, hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩,
        by rw [hfl]; exact hac⟩
      rw [hst.gprs_eq, sext32To64_toBitVec]

/-- Host steps an immediate store takes: one `MOV [m], imm32` for a dword and for a nonzero qword,
    or a constant load into `rax` followed by the store. -/
def storeImmSteps (w : MemWidth) (imm : Int32) : Nat :=
  match w with
  | .b4 => 1
  | .b8 => if imm == 0 then 2 else 1
  | _ => 2

/-- `MOV qword [base + disp], imm32`: the immediate is sign-extended. -/
theorem step_mov64mi (prof : Profile) (s : State) (base : X64Reg) (disp imm : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64mi base disp imm)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE (sext32To64 imm).toBitVec 8))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov64mi base disp imm).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  have hu := decode_sext32_64_toNat imm.toUInt32
  rw [sext32To64_toBitVec]
  exact ⟨_, rfl, ⟨by simp [State.withMem, hu], rfl, rfl, htf, hac, rfl⟩⟩

theorem isPrefix_emitSext32Compact (b : CodeBuf) (dst : X64Reg) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitSext32Compact b dst imm).bytes := by
  unfold emitSext32Compact
  split
  · rw [emitAlu32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  · split
    · rw [emitMov32ri_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    · rw [emitMov64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMemStoreWidth (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32)
    (src : X64Reg) : CodeBuf.IsPrefix b.bytes (emitMemStoreWidth b w base disp src).bytes := by
  rw [emitMemStoreWidth_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem toBytesLE_imm32_eq_u64ByteLE (imm : Int32) (k : Nat)
    (hk : k < (ZellicX86.toBytesLE imm.toUInt32.toBitVec 4).length) :
    (ZellicX86.toBytesLE imm.toUInt32.toBitVec 4)[k] = (u64ByteLE (sext32To64 imm) k).toBitVec := by
  have hk4 : k < 4 := by rwa [zellicX86_toBytesLE_length] at hk
  have h := zellicX86_toBytesLE_setWidth_eq_u64ByteLE (sext32To64 imm) 4 k (by omega) hk4
  have hw : (sext32To64 imm).toBitVec.setWidth (8 * 4) = imm.toUInt32.toBitVec := by
    rw [sext32To64_toBitVec]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : i < 32 := hi
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi32]
    intro _
    omega
  rw [← h]
  congr 1
  rw [hw]

/-- One instruction that wrote the little-endian bytes of `v` and moved on is a finished store. -/
private theorem storeDone_of_write {prof : Profile} {arena : NativeArena} {buf : ByteArray} {m : GuestMem} {s s' : State}
    {rip' : Addr} {rid : MemRegionId} {regOff : Nat} {w : MemWidth} {v : UInt64} (bs : List Byte)
    (hneRo : rid ≠ .rodata) (hdisj : NativeArenaDisjoint arena)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hna : X86PrivNoAlias s.proc.mm.mem) (hmap : X86GuestMemMapped arena m s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : regOff + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hblen : bs.length = w.bytes.toNat)
    (hbs : ∀ (k : Nat) (hk : k < bs.length), bs[k] = (u64ByteLE v k).toBitVec)
    (hmem' : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (arena.regionPtr rid) regOff) bs)
    (hpkru : s'.cpu.pkru = s.cpu.pkru) (hrip' : s'.cpu.rip = rip')
    (htf' : s'.cpu.rflags.tf = false) (hac' : s'.cpu.rflags.ac = false) (hgpr' : s'.cpu.gpr = s.cpu.gpr) :
    StoreDone prof arena buf (writeRegionBytes m rid regOff w v) s s' rip' true := by
  have hlenR : (getRegion m rid).data.size = arena.regionLen rid := (hmap.region_synced rid).1
  have hmapped : ∀ k, k < w.bytes.toNat →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) regOff) k))).isSome = true := by
    intro k hk
    have hchk := (hperm (regOff + k) (by dsimp only [NativeArena.regionSpan]; omega)).2
    rw [← addr_add_add] at hchk
    exact x86_mapped_of_check_none hchk
  have hinT : regOff + bs.length ≤ (arena.regionSpan rid).len := by
    rw [hblen]; dsimp only [NativeArena.regionSpan]; omega
  have h2 : CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf :=
    loadedX64_writeBytes_disjoint_span (targetSpan := arena.regionSpan rid)
      (codeSpan := arena.codeSpan) (off := regOff) (bs := bs) hmem' hpkru hna
      (hdisj.region_canonical rid) hdisj.code_canonical (hdisj.region_disjoint_code rid)
      hinT hbufLen hload
  have h4 : X86GuestMemMapped arena (writeRegionBytes m rid regOff w v) s'.proc.mm.mem := by
    rw [hmem']
    exact x86_guestMemMapped_writeRegionW arena m s.proc.mm.mem rid hneRo regOff w v bs hblen hbs hdisj hna hmap hin hmapped
  refine ⟨hrip', h2, htf', hac', by rw [hmem']; exact x86_writeBytes_preserves_noAlias _ _ _ hna, h4,
    fun r _ => by rw [hgpr'], hpkru, ?_⟩
  intro sp acc hp i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  refine ⟨hcan, ?_⟩
  rw [hmem', hpkru, x86_writeBytes_preserves_check _ prof.feat _ acc _ _ bs hna]
  exact hchk

/-- A `w`-byte store of `sext32To64 imm` through a host register other than `rax` that points
    `regOff` bytes into a writable guest region. -/
theorem memStoreImm_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (m : GuestMem) (s : State)
    (w : MemWidth) (base : X64Reg) (hbase : base ≠ rax) (disp : Int32) (imm : Int32)
    (rid : MemRegionId) (hneRo : rid ≠ .rodata) (regOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitFastStoreImmAt b w base disp imm) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena m s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : regOff + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 =
      Addr.add (arena.regionPtr rid) regOff) :
    ExecSteps prof (storeImmSteps w imm) s (fun s' =>
      StoreDone prof arena buf (writeRegionBytes m rid regOff w (sext32To64 imm)) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitFastStoreImmAt b w base disp imm).bytes.size - b.bytes.size))) true) := by
  by_cases hw4 : w = .b4
  · subst hw4
    simp only [emitFastStoreImmAt, storeImmSteps] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov32mi_bytes b base disp imm.toUInt32)
    have hrgn := hmap.region_synced rid
    have hlenR : (getRegion m rid).data.size = arena.regionLen rid := hrgn.1
    have hin4 : regOff + 4 ≤ (getRegion m rid).data.size := hin
    refine (step_mov32mi prof s base disp imm.toUInt32 (arena.regionSpan rid) regOff htf hac hperm
      (by dsimp only [NativeArena.regionSpan]; omega) hea (by rw [hrip]; exact hb)).mono
      fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr'⟩ => ?_
    exact storeDone_of_write (ZellicX86.toBytesLE imm.toUInt32.toBitVec 4) hneRo hdisj hload hbufLen hna hmap hperm hin
      (zellicX86_toBytesLE_length _ _) (toBytesLE_imm32_eq_u64ByteLE imm) (by rw [hproc]; rfl) hpkru
      (by rw [hrip', hrip, addr_add_add, hsz]) htf' hac' hgpr'
  by_cases hw8 : w = .b8 ∧ (imm == 0) = false
  · obtain ⟨rfl, hz⟩ := hw8
    simp only [emitFastStoreImmAt, storeImmSteps, hz, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64mi_bytes b base disp imm)
    have hlenR : (getRegion m rid).data.size = arena.regionLen rid := (hmap.region_synced rid).1
    have hin8 : regOff + 8 ≤ (getRegion m rid).data.size := hin
    refine (step_mov64mi prof s base disp imm (arena.regionSpan rid) regOff htf hac hperm
      (by dsimp only [NativeArena.regionSpan]; omega) hea (by rw [hrip]; exact hb)).mono
      fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr'⟩ => ?_
    refine storeDone_of_write (ZellicX86.toBytesLE (sext32To64 imm).toBitVec 8) hneRo hdisj hload hbufLen hna hmap hperm hin
      (zellicX86_toBytesLE_length _ _) (fun k hk => ?_) (by rw [hproc]; rfl) hpkru
      (by rw [hrip', hrip, addr_add_add, hsz]) htf' hac' hgpr'
    have hk8 : k < 8 := by rwa [zellicX86_toBytesLE_length] at hk
    have h := zellicX86_toBytesLE_setWidth_eq_u64ByteLE (sext32To64 imm) 8 k (Nat.le_refl 8) hk8
    simp only [show (sext32To64 imm).toBitVec.setWidth (8 * 8) = (sext32To64 imm).toBitVec from BitVec.setWidth_eq _] at h
    exact h
  · have hzero (e : w = .b8) : (imm == 0) = true := by
      cases h : imm == 0
      · exact absurd ⟨e, h⟩ hw8
      · rfl
    have hform : emitFastStoreImmAt b w base disp imm =
        emitMemStoreWidth (emitSext32Compact b rax imm) w base disp rax := by
      cases w <;> first | rfl | exact absurd rfl hw4 | simp only [emitFastStoreImmAt, hzero rfl, ↓reduceIte]
    have hsteps : storeImmSteps w imm = 1 + 1 := by
      cases w <;> first | rfl | exact absurd rfl hw4 | simp only [storeImmSteps, hzero rfl, ↓reduceIte]
    rw [hform] at hem ⊢
    rw [hsteps]
    obtain ⟨hem1, hem2⟩ := emittedAt_split (isPrefix_emitSext32Compact b rax imm).1
      (isPrefix_emitMemStoreWidth _ w base disp rax) hem
    refine (sext32Compact_step prof s b buf arena.codeSpan.base off rax imm hem1 hrip hload htf
      hac).trans fun s1 ⟨hst1, hac1⟩ => ?_
    have hmem1 : s1.proc.mm.mem = s.proc.mm.mem := by rw [hst1.proc_eq]
    have hbase1 : s1.cpu.gpr.get base = s.cpu.gpr.get base := by
      rw [hst1.gprs_eq, gprs_get_set_ne _ (Ne.symm hbase)]
    have hstore := memStoreWidth_sound prof arena (emitSext32Compact b rax imm) buf
      (off + ((emitSext32Compact b rax imm).bytes.size - b.bytes.size)) m s1 w rax
      (sext32To64 imm) base disp rid hneRo regOff hdisj hem2 hst1.rip_eq
      (loadedX64_of_same_mem_pkru hload hmem1 hst1.pkru_eq) hbufLen hst1.tf_false hac1
      (by rw [hmem1]; exact hna) (by rw [hmem1]; exact hmap)
      (x86_spanPerm_of_same_mem_pkru hperm hmem1 hst1.pkru_eq) hin
      (by rw [hst1.gprs_eq, gprs_get_set_self]) (by rw [hbase1]; exact hea)
    refine hstore.mono fun s' hd => ?_
    have hle1 := (isPrefix_emitSext32Compact b rax imm).1
    have hle2 := (isPrefix_emitMemStoreWidth (emitSext32Compact b rax imm) w base disp rax).1
    refine ⟨by rw [hd.rip]; congr 1; omega, hd.loaded, hd.tf, hd.ac, hd.noAlias, hd.mapped,
      fun r hr => by
        rw [hd.gpr r (fun h => by cases h), hst1.gprs_eq, gprs_get_set_ne _ (Ne.symm (hr rfl))],
      hd.pkru.trans hst1.pkru_eq, fun sp acc hp =>
        hd.perm sp acc (x86_spanPerm_of_same_mem_pkru hp hmem1 hst1.pkru_eq)⟩

/-! ## The current stack frame as guest memory -/

/-- How far above the stack region's base address the frame top sits: with guard gaps every
    4 KiB frame is followed by a 4 KiB hole. -/
def frameVirt (cfg : AgaveConfig) (top : Nat) : Nat :=
  if cfg.enableStackFrameGaps then 2 * top - 4096 else top

/-- The current 4 KiB frame is the `4096` bytes of stack data ending at physical offset `top`,
    and `r10` is the guest address of its end. -/
structure FrameMapped (cfg : AgaveConfig) (vm : VmState) (top : Nat) : Prop where
  frameSize : cfg.stackFrameSize = 4096
  lo : 4096 ≤ top
  hi : top ≤ vm.mem.stack.data.size
  aligned : cfg.enableStackFrameGaps = true → top % 4096 = 0
  noWrap : vm.mem.stack.vaddr.toNat + frameVirt cfg top < UInt64.size
  r10 : vm.getReg 10 = vm.mem.stack.vaddr + UInt64.ofNat (frameVirt cfg top)

theorem ofNat_add_sextInt64 (v : Nat) (x : Int) (hx : 0 ≤ (v : Int) + x) :
    UInt64.ofNat v + sextInt64 x = UInt64.ofNat ((v : Int) + x).toNat := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofNat 64 v + BitVec.ofInt 64 x = BitVec.ofNat 64 ((v : Int) + x).toNat
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, Int.toNat_of_nonneg hx]

theorem offsetOf_base_add (r : MemRegion) (d : Nat) (len : UInt64)
    (hnw : r.vaddr.toNat + d < UInt64.size) (hin : d + len.toNat ≤ r.data.size) :
    r.offsetOf (r.vaddr + UInt64.ofNat d) len = some d := by
  have hnat := uint64_add_toNat_of_lt r.vaddr d hnw
  have hge : r.vaddr + UInt64.ofNat d ≥ r.vaddr := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hnat]; omega
  have hsub : (r.vaddr + UInt64.ofNat d - r.vaddr).toNat = d := by
    rw [uint64_sub_toNat_of_le hge, hnat]; omega
  simp only [MemRegion.offsetOf, hge, ↓reduceIte, hsub, hin]

theorem offsetOfGapped_base_add (r : MemRegion) (d : Nat) (len : UInt64)
    (hnw : r.vaddr.toNat + d < UInt64.size)
    (heven : (d / 4096) % 2 = 0) (hfit : d % 4096 + len.toNat ≤ 4096)
    (hin : (d / 4096) / 2 * 4096 + d % 4096 + len.toNat ≤ r.data.size) :
    r.offsetOfGapped 4096 (r.vaddr + UInt64.ofNat d) len =
      some ((d / 4096) / 2 * 4096 + d % 4096) := by
  have hnat := uint64_add_toNat_of_lt r.vaddr d hnw
  have hge : r.vaddr + UInt64.ofNat d ≥ r.vaddr := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hnat]; omega
  have hsub : (r.vaddr + UInt64.ofNat d - r.vaddr).toNat = d := by
    rw [uint64_sub_toNat_of_le hge, hnat]; omega
  have h1 : ¬ ((d / 4096) % 2 == 1 || decide (d % 4096 + len.toNat > 4096)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  simp only [MemRegion.offsetOfGapped, hge, ↓reduceIte, hsub, h1, hin]
  simp

/-- An access inside the current frame translates to the stack data at `top - k`. -/
theorem FrameMapped.offset {cfg : AgaveConfig} {vm : VmState} {top : Nat}
    (h : FrameMapped cfg vm top) (adj : Int) (len : UInt64)
    (hlo : -4096 ≤ adj) (hhi : adj + len.toNat ≤ 0) (hlen : 1 ≤ len.toNat) :
    (if cfg.enableStackFrameGaps then
        vm.mem.stack.offsetOfGapped cfg.stackFrameSize (vm.getReg 10 + sextInt64 adj) len
      else vm.mem.stack.offsetOf (vm.getReg 10 + sextInt64 adj) len) =
      some (top - (-adj).toNat) := by
  have hlo' := h.lo
  have hhi' := h.hi
  have hnw := h.noWrap
  have haddr : vm.getReg 10 + sextInt64 adj =
      vm.mem.stack.vaddr + UInt64.ofNat ((frameVirt cfg top : Int) + adj).toNat := by
    rw [h.r10, UInt64.add_assoc, ofNat_add_sextInt64]
    unfold frameVirt; split <;> omega
  rw [haddr, h.frameSize]
  by_cases hg : cfg.enableStackFrameGaps = true
  · have hal := h.aligned hg
    simp only [frameVirt, hg, ↓reduceIte] at hnw ⊢
    have hd : ((↑(2 * top - 4096) : Int) + adj).toNat = 2 * top - 4096 - (-adj).toNat := by omega
    rw [hd, offsetOfGapped_base_add _ _ _ (by omega) (by omega) (by omega) (by omega)]
    congr 1; omega
  · have hg' : cfg.enableStackFrameGaps = false := by simpa using hg
    simp only [frameVirt, hg', Bool.false_eq_true, ↓reduceIte] at hnw ⊢
    have hd : ((top : Int) + adj).toNat = top - (-adj).toNat := by omega
    rw [hd, offsetOf_base_add _ _ _ (by omega) (by omega)]

theorem stack_loadWithCfg (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (vaddr : UInt64)
    (off : Nat)
    (h : (if cfg.enableStackFrameGaps then
        m.stack.offsetOfGapped cfg.stackFrameSize vaddr w.bytes
      else m.stack.offsetOf vaddr w.bytes) = some off) :
    m.loadWithCfg cfg w vaddr = some (readRegionBytes m.stack w off) := by
  by_cases hg : cfg.enableStackFrameGaps = true
  · simp only [hg, ↓reduceIte] at h
    simp only [GuestMem.loadWithCfg, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
    cases w <;> rfl
  · have hg' : cfg.enableStackFrameGaps = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte] at h
    simp only [GuestMem.loadWithCfg, hg', Bool.not_false, ↓reduceIte, GuestMem.load, h]
    cases w <;> rfl

theorem stack_storeWithCfg (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (vaddr val : UInt64)
    (off : Nat) (hwr : m.stack.writable = true)
    (h : (if cfg.enableStackFrameGaps then
        m.stack.offsetOfGapped cfg.stackFrameSize vaddr w.bytes
      else m.stack.offsetOf vaddr w.bytes) = some off) :
    m.storeWithCfg cfg w vaddr val = some (writeRegionBytes m .stack off w val) := by
  by_cases hg : cfg.enableStackFrameGaps = true
  · simp only [hg, ↓reduceIte] at h
    simp only [GuestMem.storeWithCfg, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, hwr,
      writeRegionBytes]
  · have hg' : cfg.enableStackFrameGaps = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte] at h
    simp only [GuestMem.storeWithCfg, hg', Bool.not_false, ↓reduceIte, GuestMem.store, h, hwr,
      writeRegionBytes]


/-- The host address of a frame slot, from the pinned frame-top register. -/
theorem frameSlot_addr (stackPtr : Addr) (top : Nat) (adj : Int) (hlo : -(top : Int) ≤ adj)
    (hhi : adj ≤ 0) :
    Addr.add stackPtr top + BitVec.ofInt 64 adj = Addr.add stackPtr (top - (-adj).toNat) := by
  unfold Addr.add
  rw [BitVec.add_assoc]
  congr 1
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
  congr 1
  omega

theorem x64SimRel_of_regs {vm vm' : VmState} {s : State} (h : X64SimRel vm s)
    (hr : vm'.regs = vm.regs) : X64SimRel vm' s := by
  unfold X64SimRel VmState.getReg at *
  rw [hr]
  exact h

/-! ## Direct frame accesses: `[rbp + disp]` -/

/-- A frame load of any width through the pinned frame-top register. -/
theorem fastFrameLoad_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (vm : VmState) (s : State)
    (w : MemWidth) (dst : Fin 10) (disp : Int16) (stackOff : Nat)
    (hem : EmittedAt b (emitX64FastFrameLoad b w dst.val.toUInt8 disp) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .read)
    (hin : stackOff + w.bytes.toNat ≤ vm.mem.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt =
      Addr.add arena.stackPtr stackOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastFrameLoad b w dst.val.toUInt8 disp).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst.val.toUInt8 (readRegionBytes vm.mem.stack w stackOff)) s' ∧
      s'.cpu.rflags.ac = false ∧
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      ∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  unfold emitX64FastFrameLoad at hem ⊢
  simp only [fin10_lt10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  exact memLoadWidth_sound prof arena b buf off vm s w dst x64FrameTop (Int32.ofInt disp.toInt)
    .stack stackOff hem hrip hload hrel hac hmap hperm hin
    (by rw [int32_ofInt16_sext64]; exact hea)

/-- A frame store of any width from a guest register `r0..r9`. -/
theorem fastFrameStoreReg_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (vm : VmState) (s : State)
    (w : MemWidth) (src : Fin 10) (disp : Int16) (stackOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreReg b w src.val.toUInt8 disp) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .write)
    (hin : stackOff + w.bytes.toNat ≤ vm.mem.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt =
      Addr.add arena.stackPtr stackOff) :
    ExecSteps prof 1 s (fun s' =>
      StoreDone prof arena buf
        (writeRegionBytes vm.mem .stack stackOff w (vm.getReg src.val.toUInt8)) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitX64FastFrameStoreReg b w src.val.toUInt8 disp).bytes.size - b.bytes.size)))
        false) := by
  unfold emitX64FastFrameStoreReg resolveGuestSrc at hem ⊢
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  exact memStoreWidth_sound prof arena b buf off vm.mem s w (hostReg src)
    (vm.getReg src.val.toUInt8) x64FrameTop (Int32.ofInt disp.toInt) .stack (by decide) stackOff
    hdisj hem hrip hload hbufLen hrel.1 hac hna hmap hperm hin (hrel.2.2 src)
    (by rw [int32_ofInt16_sext64]; exact hea)

/-- A frame store of any width of a sign-extended immediate. -/
theorem fastFrameStoreImm_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (m : GuestMem) (s : State)
    (w : MemWidth) (disp : Int16) (imm : Int32) (stackOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreImm b w disp imm) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena m s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .write)
    (hin : stackOff + w.bytes.toNat ≤ m.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt =
      Addr.add arena.stackPtr stackOff) :
    ExecSteps prof (storeImmSteps w imm) s (fun s' =>
      StoreDone prof arena buf (writeRegionBytes m .stack stackOff w (sext32To64 imm)) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitX64FastFrameStoreImm b w disp imm).bytes.size - b.bytes.size))) true) := by
  unfold emitX64FastFrameStoreImm at hem ⊢
  exact memStoreImm_sound prof arena b buf off m s w x64FrameTop (by decide)
    (Int32.ofInt disp.toInt) imm .stack (by decide) stackOff hdisj hem hrip hload hbufLen htf hac
    hna hmap hperm hin (by rw [int32_ofInt16_sext64]; exact hea)

/-! ### The frame access against the guest step -/

theorem FrameMapped.congr {cfg : AgaveConfig} {vm vm' : VmState} {top : Nat}
    (h : FrameMapped cfg vm top) (hv : vm'.mem.stack.vaddr = vm.mem.stack.vaddr)
    (hs : vm'.mem.stack.data.size = vm.mem.stack.data.size)
    (hr : vm'.getReg 10 = vm.getReg 10) : FrameMapped cfg vm' top :=
  ⟨h.frameSize, h.lo, by rw [hs]; exact h.hi, h.aligned, by rw [hv]; exact h.noWrap,
    by rw [hr, hv]; exact h.r10⟩

/-- **Frame load, any width.** With the frame top pinned in `rbp`, the instruction
    `emitX64FastFrameLoad` emits takes the host to the state related to the guest state the
    `fastFrameLoad` step continues with: same guest registers (`X64SimRel`), same guest memory
    image. The step cannot fault inside the frame. The compute meter is charged per block by the
    caller, so `r15` is merely preserved here. -/
theorem fastFrameLoad_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (off : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (w : MemWidth) (dst : Fin 10) (adj : Int16)
    (top : Nat)
    (hem : EmittedAt b (emitX64FastFrameLoad b w dst.val.toUInt8 adj) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel st.vm s) (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena st.vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .read)
    (hframe : FrameMapped prog.cfg st.vm top)
    (hrbp : s.cpu.gpr.get x64FrameTop = Addr.add arena.stackPtr top)
    (hlo : -4096 ≤ adj.toInt) (hhi : adj.toInt + w.bytes.toNat ≤ 0) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.fastFrameLoad w dst.val.toUInt8 adj) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧
      FrameMapped prog.cfg st'.vm top ∧
      ExecSteps prof 1 s (fun s' =>
        s'.cpu.rip = Addr.add arena.codeSpan.base
          (off + ((emitX64FastFrameLoad b w dst.val.toUInt8 adj).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel st'.vm s' ∧
        s'.cpu.rflags.ac = false ∧
        X86GuestMemMapped arena st'.vm.mem s'.proc.mm.mem ∧
        s'.proc = s.proc ∧
        s'.cpu.pkru = s.cpu.pkru ∧
        ∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hk := (memWidth_bytes_pos w).1
  have hlo' := hframe.lo
  have hhi' := hframe.hi
  have hoff := hframe.offset adj.toInt w.bytes hlo hhi hk
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 adj.toInt) =
      some (readRegionBytes st.vm.mem.stack w (top - (-adj.toInt).toNat)) :=
    stack_loadWithCfg prog.cfg st.vm.mem w _ _ hoff
  have hin : (top - (-adj.toInt).toNat) + w.bytes.toNat ≤ st.vm.mem.stack.data.size := by omega
  have hne10 : (10 : Sbpf.Reg) ≠ dst.val.toUInt8 := fun h => by
    have := fin10_lt10 dst; rw [← h] at this; exact absurd this (by decide)
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4, ?h5⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 => exact hframe.congr rfl rfl (vmState_getReg_setReg_ne _ _ _ _ hne10)
  case h5 =>
    refine (fastFrameLoad_sound prof arena b buf off st.vm s w dst adj _ hem hrip hload hrel hac
        hmap hperm hin (by rw [hrbp]; exact frameSlot_addr _ _ _ (by omega) (by omega))).mono
        fun s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
          ⟨h1, h2, x64SimRel_of_regs h3 rfl, h4, by rw [h5]; exact hmap, h5, h6, h7⟩

/-- **Frame store of a register, any width.** As `fastFrameLoad_simulates`, for the store: the
    host memory image after the instruction is the guest memory the step continues with. -/
theorem fastFrameStoreReg_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (off : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (w : MemWidth) (src : Fin 10) (adj : Int16)
    (top : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreReg b w src.val.toUInt8 adj) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel st.vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena st.vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .write)
    (hwr : st.vm.mem.stack.writable = true)
    (hframe : FrameMapped prog.cfg st.vm top)
    (hrbp : s.cpu.gpr.get x64FrameTop = Addr.add arena.stackPtr top)
    (hlo : -4096 ≤ adj.toInt) (hhi : adj.toInt + w.bytes.toNat ≤ 0) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.fastFrameStoreReg w src.val.toUInt8 adj) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.vm.regs = st.vm.regs ∧
      FrameMapped prog.cfg st'.vm top ∧
      ExecSteps prof 1 s (fun s' =>
        StoreDone prof arena buf st'.vm.mem s s'
          (Addr.add arena.codeSpan.base
            (off + ((emitX64FastFrameStoreReg b w src.val.toUInt8 adj).bytes.size - b.bytes.size)))
          false ∧
        X64SimRel st'.vm s') := by
  have hk := (memWidth_bytes_pos w).1
  have hlo' := hframe.lo
  have hhi' := hframe.hi
  have hoff := hframe.offset adj.toInt w.bytes hlo hhi hk
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 adj.toInt)
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg src.val.toUInt8) =
      some (writeRegionBytes st.vm.mem .stack (top - (-adj.toInt).toNat) w
        (st.vm.getReg src.val.toUInt8)) :=
    stack_storeWithCfg prog.cfg st.vm.mem w _ _ _ hwr hoff
  have hin : (top - (-adj.toInt).toNat) + w.bytes.toNat ≤ st.vm.mem.stack.data.size := by omega
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4, ?h5, ?h6⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => exact hframe.congr rfl (by simp [writeRegionBytes, writeBytesLE_size]) rfl
  case h6 =>
    refine (fastFrameStoreReg_sound prof arena b buf off st.vm s w src adj _ hdisj hem hrip hload
        hbufLen hrel hac hna hmap hperm hin
        (by rw [hrbp]; exact frameSlot_addr _ _ _ (by omega) (by omega))).mono
        fun s' hd => ⟨hd, x64SimRel_of_regs (hd.simRel hrel) rfl⟩

/-- **Frame store of an immediate, any width.** One or two host instructions; `rax` is the
    only register that may change. -/
theorem fastFrameStoreImm_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (off : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (w : MemWidth) (adj : Int16) (imm : Int32)
    (top : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreImm b w adj imm) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel st.vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena st.vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .write)
    (hwr : st.vm.mem.stack.writable = true)
    (hframe : FrameMapped prog.cfg st.vm top)
    (hrbp : s.cpu.gpr.get x64FrameTop = Addr.add arena.stackPtr top)
    (hlo : -4096 ≤ adj.toInt) (hhi : adj.toInt + w.bytes.toNat ≤ 0) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.fastFrameStoreImm w adj imm) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.vm.regs = st.vm.regs ∧
      FrameMapped prog.cfg st'.vm top ∧
      ExecSteps prof (storeImmSteps w imm) s (fun s' =>
        StoreDone prof arena buf st'.vm.mem s s'
          (Addr.add arena.codeSpan.base
            (off + ((emitX64FastFrameStoreImm b w adj imm).bytes.size - b.bytes.size))) true ∧
        X64SimRel st'.vm s') := by
  have hk := (memWidth_bytes_pos w).1
  have hlo' := hframe.lo
  have hhi' := hframe.hi
  have hoff := hframe.offset adj.toInt w.bytes hlo hhi hk
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 adj.toInt)
      (sext32To64 imm) =
      some (writeRegionBytes st.vm.mem .stack (top - (-adj.toInt).toNat) w (sext32To64 imm)) :=
    stack_storeWithCfg prog.cfg st.vm.mem w _ _ _ hwr hoff
  have hin : (top - (-adj.toInt).toNat) + w.bytes.toNat ≤ st.vm.mem.stack.data.size := by omega
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4, ?h5, ?h6⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => exact hframe.congr rfl (by simp [writeRegionBytes, writeBytesLE_size]) rfl
  case h6 =>
    refine (fastFrameStoreImm_sound prof arena b buf off st.vm.mem s w adj imm _ hdisj hem hrip
        hload hbufLen hrel.1 hac hna hmap hperm hin
        (by rw [hrbp]; exact frameSlot_addr _ _ _ (by omega) (by omega))).mono
        fun s' hd => ⟨hd, x64SimRel_of_regs (hd.simRel hrel) rfl⟩

/-- **What `emitOp` emits for a load through `r10` simulates the load.** The `frameOk` test in
    `emitOp` is exactly the range hypothesis of `fastFrameLoad_simulates`. -/
theorem emitOp_ldx_frame_simulates (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (o : Nat) (ir : PackedIrProg) (plan : MachPlan) (est : EmitState) (pc refund : Nat)
    (direct : Bool) (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (cold : Bool) (s : State) (w : MemWidth) (dst : Fin 10) (off : Int16) (top : Nat)
    (hok : frameOk ir 10 off w = true)
    (hem : EmittedAt est.cb (emitOp ir plan est pc refund (.ldx w dst.val.toUInt8 10 off) direct).cb
      buf o)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel st.vm s) (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena st.vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .read)
    (hframe : FrameMapped prog.cfg st.vm top)
    (hrbp : s.cpu.gpr.get x64FrameTop = Addr.add arena.stackPtr top) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.ldx w dst.val.toUInt8 10 off) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧
      FrameMapped prog.cfg st'.vm top ∧
      ExecSteps prof 1 s (fun s' =>
        s'.cpu.rip = Addr.add arena.codeSpan.base
          (o + ((emitOp ir plan est pc refund (.ldx w dst.val.toUInt8 10 off) direct).cb.bytes.size -
            est.cb.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel st'.vm s' ∧
        s'.cpu.rflags.ac = false ∧
        X86GuestMemMapped arena st'.vm.mem s'.proc.mm.mem ∧
        s'.proc = s.proc ∧
        s'.cpu.pkru = s.cpu.pkru ∧
        ∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  rw [emitOp_ldx_frame _ _ _ _ _ _ _ _ _ _ hok] at hem ⊢
  have hrange : -4096 ≤ off.toInt ∧ off.toInt + w.bytes.toNat ≤ 0 := by
    unfold frameOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, hok.2⟩
  exact fastFrameLoad_simulates prof arena est.cb buf o prog sys st cold s w dst off top hem hrip
    hload hrel hac hmap hperm hframe hrbp hrange.1 hrange.2

/-! ## Accesses through a window pointer -/

/-- A load of any width through a window register that points `winOff` bytes into region
    `rid`, at byte `delta` of the window. -/
theorem fastWinLoad_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (vm : VmState) (s : State)
    (ws : UInt8) (w : MemWidth) (dst : Fin 10) (rid : MemRegionId) (winOff : Nat)
    (delta : UInt16)
    (hem : EmittedAt b (emitX64FastWinLoad b ws w dst.val.toUInt8 delta) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .read)
    (hin : winOff + delta.toNat + w.bytes.toNat ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg ws) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastWinLoad b ws w dst.val.toUInt8 delta).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst.val.toUInt8
        (readRegionBytes (getRegion vm.mem rid) w (winOff + delta.toNat))) s' ∧
      s'.cpu.rflags.ac = false ∧
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      ∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  unfold emitX64FastWinLoad at hem ⊢
  simp only [fin10_lt10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  exact memLoadWidth_sound prof arena b buf off vm s w dst (winHostReg ws)
    (Int32.ofInt delta.toNat) rid (winOff + delta.toNat) hem hrip hload hrel hac hmap hperm
    (by omega)
    (by rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]
        exact addr_add_add (arena.regionPtr rid) winOff delta.toNat)

/-- A store of any width from a guest register `r0..r9` through a window register. -/
theorem fastWinStoreReg_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (vm : VmState) (s : State)
    (ws : UInt8) (w : MemWidth) (src : Fin 10) (rid : MemRegionId) (hneRo : rid ≠ .rodata)
    (winOff : Nat) (delta : UInt16)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastWinStoreReg b ws w src.val.toUInt8 delta) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : winOff + delta.toNat + w.bytes.toNat ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg ws) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 1 s (fun s' =>
      StoreDone prof arena buf
        (writeRegionBytes vm.mem rid (winOff + delta.toNat) w (vm.getReg src.val.toUInt8)) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitX64FastWinStoreReg b ws w src.val.toUInt8 delta).bytes.size - b.bytes.size)))
        false) := by
  unfold emitX64FastWinStoreReg resolveGuestSrc at hem ⊢
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  exact memStoreWidth_sound prof arena b buf off vm.mem s w (hostReg src)
    (vm.getReg src.val.toUInt8) (winHostReg ws) (Int32.ofInt delta.toNat) rid hneRo
    (winOff + delta.toNat) hdisj hem hrip hload hbufLen hrel.1 hac hna hmap hperm (by omega)
    (hrel.2.2 src)
    (by rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]
        exact addr_add_add (arena.regionPtr rid) winOff delta.toNat)

/-- A store of any width of a sign-extended immediate through a window register. -/
theorem fastWinStoreImm_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat) (m : GuestMem) (s : State)
    (ws : UInt8) (w : MemWidth) (imm : Int32) (rid : MemRegionId) (hneRo : rid ≠ .rodata)
    (winOff : Nat) (delta : UInt16)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastWinStoreImm b ws w delta imm) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena m s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : winOff + delta.toNat + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg ws) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof (storeImmSteps w imm) s (fun s' =>
      StoreDone prof arena buf
        (writeRegionBytes m rid (winOff + delta.toNat) w (sext32To64 imm)) s s'
        (Addr.add arena.codeSpan.base
          (off + ((emitX64FastWinStoreImm b ws w delta imm).bytes.size - b.bytes.size))) true) := by
  unfold emitX64FastWinStoreImm at hem ⊢
  exact memStoreImm_sound prof arena b buf off m s w (winHostReg ws) (winHostReg_ne_rax ws)
    (Int32.ofInt delta.toNat) imm rid hneRo (winOff + delta.toNat) hdisj hem hrip hload hbufLen
    htf hac hna hmap hperm (by omega)
    (by rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]
        exact addr_add_add (arena.regionPtr rid) winOff delta.toNat)

/-! ### A validated window as guest memory -/

/-- Inside a validated window the guest load reads the window's region at the window offset. -/
theorem WinValid.load {vm : VmState} {lw : LiveWindow} (hv : WinValid vm lw) (cfg : AgaveConfig)
    (hg : cfg.enableStackFrameGaps = false) (w : MemWidth) (off : Int16) (delta : UInt16)
    (hmin : lw.minOff + (delta.toNat : Int) = off.toInt)
    (hle : delta.toNat + w.bytes.toNat ≤ lw.span) :
    vm.mem.loadWithCfg cfg w (vm.getReg lw.baseReg + sextInt64 off.toInt) =
      some (readRegionBytes (getRegion vm.mem lw.region) w (lw.hostOff + delta.toNat)) := by
  have h := execFastWinLoad_eq_load vm (some lw) (fun l hl => by cases hl; exact hv) w lw.baseReg
    off delta
  simp only [execFastWinLoad, beq_self_eq_true, hv.1, hmin, hle, decide_true, Bool.and_self,
    ↓reduceIte] at h
  simp only [GuestMem.loadWithCfg, hg, Bool.not_false, ↓reduceIte]
  exact h.symm

/-- Inside a validated writable window the guest store writes the window's region. -/
theorem WinValid.store {vm : VmState} {lw : LiveWindow} (hv : WinValid vm lw)
    (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) (hwr : lw.writable = true)
    (w : MemWidth) (off : Int16) (delta : UInt16) (val : UInt64)
    (hmin : lw.minOff + (delta.toNat : Int) = off.toInt)
    (hle : delta.toNat + w.bytes.toNat ≤ lw.span) :
    vm.mem.storeWithCfg cfg w (vm.getReg lw.baseReg + sextInt64 off.toInt) val =
      some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta.toNat) w val) := by
  have h := execFastWinStore_eq_store vm (some lw) (fun l hl => by cases hl; exact hv) w
    lw.baseReg off delta val
  simp only [execFastWinStore, beq_self_eq_true, hv.1, hmin, hle, hwr, decide_true, Bool.and_self,
    ↓reduceIte] at h
  simp only [GuestMem.storeWithCfg, hg, Bool.not_false, ↓reduceIte]
  exact h.symm

/-- The window's bytes lie inside its region. -/
theorem WinValid.fits {vm : VmState} {lw : LiveWindow} (hv : WinValid vm lw) :
    lw.hostOff + lw.span ≤ (getRegion vm.mem lw.region).data.size := by
  have h := memRegion_offsetOf_bounds hv.2.2.2.1
  have hs : (UInt64.ofNat lw.span).toNat = lw.span := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.2.1]
  omega

/-! ### One invariant for a coalesced run -/

/-- What holds between the probe that validated `[base + lo, base + hi)` and the last access of
    the run: the window is valid for the guest state, `rdx` holds its host address, and the host
    may read (and, for a writable window, write) the region. -/
structure RunInv (prof : Profile) (arena : NativeArena) (buf : ByteArray) (lw : LiveWindow)
    (vm : VmState) (s : State) : Prop where
  loaded  : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf
  rel     : X64SimRel vm s
  ac      : s.cpu.rflags.ac = false
  noAlias : X86PrivNoAlias s.proc.mm.mem
  mapped  : X86GuestMemMapped arena vm.mem s.proc.mm.mem
  valid   : WinValid vm lw
  ptr     : s.cpu.gpr.get rdx = Addr.add (arena.regionPtr lw.region) lw.hostOff
  permR   : X86SpanPerm prof.feat s (arena.regionSpan lw.region) .read
  permW   : lw.writable = true → X86SpanPerm prof.feat s (arena.regionSpan lw.region) .write

/-- **A load inside a coalesced run.** The `fastWinLoad 0` instruction emitted for a load at
    `base + off` executes the guest `ldx` step exactly, and the run invariant survives unless the
    load overwrote the base register. -/
theorem run_load_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (o : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (lw : LiveWindow) (w : MemWidth)
    (dst : Fin 10) (off : Int16) (delta : UInt16)
    (hg : prog.cfg.enableStackFrameGaps = false)
    (hinv : RunInv prof arena buf lw st.vm s)
    (hmin : lw.minOff + (delta.toNat : Int) = off.toInt)
    (hle : delta.toNat + w.bytes.toNat ≤ lw.span)
    (hem : EmittedAt b (emitX64FastWinLoad b 0 w dst.val.toUInt8 delta) buf o)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.ldx w dst.val.toUInt8 lw.baseReg off) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧
      ExecSteps prof 1 s (fun s' =>
        s'.cpu.rip = Addr.add arena.codeSpan.base
          (o + ((emitX64FastWinLoad b 0 w dst.val.toUInt8 delta).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel st'.vm s' ∧
        s'.cpu.rflags.ac = false ∧
        X86GuestMemMapped arena st'.vm.mem s'.proc.mm.mem ∧
        s'.proc = s.proc ∧
        (∀ r : X64Reg, r ≠ hostReg dst → s'.cpu.gpr.get r = s.cpu.gpr.get r) ∧
        (dst.val.toUInt8 ≠ lw.baseReg → RunInv prof arena buf lw st'.vm s')) := by
  have hfit := WinValid.fits hinv.valid
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg lw.baseReg + sextInt64 off.toInt) =
      some (readRegionBytes (getRegion st.vm.mem lw.region) w (lw.hostOff + delta.toNat)) :=
    WinValid.load hinv.valid prog.cfg hg w off delta hmin hle
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 =>
    refine (fastWinLoad_sound prof arena b buf o st.vm s 0 w dst lw.region lw.hostOff delta hem
      hrip hinv.loaded hinv.rel hinv.ac hinv.mapped hinv.permR (by omega) hinv.ptr).mono
      fun s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
    have hmem : s'.proc.mm.mem = s.proc.mm.mem := by rw [h5]
    refine ⟨h1, h2, x64SimRel_of_regs h3 rfl, h4, by rw [h5]; exact hinv.mapped, h5, h7,
      fun hne => ⟨h2, x64SimRel_of_regs h3 rfl, h4, by rw [hmem]; exact hinv.noAlias,
        by rw [hmem]; exact hinv.mapped, ?_, by rw [h7 rdx (hostReg_ne_rdx dst).symm]; exact hinv.ptr,
        x86_spanPerm_of_same_mem_pkru hinv.permR hmem h6,
        fun hw => x86_spanPerm_of_same_mem_pkru (hinv.permW hw) hmem h6⟩⟩
    exact winValid_of_memLayoutEq hinv.valid
      (vmState_getReg_setReg_ne _ _ _ _ (Ne.symm hne)) (memLayoutEq_refl _)

/-- **A register store inside a coalesced run.** -/
theorem run_storeReg_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (o : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (lw : LiveWindow) (w : MemWidth)
    (src : Fin 10) (off : Int16) (delta : UInt16)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hg : prog.cfg.enableStackFrameGaps = false)
    (hinv : RunInv prof arena buf lw st.vm s) (hwr : lw.writable = true)
    (hmin : lw.minOff + (delta.toNat : Int) = off.toInt)
    (hle : delta.toNat + w.bytes.toNat ≤ lw.span)
    (hem : EmittedAt b (emitX64FastWinStoreReg b 0 w src.val.toUInt8 delta) buf o)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.stx w lw.baseReg src.val.toUInt8 off) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.vm.regs = st.vm.regs ∧
      ExecSteps prof 1 s (fun s' =>
        StoreDone prof arena buf st'.vm.mem s s'
          (Addr.add arena.codeSpan.base
            (o + ((emitX64FastWinStoreReg b 0 w src.val.toUInt8 delta).bytes.size - b.bytes.size)))
          false ∧
        RunInv prof arena buf lw st'.vm s') := by
  have hfit := WinValid.fits hinv.valid
  have hneRo := (hinv.valid.2.2.2.2.1 hwr).2
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg lw.baseReg + sextInt64 off.toInt)
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg src.val.toUInt8) =
      some (writeRegionBytes st.vm.mem lw.region (lw.hostOff + delta.toNat) w
        (st.vm.getReg src.val.toUInt8)) :=
    WinValid.store hinv.valid prog.cfg hg hwr w off delta _ hmin hle
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4, ?h5⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 =>
    refine (fastWinStoreReg_sound prof arena b buf o st.vm s 0 w src lw.region hneRo lw.hostOff
      delta hdisj hem hrip hinv.loaded hbufLen hinv.rel hinv.ac hinv.noAlias hinv.mapped
      (hinv.permW hwr) (by omega) hinv.ptr).mono fun s' hd => ?_
    refine ⟨hd, hd.loaded, x64SimRel_of_regs (hd.simRel hinv.rel) rfl, hd.ac, hd.noAlias,
      hd.mapped, ?_, by rw [hd.gpr rdx (fun h => by cases h)]; exact hinv.ptr,
      hd.perm _ _ hinv.permR, fun hw => hd.perm _ _ (hinv.permW hw)⟩
    exact winValid_of_memLayoutEq hinv.valid rfl (memLayoutEq_writeRegionBytes _ _ _ _ _)

/-- **An immediate store inside a coalesced run.** -/
theorem run_storeImm_simulates (prof : Profile) (arena : NativeArena) (b : CodeBuf)
    (buf : ByteArray) (o : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (lw : LiveWindow) (w : MemWidth)
    (imm : Int32) (off : Int16) (delta : UInt16)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hg : prog.cfg.enableStackFrameGaps = false)
    (hinv : RunInv prof arena buf lw st.vm s) (hwr : lw.writable = true)
    (hmin : lw.minOff + (delta.toNat : Int) = off.toInt)
    (hle : delta.toNat + w.bytes.toNat ≤ lw.span)
    (hem : EmittedAt b (emitX64FastWinStoreImm b 0 w delta imm) buf o)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.stImm w lw.baseReg off imm) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.vm.regs = st.vm.regs ∧
      ExecSteps prof (storeImmSteps w imm) s (fun s' =>
        StoreDone prof arena buf st'.vm.mem s s'
          (Addr.add arena.codeSpan.base
            (o + ((emitX64FastWinStoreImm b 0 w delta imm).bytes.size - b.bytes.size))) true ∧
        RunInv prof arena buf lw st'.vm s') := by
  have hfit := WinValid.fits hinv.valid
  have hneRo := (hinv.valid.2.2.2.2.1 hwr).2
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg lw.baseReg + sextInt64 off.toInt)
      (sext32To64 imm) =
      some (writeRegionBytes st.vm.mem lw.region (lw.hostOff + delta.toNat) w (sext32To64 imm)) :=
    WinValid.store hinv.valid prog.cfg hg hwr w off delta _ hmin hle
  refine ⟨?st', ?h1, ?h2, ?h3, ?h4, ?h5⟩
  case h1 => simp only [stepOpView]; rw [hguest]
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 =>
    refine (fastWinStoreImm_sound prof arena b buf o st.vm.mem s 0 w imm lw.region hneRo
      lw.hostOff delta hdisj hem hrip hinv.loaded hbufLen hinv.rel.1 hinv.ac hinv.noAlias
      hinv.mapped (hinv.permW hwr) (by omega) hinv.ptr).mono fun s' hd => ?_
    refine ⟨hd, hd.loaded, x64SimRel_of_regs (hd.simRel hinv.rel) rfl, hd.ac, hd.noAlias,
      hd.mapped, ?_, by rw [hd.gpr rdx (fun _ => by decide)]; exact hinv.ptr,
      hd.perm _ _ hinv.permR, fun hw => hd.perm _ _ (hinv.permW hw)⟩
    exact winValid_of_memLayoutEq hinv.valid rfl (memLayoutEq_writeRegionBytes _ _ _ _ _)

/-- The window delta `emitRunLoop` computes for an access at `off` in a run starting at `lo`. -/
theorem run_delta (lo : Int) (off : Int16) (hlo : lo ≤ off.toInt) (hhi : off.toInt - lo < 65536) :
    lo + (((off.toInt - lo).toNat.toUInt16).toNat : Int) = off.toInt := by
  have h : ((off.toInt - lo).toNat.toUInt16).toNat = (off.toInt - lo).toNat := by
    simp only [Nat.toUInt16, UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h]; omega

/-! ## Probe call sites -/

/-- The argument loads between `emitX64WinStart` and the call: the singleton probe takes only
    the packed fault PC and refund in `ecx`; the run probe also takes the span in `eax`. -/
def emitProbeArgs (b : CodeBuf) (spanArg : Option UInt32) (args : UInt32) : CodeBuf :=
  match spanArg with
  | none => emitMov32ri b rcx args
  | some sp => emitMov32ri (emitMov32ri b rax sp) rcx args

def probeArgSteps : Option UInt32 → Nat
  | none => 1
  | some _ => 2

/-- `memory` is `emitX64WinStart`, the singleton argument load, the call, then the access. -/
theorem memory_cb (st : EmitState) (pc refund : Nat) (wr : Bool) (w : MemWidth) (base : Sbpf.Reg)
    (off : Int16) (access : CodeBuf → CodeBuf) :
    (memory st pc refund wr w base off access).cb =
      access (emitCallFixup
        (emitProbeArgs (emitX64WinStart st.cb rdx base (Int32.ofInt off.toInt)) none
          (packColdArgs pc.toUInt32 refund.toUInt32))
        (probeId st.targets.numSlots wr w)) := by
  cases st; rfl

/-- `MOV r64, r64`, also recording that the thread state is untouched. -/
theorem step_mov64rr_thread (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (s.cpu.gpr.get src))
        (fun f' => f' = { s.cpu.rflags with rf := false }) ∧ s'.thread = s.thread) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  simp

/-- `LEA r64, [base + disp]`, also recording that the thread state is untouched. -/
theorem step_lea64Disp_thread (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (lea64Disp dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (lea64Disp dst base disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get base + disp.toBitVec.signExtend 64))
        (fun f' => f' = { s.cpu.rflags with rf := false }) ∧ s'.thread = s.thread) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_lea64Disp prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  simp [hsext, heq, setWidth_64_self]

/-- `MOV r32, imm32`, also recording that the thread state is untouched. -/
theorem step_mov32ri_thread (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (mov32ri dst imm).length)
        (s.cpu.gpr.set dst (imm.toBitVec.setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false }) ∧ s'.thread = s.thread) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32ri prof.feat f dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], by simp [himm], rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-- `emitX64WinStart` for a base register `r0..r9` leaves the guest address in `rdx`. -/
theorem winStart_step (prof : Profile) (s : State) (b : CodeBuf) (buf : ByteArray) (base : Addr)
    (off : Nat) (vm : VmState) (reg : Fin 10) (minOff : Int32)
    (hem : EmittedAt b (emitX64WinStart b rdx reg.val.toUInt8 minOff) buf off)
    (hrip : s.cpu.rip = base.add off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrel : X64SimRel vm s) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s'
        (base.add (off + ((emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set rdx (vm.getReg reg.val.toUInt8 + sext32To64 minOff).toBitVec)
        (fun f' => f' = { s.cpu.rflags with rf := false }) ∧ s'.thread = s.thread) := by
  unfold emitX64WinStart at hem ⊢
  simp only [fin10_lt10 reg, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  by_cases h0 : (minOff == 0) = true
  · have h0' : minOff = 0 := beq_iff_eq.mp h0
    subst h0'
    simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64rr_bytes b rdx (hostReg reg))
    refine (step_mov64rr_thread prof s rdx (hostReg reg) hrel.1 (by rw [hrip]; exact hb)).mono
      fun s' ⟨⟨hst, hfl⟩, hth⟩ => ?_
    refine ⟨⟨⟨hst.proc_eq, hst.pkru_eq,
      by rw [hst.rip_eq, hrip, addr_add_add, hsz, show (mov64rr rdx (hostReg reg)).length = 3 from rfl],
      hst.tf_false, ?_, hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩, hfl⟩, hth⟩
    have hz : sext32To64 0 = 0 := by decide
    rw [hst.gprs_eq, hrel.2.2 reg, hz, UInt64.add_zero]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitLea64Disp_bytes b rdx (hostReg reg) minOff)
    refine (step_lea64Disp_thread prof s rdx (hostReg reg) minOff hrel.1 (by rw [hrip]; exact hb)).mono
      fun s' ⟨⟨hst, hfl⟩, hth⟩ => ?_
    refine ⟨⟨⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz],
      hst.tf_false, ?_, hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩, hfl⟩, hth⟩
    rw [hst.gprs_eq, hrel.2.2 reg, ← sext32To64_toBitVec]
    rfl

theorem isPrefix_emitProbeArgs (b : CodeBuf) (spanArg : Option UInt32) (args : UInt32) :
    CodeBuf.IsPrefix b.bytes (emitProbeArgs b spanArg args).bytes := by
  cases spanArg with
  | none => exact isPrefix_emitMov32ri b rcx args
  | some sp => exact (isPrefix_emitMov32ri b rax sp).trans (isPrefix_emitMov32ri _ rcx args)

/-- What the argument loads leave behind: `ecx` (and `eax` for the run probe) set, nothing else
    changed. -/
structure ProbeArgsDone (s s' : State) (rip' : Addr) (spanArg : Option UInt32) (args : UInt32) :
    Prop where
  proc   : s'.proc = s.proc
  thread : s'.thread = s.thread
  pkru   : s'.cpu.pkru = s.cpu.pkru
  rip    : s'.cpu.rip = rip'
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  argReg : s'.cpu.gpr.get rcx = args.toBitVec.setWidth 64
  spanReg : ∀ sp, spanArg = some sp → s'.cpu.gpr.get rax = sp.toBitVec.setWidth 64
  keep   : ∀ r : X64Reg, r ≠ rcx → r ≠ rax → s'.cpu.gpr.get r = s.cpu.gpr.get r

/-- The argument loads set `ecx` (and `eax` for the run probe) and nothing else. -/
theorem probeArgs_step (prof : Profile) (s : State) (b : CodeBuf) (buf : ByteArray) (base : Addr)
    (off : Nat) (spanArg : Option UInt32) (args : UInt32)
    (hem : EmittedAt b (emitProbeArgs b spanArg args) buf off)
    (hrip : s.cpu.rip = base.add off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false) :
    ExecSteps prof (probeArgSteps spanArg) s (fun s' =>
      ProbeArgsDone s s'
        (base.add (off + ((emitProbeArgs b spanArg args).bytes.size - b.bytes.size))) spanArg
        args) := by
  cases spanArg with
  | none =>
    simp only [emitProbeArgs, probeArgSteps] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov32ri_bytes b rcx args)
    refine (step_mov32ri_thread prof s rcx args htf (by rw [hrip]; exact hb)).mono
      fun s' ⟨⟨hst, hfl⟩, hth⟩ => ?_
    exact ⟨hst.proc_eq, hth, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz], hst.tf_false,
      by rw [hfl]; exact hac, by rw [hst.gprs_eq, gprs_get_set_self],
      fun sp h => (by cases h),
      fun r hr _ => by rw [hst.gprs_eq, gprs_get_set_ne _ (Ne.symm hr)]⟩
  | some sp =>
    simp only [emitProbeArgs, probeArgSteps] at hem ⊢
    obtain ⟨hem1, hem2⟩ := emittedAt_split (isPrefix_emitMov32ri b rax sp).1
      (isPrefix_emitMov32ri (emitMov32ri b rax sp) rcx args) hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitMov32ri_bytes b rax sp)
    have hle1 := (isPrefix_emitMov32ri b rax sp).1
    have hle2 := (isPrefix_emitMov32ri (emitMov32ri b rax sp) rcx args).1
    refine ((step_mov32ri_thread prof s rax sp htf (by rw [hrip]; exact hb1)).trans
      fun s1 ⟨⟨hst1, hfl1⟩, hth1⟩ => ?_ : ExecSteps prof (1 + 1) s _)
    have hload1 : CodeBuf.LoadedX64 prof.feat s1 base buf :=
      loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (off + ((emitMov32ri b rax sp).bytes.size - b.bytes.size)) := by
      rw [hst1.rip_eq, hrip, addr_add_add, hsz1]
    obtain ⟨hb2, hsz2⟩ := hem2.to_bytesAt hload1 (emitMov32ri_bytes (emitMov32ri b rax sp) rcx args)
    refine (step_mov32ri_thread prof s1 rcx args hst1.tf_false (by rw [hrip1]; exact hb2)).mono
      fun s' ⟨⟨hst, hfl⟩, hth⟩ => ?_
    refine ⟨hst.proc_eq.trans hst1.proc_eq, hth.trans hth1, hst.pkru_eq.trans hst1.pkru_eq,
      (by rw [hst.rip_eq, hrip1, addr_add_add, ← hsz2]; congr 1; omega), hst.tf_false,
      (by rw [hfl, hfl1]; exact hac), (by rw [hst.gprs_eq, gprs_get_set_self]),
      (fun sp' h => by
        cases h
        rw [hst.gprs_eq, gprs_get_set_ne _ (by decide), hst1.gprs_eq, gprs_get_set_self]),
      fun r hr hr' => by
        rw [hst.gprs_eq, gprs_get_set_ne _ (Ne.symm hr), hst1.gprs_eq,
          gprs_get_set_ne _ (Ne.symm hr')]⟩

/-- Placement of a probe call site in the linked image: the address computation, the argument
    loads, and the linked call to the probe helper at `probeAddr`. -/
structure ProbeCallLoaded (prof : Profile) (arena : NativeArena) (buf : ByteArray) (b : CodeBuf)
    (reg : Fin 10) (minOff : Int32) (spanArg : Option UInt32) (args : UInt32) (o : Nat)
    (probeAddr : Addr) : Prop where
  start : EmittedAt b (emitX64WinStart b rdx reg.val.toUInt8 minOff) buf o
  argLoad : EmittedAt (emitX64WinStart b rdx reg.val.toUInt8 minOff)
    (emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args) buf
    (o + ((emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size - b.bytes.size))
  call  : X64CallResolved buf arena.codeSpan.base prof.feat
    (o + ((emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args).bytes.size -
      b.bytes.size)) probeAddr

/-- Byte offset of the instruction after the probe call. -/
def probeRetOff (b : CodeBuf) (reg : Fin 10) (minOff : Int32) (spanArg : Option UInt32)
    (args : UInt32) (o : Nat) : Nat :=
  o + ((emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args).bytes.size -
    b.bytes.size) + 5

/-- An address below `2^47` is canonical in either paging mode. -/
theorem canonical_of_lt (la57 : Bool) (a : Addr) (h : a.toNat < 2 ^ 47) :
    Addr.canonical la57 a = true := by
  unfold Addr.canonical
  cases la57 with
  | false =>
    have htop : a >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt h
    simp [htop]
  | true =>
    have htop : a >>> 56 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (by omega)
    simp [htop]

/-- The state a probe helper is entered in. -/
structure ProbeEntry (prof : Profile) (arena : NativeArena) (buf : ByteArray) (vm : VmState)
    (s : State) (probeAddr retAddr : Addr) (vaddr : UInt64) (spanArg : Option UInt32)
    (args : UInt32) (spOff : Nat) : Prop where
  rip     : s.cpu.rip = probeAddr
  loaded  : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf
  rel     : X64SimRel vm s
  ac      : s.cpu.rflags.ac = false
  noAlias : X86PrivNoAlias s.proc.mm.mem
  mapped  : X86GuestMemMapped arena vm.mem s.proc.mm.mem
  addrReg : s.cpu.gpr.get rdx = vaddr.toBitVec
  argReg  : s.cpu.gpr.get rcx = args.toBitVec.setWidth 64
  spanReg : ∀ sp, spanArg = some sp → s.cpu.gpr.get rax = sp.toBitVec.setWidth 64
  spReg   : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base (spOff - 8)
  ret     : ZellicX86.ofBytesLE 64
    (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff - 8)) 8) = retAddr
  shstk   : s.thread.shstk = none
  spLo    : 8 ≤ spOff
  spHi    : spOff ≤ arena.hostSpSpan.len
  retCan  : Addr.canonical prof.feat.la57 retAddr = true

/-- **A probe call site reaches the probe.** From a state related to `vm`, the address
    computation, argument loads and linked call arrive at the helper with the guest address in
    `rdx`, the arguments in `ecx` (and `eax`), the return address pushed, and nothing else
    changed: guest registers, `rbp`, `r15`, guest memory, permissions. -/
theorem probeCall_reaches_entry (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (b : CodeBuf) (vm : VmState) (s : State) (reg : Fin 10) (minOff : Int32)
    (spanArg : Option UInt32) (args : UInt32) (o spOff : Nat) (probeAddr : Addr)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hcode : ProbeCallLoaded prof arena buf b reg minOff spanArg args o probeAddr)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hshstk : s.thread.shstk = none)
    (hpermSp : X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ arena.hostSpSpan.len)
    (hsp : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff) :
    ExecSteps prof (1 + probeArgSteps spanArg + 1) s (fun s1 =>
      ProbeEntry prof arena buf vm s1 probeAddr
        (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o))
        (vm.getReg reg.val.toUInt8 + sext32To64 minOff) spanArg args spOff ∧
      s1.cpu.pkru = s.cpu.pkru ∧
      (∀ r : X64Reg, r ≠ rdx → r ≠ rcx → r ≠ rax → r ≠ rsp →
        s1.cpu.gpr.get r = s.cpu.gpr.get r) ∧
      (∀ (sp : HostSpan) (acc : Access),
        X86SpanPerm prof.feat s sp acc → X86SpanPerm prof.feat s1 sp acc)) := by
  have hleW : b.bytes.size ≤ (emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size :=
    hcode.start.1
  have hleA := (isPrefix_emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args).1
  have hretCan : Addr.canonical prof.feat.la57
      (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o)) = true := by
    obtain ⟨d, hsl, -, -⟩ := hcode.call
    have h5 : ((callRel32 d).map byteToU8).length = 5 := rfl
    have hle := hsl.1
    rw [h5] at hle
    have hcc := hdisj.code_canonical
    unfold HostSpan.canonicalLa48 la48UserLimit at hcc
    apply canonical_of_lt
    unfold probeRetOff
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h2 : ExecSteps prof (1 + probeArgSteps spanArg) s (fun sA => ∃ sW : State,
      (StateAtFlags s sW
        (Addr.add arena.codeSpan.base
          (o + ((emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set rdx (vm.getReg reg.val.toUInt8 + sext32To64 minOff).toBitVec)
        (fun f' => f' = { s.cpu.rflags with rf := false }) ∧ sW.thread = s.thread) ∧
      ProbeArgsDone sW sA
        (Addr.add arena.codeSpan.base
          (o + ((emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size - b.bytes.size) +
            ((emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args).bytes.size -
              (emitX64WinStart b rdx reg.val.toUInt8 minOff).bytes.size))) spanArg args) :=
    (winStart_step prof s b buf arena.codeSpan.base o vm reg minOff hcode.start hrip hload
      hrel).trans fun sW hW =>
      (probeArgs_step prof sW _ buf arena.codeSpan.base _ spanArg args hcode.argLoad
        hW.1.1.rip_eq
        (loadedX64_of_same_mem_pkru hload (by rw [hW.1.1.proc_eq]) hW.1.1.pkru_eq)
        hW.1.1.tf_false (by rw [hW.1.2]; exact hac)).mono fun sA h => ⟨sW, hW, h⟩
  refine h2.trans fun sA hA => ?_
  · obtain ⟨sW, ⟨⟨hst0, hfl0⟩, hth0⟩, hproc, hth, hpkru, hrip', htf', hac', hrcx, hrax, hkeep⟩ := hA
    have hmemA : sA.proc.mm.mem = s.proc.mm.mem := by rw [hproc, hst0.proc_eq]
    have hpkA : sA.cpu.pkru = s.cpu.pkru := hpkru.trans hst0.pkru_eq
    have hripA : sA.cpu.rip = Addr.add arena.codeSpan.base
        (o + ((emitProbeArgs (emitX64WinStart b rdx reg.val.toUInt8 minOff) spanArg args).bytes.size -
          b.bytes.size)) := by
      rw [hrip']; congr 1; omega
    have hspA : sA.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff := by
      rw [hkeep rsp (by decide) (by decide), hst0.gprs_eq, gprs_get_set_ne _ (by decide)]
      exact hsp
    have hnaA : X86PrivNoAlias sA.proc.mm.mem := by rw [hmemA]; exact hna
    have hmapA : X86GuestMemMapped arena vm.mem sA.proc.mm.mem := by rw [hmemA]; exact hmap
    have hpermA : X86SpanPerm prof.feat sA arena.hostSpSpan .write :=
      x86_spanPerm_of_same_mem_pkru hpermSp hmemA hpkA
    have hloadA : CodeBuf.LoadedX64 prof.feat sA arena.codeSpan.base buf :=
      loadedX64_of_same_mem_pkru hload hmemA hpkA
    refine (step_x64CallResolved prof sA buf arena.codeSpan.base _ probeAddr arena.hostSpSpan spOff
      hloadA htf' hac' (by rw [hth, hth0]; exact hshstk) hpermA hsp_lo hsp_hi hspA hripA
      hcode.call).mono fun s1 ⟨hproc1, hth1, hpk1, hrip1, htf1, hac1, hgpr1, _⟩ => ?_
    have hmem1 : s1.proc.mm.mem = writeBytes sA.proc.mm.mem
        (Addr.add arena.hostSpSpan.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o)) 8) := by
      rw [hproc1]; rfl
    have hblen : (ZellicX86.toBytesLE
        (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o)) 8).length = 8 :=
      zellicX86_toBytesLE_length _ _
    have hret : ZellicX86.ofBytesLE 64
        (readBytes s1.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff - 8)) 8) =
        Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o) := by
      rw [hmem1]
      exact readBytes8_writeBytes8_roundtrip prof.feat sA arena.hostSpSpan (spOff - 8) _ hnaA
        hdisj.hostSp_canonical hpermA (by omega)
    have hgetA : ∀ r : X64Reg, r ≠ rsp → s1.cpu.gpr.get r = sA.cpu.gpr.get r := fun r hr => by
      rw [hgpr1, gprs_get_set_ne _ (Ne.symm hr)]
    have hkeepAll : ∀ r : X64Reg, r ≠ rdx → r ≠ rcx → r ≠ rax → r ≠ rsp →
        s1.cpu.gpr.get r = s.cpu.gpr.get r := fun r h1 h2 h3 h4 => by
      rw [hgetA r h4, hkeep r h2 h3, hst0.gprs_eq, gprs_get_set_ne _ (Ne.symm h1)]
    generalize ZellicX86.toBytesLE
      (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o)) 8 = bs at hmem1 hblen
    have hinT : (spOff - 8) + bs.length ≤ arena.hostSpSpan.len := by rw [hblen]; omega
    refine ⟨⟨hrip1, ?_, ⟨htf1, hrel.2.1, fun i => ?_⟩, hac1, ?_, ?_, ?_, ?_, ?_, ?_, hret, ?_, hsp_lo, hsp_hi, hretCan⟩,
      hpk1.trans hpkA, hkeepAll, ?_⟩
    · exact loadedX64_writeBytes_disjoint_span (targetSpan := arena.hostSpSpan)
        (codeSpan := arena.codeSpan) (off := spOff - 8) (bs := bs) hmem1 hpk1 hnaA
        hdisj.hostSp_canonical hdisj.code_canonical hdisj.hostSp_disjoint_code hinT hbufLen hloadA
    · rw [hkeepAll _ (hostReg_ne_rdx i) (hostReg_ne_rcx i) (hostReg_ne_rax i) (X64IsaLemmas.hostReg_ne_rsp i)]
      exact hrel.2.2 i
    · rw [hmem1]; exact x86_writeBytes_preserves_noAlias _ _ _ hnaA
    · rw [hmem1]; exact x86_guestMemMapped_writeHostSp arena vm.mem sA.proc.mm.mem (spOff - 8) bs
        hdisj hnaA hmapA hinT
    · rw [hgetA rdx (by decide), hkeep rdx (by decide) (by decide), hst0.gprs_eq, gprs_get_set_self]
    · rw [hgetA rcx (by decide)]; exact hrcx
    · intro sp hsp'; rw [hgetA rax (by decide)]; exact hrax sp hsp'
    · rw [hgpr1, gprs_get_set_self]
    · rw [hth1, hth, hth0]; exact hshstk
    · intro sp acc hp i hi
      obtain ⟨hcan, hchk⟩ := hp i hi
      refine ⟨hcan, ?_⟩
      rw [hmem1, hpk1, x86_writeBytes_preserves_check _ prof.feat _ acc _ _ bs hnaA, hmemA, hpkA]
      exact hchk

/-- The state a probe helper returns in when the probed range is valid guest memory. -/
structure ProbeReturn (prof : Profile) (arena : NativeArena) (buf : ByteArray) (vm : VmState)
    (s1 s' : State) (retAddr : Addr) (lw : LiveWindow) (spOff : Nat) : Prop where
  rip     : s'.cpu.rip = retAddr
  loaded  : CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf
  rel     : X64SimRel vm s'
  ac      : s'.cpu.rflags.ac = false
  noAlias : X86PrivNoAlias s'.proc.mm.mem
  mapped  : X86GuestMemMapped arena vm.mem s'.proc.mm.mem
  ptr     : s'.cpu.gpr.get rdx = Addr.add (arena.regionPtr lw.region) lw.hostOff
  spReg   : s'.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff
  keep    : ∀ r : X64Reg, r ≠ rdx → r ≠ rcx → r ≠ rax → r ≠ rsp →
    s'.cpu.gpr.get r = s1.cpu.gpr.get r
  perm    : ∀ (sp : HostSpan) (acc : Access),
    X86SpanPerm prof.feat s1 sp acc → X86SpanPerm prof.feat s' sp acc

/-- **What a probe helper owes its call sites on a hit.** Entered as `ProbeEntry` describes,
    with whatever further host-frame facts `Extra` the helper's own proof needs, and given that
    the probed guest range is a valid window with the helper's access mode and span, the helper
    returns to the pushed return address with the window's host address in `rdx` and nothing
    else of the guest state disturbed. The singleton helper (`emitSingleton`, shared with the
    eager backend) and the run helper (`emitRunProbe`) are each a candidate; this predicate is
    a hypothesis of the call-site theorems below, to be discharged by the helper's own proof. -/
def ProbeContract (prof : Profile) (arena : NativeArena) (buf : ByteArray) (probeAddr : Addr)
    (wr : Bool) (SpanOk : Option UInt32 → LiveWindow → Prop)
    (Extra : VmState → State → Prop) : Prop :=
  ∀ (vm : VmState) (s1 : State) (retAddr : Addr) (spanArg : Option UInt32) (args : UInt32)
    (spOff : Nat) (lw : LiveWindow),
    ProbeEntry prof arena buf vm s1 probeAddr retAddr (lw.baseVal + sextInt64 lw.minOff) spanArg
      args spOff →
    Extra vm s1 → WinValid vm lw → lw.writable = wr → SpanOk spanArg lw →
    ExecReach prof s1 (fun s' => ProbeReturn prof arena buf vm s1 s' retAddr lw spOff)

/-- **A probe call site establishes the run invariant.** Relative to the helper's contract, the
    call site (singleton or run form) ends at the instruction after the call with the window
    valid, its host address in `rdx`, and every guest register, `rbp`, `r15` and `rsp` as
    before. The accesses that follow are then covered by `run_load_simulates`,
    `run_storeReg_simulates` and `run_storeImm_simulates`. -/
theorem probeCall_establishes_runInv (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (b : CodeBuf) (vm : VmState) (s : State) (reg : Fin 10) (minOff : Int32)
    (spanArg : Option UInt32) (args : UInt32) (o spOff : Nat) (probeAddr : Addr)
    (wr : Bool) (SpanOk : Option UInt32 → LiveWindow → Prop) (Extra : VmState → State → Prop)
    (lw : LiveWindow)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hcode : ProbeCallLoaded prof arena buf b reg minOff spanArg args o probeAddr)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hshstk : s.thread.shstk = none)
    (hpermSp : X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ arena.hostSpSpan.len)
    (hsp : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hcontract : ProbeContract prof arena buf probeAddr wr SpanOk Extra)
    (hextra : ∀ s1, ProbeEntry prof arena buf vm s1 probeAddr
        (Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o))
        (vm.getReg reg.val.toUInt8 + sext32To64 minOff) spanArg args spOff → Extra vm s1)
    (hv : WinValid vm lw) (hreg : lw.baseReg = reg.val.toUInt8)
    (hmin : sextInt64 lw.minOff = sext32To64 minOff)
    (hwr : lw.writable = wr) (hspan : SpanOk spanArg lw)
    (hpermR : X86SpanPerm prof.feat s (arena.regionSpan lw.region) .read)
    (hpermW : lw.writable = true → X86SpanPerm prof.feat s (arena.regionSpan lw.region) .write) :
    ExecReach prof s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base (probeRetOff b reg minOff spanArg args o) ∧
      RunInv prof arena buf lw vm s' ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
      ∀ r : X64Reg, r ≠ rdx → r ≠ rcx → r ≠ rax → r ≠ rsp →
        s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hvaddr : lw.baseVal + sextInt64 lw.minOff = vm.getReg reg.val.toUInt8 + sext32To64 minOff := by
    rw [hv.1, hreg, hmin]
  refine (ExecReach.of_steps (probeCall_reaches_entry prof arena buf b vm s reg minOff spanArg args
    o spOff probeAddr hdisj hbufLen hcode hrip hload hrel hac hna hmap hshstk hpermSp hsp_lo hsp_hi
    hsp)).trans fun s1 ⟨hentry, hpk1, hkeep1, hperm1⟩ => ?_
  refine (hcontract vm s1 _ spanArg args spOff lw (by rw [hvaddr]; exact hentry) (hextra s1 hentry)
    hv hwr hspan).mono fun s' hr => ?_
  exact ⟨hr.rip, ⟨hr.loaded, hr.rel, hr.ac, hr.noAlias, hr.mapped, hv, hr.ptr,
      hr.perm _ _ (hperm1 _ _ hpermR), fun hw => hr.perm _ _ (hperm1 _ _ (hpermW hw))⟩,
    by rw [hr.spReg, hsp],
    fun r h1 h2 h3 h4 => by rw [hr.keep r h1 h2 h3 h4, hkeep1 r h1 h2 h3 h4]⟩

/-- **`memory`'s load call site simulates the guest load.** The code `emitOp` emits for a load
    through `r0..r9` that is not a frame access (address computation, probe call, one load
    through `rdx`) executes the guest `ldx` step, relative to the singleton probe's contract. -/
theorem memory_load_simulates (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (est : EmitState) (pc refund : Nat) (prog : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (cold : Bool) (s : State) (w : MemWidth) (dst reg : Fin 10)
    (off : Int16) (o spOff : Nat) (probeAddr : Addr)
    (SpanOk : Option UInt32 → LiveWindow → Prop) (Extra : VmState → State → Prop)
    (lw : LiveWindow)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hg : prog.cfg.enableStackFrameGaps = false)
    (hcode : ProbeCallLoaded prof arena buf est.cb reg (Int32.ofInt off.toInt) none
      (packColdArgs pc.toUInt32 refund.toUInt32) o probeAddr)
    (hacc : EmittedAt
      (emitCallFixup (emitProbeArgs (emitX64WinStart est.cb rdx reg.val.toUInt8
        (Int32.ofInt off.toInt)) none (packColdArgs pc.toUInt32 refund.toUInt32))
        (probeId est.targets.numSlots false w))
      (memory est pc refund false w reg.val.toUInt8 off
        (fun b => emitX64FastWinLoad b 0 w dst.val.toUInt8 0)).cb buf
      (probeRetOff est.cb reg (Int32.ofInt off.toInt) none
        (packColdArgs pc.toUInt32 refund.toUInt32) o))
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base o)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel st.vm s) (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena st.vm.mem s.proc.mm.mem)
    (hshstk : s.thread.shstk = none)
    (hpermSp : X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ arena.hostSpSpan.len)
    (hsp : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hcontract : ProbeContract prof arena buf probeAddr false SpanOk Extra)
    (hextra : ∀ s1, ProbeEntry prof arena buf st.vm s1 probeAddr
        (Addr.add arena.codeSpan.base (probeRetOff est.cb reg (Int32.ofInt off.toInt) none
          (packColdArgs pc.toUInt32 refund.toUInt32) o))
        (st.vm.getReg reg.val.toUInt8 + sext32To64 (Int32.ofInt off.toInt)) none
        (packColdArgs pc.toUInt32 refund.toUInt32) spOff → Extra st.vm s1)
    (hv : WinValid st.vm lw) (hreg : lw.baseReg = reg.val.toUInt8)
    (hminOff : lw.minOff = off.toInt) (hspanW : w.bytes.toNat ≤ lw.span)
    (hwr : lw.writable = false) (hspan : SpanOk none lw)
    (hpermR : X86SpanPerm prof.feat s (arena.regionSpan lw.region) .read) :
    ∃ st' : PackedIrState,
      stepOpView prog sys (.ldx w dst.val.toUInt8 reg.val.toUInt8 off) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧
      ExecReach prof s (fun s' =>
        s'.cpu.rip = Addr.add arena.codeSpan.base
          (o + ((memory est pc refund false w reg.val.toUInt8 off
            (fun b => emitX64FastWinLoad b 0 w dst.val.toUInt8 0)).cb.bytes.size -
              est.cb.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel st'.vm s' ∧
        s'.cpu.rflags.ac = false ∧
        X86GuestMemMapped arena st'.vm.mem s'.proc.mm.mem ∧
        s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
        ∀ r : X64Reg, r ≠ rdx → r ≠ rcx → r ≠ rax → r ≠ rsp → r ≠ hostReg dst →
          s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hmin0 : lw.minOff + (((0 : UInt16).toNat : Nat) : Int) = off.toInt := by
    rw [hminOff]; simp
  have hle0 : (0 : UInt16).toNat + w.bytes.toNat ≤ lw.span := by simpa using hspanW
  have hguest : ({ st.vm with cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg prog.cfg w
      (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg lw.baseReg + sextInt64 off.toInt) =
      some (readRegionBytes (getRegion st.vm.mem lw.region) w (lw.hostOff + (0 : UInt16).toNat)) :=
    WinValid.load hv prog.cfg hg w off 0 hmin0 hle0
  have hstep : ∃ st' : PackedIrState,
      stepOpView prog sys (.ldx w dst.val.toUInt8 lw.baseReg off) st cold = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 := by
    refine ⟨?st', ?h1, ?h2, ?h3⟩
    case h1 => simp only [stepOpView]; rw [hguest]
    case h2 => rfl
    case h3 => rfl
  obtain ⟨st', hst', hpc', hcu'⟩ := hstep
  have hlo16 : -(2 ^ 15 : Int) ≤ off.toInt := @BitVec.le_toInt 16 off.toBitVec
  have hhi16 : off.toInt < (2 ^ 15 : Int) := @BitVec.toInt_lt 16 off.toBitVec
  have hmin : sextInt64 lw.minOff = sext32To64 (Int32.ofInt off.toInt) := by
    rw [BitVecBridges.sext32To64_eq_sextInt64, hminOff, Int32.toInt_ofInt_of_le (by omega) (by omega)]
  have hcb := memory_cb est pc refund false w reg.val.toUInt8 off
    (fun b => emitX64FastWinLoad b 0 w dst.val.toUInt8 0)
  rw [hcb] at hacc
  refine ⟨st', by rw [← hreg]; exact hst', hpc', hcu', ?_⟩
  refine (probeCall_establishes_runInv prof arena buf est.cb st.vm s reg (Int32.ofInt off.toInt)
    none (packColdArgs pc.toUInt32 refund.toUInt32) o spOff probeAddr false SpanOk Extra lw hdisj
    hbufLen hcode hrip hload hrel hac hna hmap hshstk hpermSp hsp_lo hsp_hi hsp hcontract hextra hv
    hreg hmin hwr hspan hpermR (fun h => by rw [hwr] at h; cases h)).trans
    fun s2 ⟨hrip2, hinv, hsp2, hkeep2⟩ => ?_
  obtain ⟨st'', hst'', _, _, hexec⟩ := run_load_simulates prof arena _ buf _ prog sys st cold s2 lw
    w dst off 0 hg hinv hmin0 hle0 hacc hrip2
  have heq : st'' = st' := PackedStepOutcome.cont.inj (hst''.symm.trans hst')
  subst heq
  have hleA := hcode.start.1
  have hleB := (isPrefix_emitProbeArgs (emitX64WinStart est.cb rdx reg.val.toUInt8
    (Int32.ofInt off.toInt)) none (packColdArgs pc.toUInt32 refund.toUInt32)).1
  have hleC := hacc.1
  have hszCall : (emitCallFixup (emitProbeArgs (emitX64WinStart est.cb rdx reg.val.toUInt8
      (Int32.ofInt off.toInt)) none (packColdArgs pc.toUInt32 refund.toUInt32))
      (probeId est.targets.numSlots false w)).bytes.size =
      (emitProbeArgs (emitX64WinStart est.cb rdx reg.val.toUInt8 (Int32.ofInt off.toInt)) none
        (packColdArgs pc.toUInt32 refund.toUInt32)).bytes.size + 5 := by
    simp [emitCallFixup, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.emitU8]
  refine ExecReach.of_steps (hexec.mono fun s' ⟨h1, h2, h3, h4, h5, _, h7, _⟩ => ?_)
  refine ⟨?_, h2, h3, h4, h5, by rw [h7 rsp (X64IsaLemmas.hostReg_ne_rsp dst).symm, hsp2],
    fun r r1 r2 r3 r4 r5 => by rw [h7 r r5, hkeep2 r r1 r2 r3 r4]⟩
  rw [h1, hcb]
  congr 1
  unfold probeRetOff
  omega

#trjitt_verify_axioms emitOp_ordinary
#trjitt_verify_axioms emitOp_ldx_frame
#trjitt_verify_axioms emitOp_ldx_probe
#trjitt_verify_axioms emitOp_fastFrameLoad
#trjitt_verify_axioms emitOp_fastWinLoad
#trjitt_verify_axioms memLoadWidth_sound
#trjitt_verify_axioms memStoreWidth_sound
#trjitt_verify_axioms step_mov64mi
#trjitt_verify_axioms memStoreImm_sound
#trjitt_verify_axioms FrameMapped.offset
#trjitt_verify_axioms fastFrameLoad_sound
#trjitt_verify_axioms fastFrameStoreReg_sound
#trjitt_verify_axioms fastFrameStoreImm_sound
#trjitt_verify_axioms fastFrameLoad_simulates
#trjitt_verify_axioms fastFrameStoreReg_simulates
#trjitt_verify_axioms fastFrameStoreImm_simulates
#trjitt_verify_axioms emitOp_ldx_frame_simulates
#trjitt_verify_axioms fastWinLoad_sound
#trjitt_verify_axioms fastWinStoreReg_sound
#trjitt_verify_axioms fastWinStoreImm_sound
#trjitt_verify_axioms WinValid.load
#trjitt_verify_axioms WinValid.store
#trjitt_verify_axioms run_load_simulates
#trjitt_verify_axioms run_storeReg_simulates
#trjitt_verify_axioms run_storeImm_simulates
#trjitt_verify_axioms memory_cb
#trjitt_verify_axioms probeCall_reaches_entry
#trjitt_verify_axioms probeCall_establishes_runInv
#trjitt_verify_axioms memory_load_simulates

end Trjitt.Backend.X64Lazy
