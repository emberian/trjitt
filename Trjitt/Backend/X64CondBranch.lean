import Trjitt.Backend.X64OpSimAluAll

/-!
# Conditional branches of the x86-64 backend, in every emitted shape

`emitBranchWithOptionalRefund` ends a conditional slot. Without a refund it is one branch: a
two-byte back edge when the target is bound close behind the cursor, and a relaxable branch
otherwise. With a refund it is a two-byte skip on the inverted condition over
`add r15, refund` and a jump, itself a two-byte back edge or a fixed five-byte jump.
`condBranch_run` runs all of them: from flags that make the condition equal `taken`, the host
reaches the bound target with the refund returned, or the end of the slot's bytes.
-/

namespace Trjitt.Backend.X64CondBranch

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64FusedTest (low32_toUInt64)
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## Runs that end with a known condition -/

/-- A run whose last state has flags on which the x86 condition `cc` equals `taken`. -/
def CondRun (prof : Profile) (base : Addr) (s0 : State) (k off : Nat) (G : Gprs) (cc : X64Cond)
    (taken : Bool) : Prop :=
  ExecSteps prof k s0 (fun t => StateAt s0 t (base.add off) G ∧ t.cpu.rflags.cond cc.code = taken)

/-- `n` instructions with bytes `bs` that take registers `G` to `G'` and leave `cc` equal to
    `taken`. -/
def FlagUpd (prof : Profile) (n : Nat) (bs : List Byte) (G G' : Gprs) (cc : X64Cond)
    (taken : Bool) : Prop :=
  ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G → BytesAt prof.feat s s.cpu.rip bs →
    ExecSteps prof n s (fun s' => StateAtFlags s s' (s.cpu.rip.add bs.length) G'
      (fun f => f.cond cc.code = taken))

theorem FlagInsn.upd {prof : Profile} {bs : List Byte} {G : Gprs} {cc : X64Cond} {taken : Bool}
    (h : FlagInsn prof bs G cc taken) : FlagUpd prof 1 bs G G cc taken :=
  fun s htf hg hb => by
    have h1 := h s htf hg hb
    rw [hg] at h1
    exact h1

/-- A run, then instructions that decide the condition. -/
theorem CondRun.of_run {prof : Profile} {base : Addr} {img : ByteArray} {s0 : State}
    {k n off : Nat} {G G' : Gprs} {cc : X64Cond} {taken : Bool} {bs : List Byte}
    (h : Run prof base s0 k off G) (hload : CodeBuf.LoadedX64 prof.feat s0 base img)
    (hf : FlagUpd prof n bs G G' cc taken) (hb : X64BytesAt img off (bs.map byteToU8)) :
    CondRun prof base s0 (k + n) (off + bs.length) G' cc taken := by
  refine ExecSteps.trans h (fun s1 h1 => ?_)
  have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
  refine (hf s1 h1.tf_false h1.gprs_eq
    (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)).mono (fun s2 h2 => ?_)
  have h3 := h1.trans h2.base
  rw [h1.rip_eq, addr_add_add] at h3
  exact ⟨h3, h2.flags⟩

/-! ## The refunded exit with a short back edge -/

/-- With a non-zero refund and a target close behind, `emitBranchWithOptionalRefund` records
    what `jcc !cc rel8; add r15, refund; jmp rel8` records and holds its bytes with the skip's
    displacement patched. -/
theorem branchRefund_short (c : CodeBuf) (cc : X64Cond) (tid target : UInt32) {refund : Nat}
    (hne : (refund == 0) = false)
    (hsh : shortBackEdge target (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes.size = true) :
    (emitBranchWithOptionalRefund c (some cc) tid refund target).fixups =
      (emitBackEdge (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)) none target).fixups ∧
    (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes =
      (emitBackEdge (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)) none target).bytes.set! (c.bytes.size + 1)
        (Int8.ofInt (((emitBackEdge (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
          (Int32.ofInt refund)) none target).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int))).toUInt8 := by
  unfold emitBranchWithOptionalRefund
  simp only [hne, hsh, Bool.false_eq_true, ↓reduceIte]
  constructor <;> first | rfl | trivial

/-- **The refunded conditional exit in the relaxed image, for both jumps.** The skip sits at the
    remapped cursor `R` and lands on the end of the slot's bytes, the refund follows it, and the
    jump reaches the remapped offset bound to `tid`. -/
theorem refundExit_layout (offs : Array UInt32) (ptid : UInt32) {c cb : CodeBuf} {cc : X64Cond}
    {tid target : UInt32} {refund : Nat} (hw : CodeBufFixupsWf c) (wf : X64RelaxFixupsWf cb)
    (hne : (refund == 0) = false)
    (ext : X64Ext (emitBranchWithOptionalRefund c (some cc) tid refund target) cb)
    (htid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat)
    (hbound : ∀ start, shortBackEdge target start = true → offs[tid.toNat]! = target) :
    X64Ext c cb ∧
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 (invertCond cc)
      (x64RemapOff cb offs c.bytes.size) (x64RemapOff cb offs c.bytes.size + 2)
      (x64RemapOff cb offs
        (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes.size) ∧
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs c.bytes.size + 2)
      ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) ∧
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs c.bytes.size + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length)
      (x64RemapOff cb offs
        (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes.size)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  have hLa := alu64ri32_len_le .add x64Cu (Int32.ofInt refund)
  have hb1 : (emitJccRel8 c (invertCond cc) 0).bytes =
      CodeBuf.pushBytes c.bytes ((jccRel8 (invertCond cc) 0).map byteToU8) :=
    emitJccRel8_bytes _ _ _
  have hf1 : (emitJccRel8 c (invertCond cc) 0).fixups = c.fixups := rfl
  have hb2 : (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes = CodeBuf.pushBytes (emitJccRel8 c (invertCond cc) 0).bytes
        ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) := emitAlu64ri32_bytes _ _ _ _
  have hf2 : (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).fixups = (emitJccRel8 c (invertCond cc) 0).fixups := rfl
  have hs1 : (emitJccRel8 c (invertCond cc) 0).bytes.size = c.bytes.size + 2 := by
    rw [hb1, CodeBuf.pushBytes_size]
    rfl
  have hs2 : (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes.size = c.bytes.size + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length := by
    rw [hb2, CodeBuf.pushBytes_size, List.length_map, hs1]
  cases hsh : shortBackEdge target (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes.size with
  | false =>
    obtain ⟨-, h2, h3, h4, h5⟩ := refundExit_final offs ptid hw wf rfl (Nat.le_refl _) hne hsh ext
      htid hv.1
    rw [Nat.sub_self, Nat.add_zero] at h2 h3 h4 h5
    obtain ⟨hfP, hbP⟩ := branchRefund_far c cc tid target hne hsh
    refine ⟨?_, by rw [h5]; exact h2, h3, by rw [h5]; exact h4⟩
    have x := (X64Ext.of_pure (b := c) (by rw [hb1]; exact CodeBuf.isPrefix_pushBytes _ _)
      hf1).trans (X64Ext.of_pure (by rw [hb2]; exact CodeBuf.isPrefix_pushBytes _ _) hf2)
    have h32 := wf.sizeLt
    have hcb := ext.bytes.1
    generalize emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu (Int32.ofInt refund) = c2
      at hfP hbP hs2 x
    have h3def : emitJmpFixup c2 tid = (c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32 := rfl
    have hsE : (c2.emitU8 0xE9).bytes.size = c2.bytes.size + 1 := ByteArray.size_push
    have hszP : (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes.size =
        c2.bytes.size + 5 := by
      rw [hbP, CodeBuf.byteArray_size_set!, h3def, emitRel32Fixup_size, hsE]
    have y : X64Ext c (emitJmpFixup c2 tid) := by
      refine x.trans (X64Ext.of_pushFixup
        (f := ((c2.emitU8 0xE9).bytes.size.toUInt32, tid, fixupKindRel32)) ?_ ?_ ?_)
      · rw [h3def]
        exact (CodeBuf.isPrefix_emitU8 c2 0xE9).trans (CodeBuf.isPrefix_emitRel32Fixup _ _ _)
      · rw [h3def, emitRel32Fixup_fixups]
        rfl
      · rw [spanStart_fixed rfl]
        show _ ≤ (c2.emitU8 0xE9).bytes.size.toUInt32.toNat
        rw [toUInt32_toNat_of_lt (by omega)]
        omega
    refine X64Ext.trans ⟨?_, by rw [hfP]; exact y.count, fun i hi => by rw [hfP]; exact y.same i hi,
      fun i h1 h2 => by rw [hfP] at h2 ⊢; exact y.later i h1 h2⟩ ext
    refine ⟨by omega, fun i hi => ?_⟩
    rw [hbP, Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_ne _ _ _ _ (by omega)]
    exact y.bytes.2 i hi
  | true =>
    obtain ⟨hfP, hbP⟩ := branchRefund_short c cc tid target hne hsh
    generalize emitBranchWithOptionalRefund c (some cc) tid refund target = cP at ext hfP hbP ⊢
    have x12 := (X64Ext.of_pure (b := c) (by rw [hb1]; exact CodeBuf.isPrefix_pushBytes _ _)
      hf1).trans (X64Ext.of_pure (by rw [hb2]; exact CodeBuf.isPrefix_pushBytes _ _) hf2)
    have hw2 := wf_of_ext_count hw x12 (by rw [hf2, hf1])
    have pre1 : CodeBuf.IsPrefix (emitJccRel8 c (invertCond cc) 0).bytes (emitAlu64ri32
        (emitJccRel8 c (invertCond cc) 0) .add x64Cu (Int32.ofInt refund)).bytes := by
      rw [hb2]; exact CodeBuf.isPrefix_pushBytes _ _
    have pre0 : X64BytesAt (emitJccRel8 c (invertCond cc) 0).bytes c.bytes.size
        ((jccRel8 (invertCond cc) 0).map byteToU8) := by
      rw [hb1]; exact CodeBuf.sliceAt_pushBytes c.bytes _
    have hadd2 : X64BytesAt (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)).bytes (c.bytes.size + 2)
        ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) := by
      rw [hb2, ← hs1]; exact CodeBuf.sliceAt_pushBytes _ _
    have hcnt : (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)).fixups.size = c.fixups.size := by rw [hf2, hf1]
    generalize emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu (Int32.ofInt refund) = c2
      at hfP hbP hs2 hsh x12 hw2 pre1 hadd2 hcnt
    generalize emitJccRel8 c (invertCond cc) 0 = c1 at hs1 pre1 pre0
    have xE := ext_emitBackEdge c2 none target
    have hcE := emitBackEdge_count c2 none target
    have hsE := emitBackEdge_size c2 none target
    have hbE := emitBackEdge_none_bytes c2 target
    obtain ⟨_, hle, hlo, hhi⟩ := (shortBackEdge_range target c2.bytes.size).mp hsh
    have htgt := hbound _ hsh
    rw [htgt] at hv ⊢
    have hszP : cP.bytes.size = c2.bytes.size + 2 := by
      rw [hbP, CodeBuf.byteArray_size_set!, hsE]
    have hcb := ext.bytes.1
    have hin : c.bytes.size + 1 < cb.bytes.size := by omega
    have hget : ∀ i, i ≠ c.bytes.size + 1 →
        cP.bytes.get! i = (emitBackEdge c2 none target).bytes.get! i := fun i hi => by
      rw [hbP]
      exact Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_ne _ _ _ _ (Ne.symm hi)
    -- the final buffer with the skip's displacement as first emitted: same fixups, same offsets
    let patch : UInt8 := (emitBackEdge c2 none target).bytes.get! (c.bytes.size + 1)
    let cbU : CodeBuf := { cb with bytes := cb.bytes.set! (c.bytes.size + 1) patch }
    have hUs : cbU.bytes.size = cb.bytes.size := CodeBuf.byteArray_size_set! _ _ _
    have hUf : cbU.fixups = cb.fixups := rfl
    have extU : X64Ext (emitBackEdge c2 none target) cbU := by
      refine ⟨⟨by rw [hUs]; omega, fun i hi => ?_⟩, by rw [hUf, ← hfP]; exact ext.count,
        fun i hi => by rw [hUf, ← hfP]; exact ext.same i (by rw [hfP]; exact hi),
        fun i h1 h2 => ?_⟩
      · by_cases hic : i = c.bytes.size + 1
        · subst hic
          exact Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_self _ _ _ hin
        · show (cb.bytes.set! _ _).get! i = _
          rw [Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_ne _ _ _ _ (Ne.symm hic),
            ← hget i hic]
          exact ext.bytes.2 i (by omega)
      · rw [hUf]
        have h := ext.later i (by rw [hfP]; exact h1) h2
        rw [hszP] at h
        rw [hsE]
        exact h
    have wfU : X64RelaxFixupsWf cbU := ⟨by rw [hUs]; exact wf.sizeLt,
      fun i hi => by rw [hUs]; exact wf.inBounds i hi, wf.ordered⟩
    have hvU : ValidX64TargetOff cbU target.toNat := ⟨by rw [hUs]; exact hv.1, hv.2⟩
    have hrig : x64RemapOff cb offs cP.bytes.size =
        x64RemapOff cb offs target.toNat + (cP.bytes.size - target.toNat) := by
      have h := backEdge_rigid offs hw2 wfU extU hle (valid_at_cursor extU xE hvU)
      rw [hsE] at h
      rw [hszP]
      exact h
    have xP : X64Ext c cP := by
      refine ⟨⟨by omega, fun i hi => ?_⟩, by rw [hfP]; exact (x12.trans xE).count,
        fun i hi => by rw [hfP]; exact (x12.trans xE).same i hi,
        fun i h1 h2 => by rw [hfP] at h2 ⊢; exact (x12.trans xE).later i h1 h2⟩
      rw [hget i (by omega)]
      exact (x12.trans xE).bytes.2 i hi
    have hcountP : cP.fixups.size = c.fixups.size := by rw [hfP, hcE, hcnt]
    have fs := FixedSpan.of_ext xP hcountP
    have hend := fixedSpan_rigid offs hw fs ext wf (o := cP.bytes.size) (by omega) (Nat.le_refl _)
    have hnone : ∀ (off : Nat) (bs : List UInt8), ∀ k, c.fixups.size ≤ k → k < cP.fixups.size →
        cP.fixups[k]!.1.toNat + 4 ≤ off ∨ off + bs.length ≤ cP.fixups[k]!.1.toNat :=
      fun off bs k h1 h2 => by omega
    have hmov : ∀ (off : Nat) (bs : List UInt8),
        X64BytesAt (emitBackEdge c2 none target).bytes off bs → c.bytes.size + 2 ≤ off →
        X64BytesAt cP.bytes off bs := fun off bs h ho =>
      ⟨by rw [hszP, ← hsE]; exact h.1, fun i hi => by rw [hget _ (by omega)]; exact h.2 i hi⟩
    have hskipP : X64BytesAt cP.bytes c.bytes.size
        ((jccRel8 (invertCond cc) (Int8.ofInt (((emitBackEdge c2 none target).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int)))).map byteToU8) := by
      refine ⟨by show c.bytes.size + 2 ≤ _; omega, fun i hi => ?_⟩
      match i, hi with
      | 0, _ =>
        rw [hget _ (by omega), xE.bytes.2 _ (by omega), pre1.2 _ (by omega)]
        exact pre0.2 0 (Nat.zero_lt_succ _)
      | 1, _ =>
        rw [hbP]
        rw [Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_self _ _ _ (by omega)]
        exact (byteToU8_ofNat _).symm
    have q1 := fixedSpan_bytes offs ptid hw fs ext wf (Nat.le_refl _) hskipP (hnone _ _)
    have q2 := fixedSpan_bytes offs ptid hw fs ext wf (off := c.bytes.size + 2) (by omega)
      (hmov _ _ (x64BytesAt_mono xE.bytes hadd2) (Nat.le_refl _)) (hnone _ _)
    have q3 := fixedSpan_bytes offs ptid hw fs ext wf (off := c2.bytes.size) (by omega)
      (hmov _ _ (by rw [hbE]; exact CodeBuf.sliceAt_pushBytes c2.bytes _) (by omega)) (hnone _ _)
    refine ⟨xP.trans ext, Or.inl ⟨rfl, by omega, by omega, ?_⟩, bytesAt_cast q2 (by omega),
      Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
    · have hD : ((x64RemapOff cb offs cP.bytes.size : Nat) : Int) -
          ((x64RemapOff cb offs c.bytes.size + 2 : Nat) : Int) =
          (((emitBackEdge c2 none target).bytes.size : Int) - ((c.bytes.size + 2 : Nat) : Int)) := by
        rw [hend, hsE]
        omega
      rw [hD]
      exact bytesAt_cast q1 (by omega)
    · have hD : ((x64RemapOff cb offs target.toNat : Nat) : Int) -
          ((x64RemapOff cb offs cP.bytes.size : Nat) : Int) =
          (target.toNat : Int) - ((c2.bytes.size + 2 : Nat) : Int) := by
        rw [hrig, hszP]
        omega
      rw [hD]
      exact bytesAt_cast q3 (by omega)

/-! ## Running the branch -/

/-- What a conditional exit needs of its target: the id is bound, to an instruction boundary
    inside the image, and a short back edge saw the binding that is final. -/
structure TargetOk (cb : CodeBuf) (offs : Array UInt32) (ptid tid target : UInt32) : Prop where
  lt    : tid.toNat < offs.size
  valid : ValidX64TargetOff cb offs[tid.toNat]!.toNat
  bound : ∀ start, shortBackEdge target start = true → offs[tid.toNat]! = target
  inImg : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size

/-- **Every shape of `emitBranchWithOptionalRefund` on a condition.** The host reaches the bound
    target when the condition holds, with the refund added to the meter, and the end of the
    slot's bytes when it does not. No other register changes. -/
theorem condBranch_run {prof : Profile} {base : Addr} {s0 : State} {offs : Array UInt32}
    {ptid tid target : UInt32} {c cb : CodeBuf} {cc : X64Cond} {refund k : Nat} {G : Gprs}
    {taken : Bool} (hw : CodeBufFixupsWf c) (wf : X64RelaxFixupsWf cb)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hrun : CondRun prof base s0 k (x64RemapOff cb offs c.bytes.size) G cc taken)
    (hrefund : refund < 2 ^ 31) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitBranchWithOptionalRefund c (some cc) tid refund target) cb)
    (ht : TargetOk cb offs ptid tid target)
    (hnext : x64RemapOff cb offs (emitBranchWithOptionalRefund c (some cc) tid refund
      target).bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size) :
    ∃ k' G', Run prof base s0 k' (if taken then x64RemapOff cb offs offs[tid.toNat]!.toNat
        else x64RemapOff cb offs
          (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes.size) G' ∧
      (∀ r, r ≠ x64Cu → G'.get r = G.get r) ∧
      G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 (if taken then refund else 0) := by
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have hJ : x64RemapOff cb offs offs[tid.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (small _) ht.valid.1) hsize
  have hE : x64RemapOff cb offs (emitBranchWithOptionalRefund c (some cc) tid refund
      target).bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (small _) ext.bytes.1) hsize
  -- one branch from a state whose condition is known
  have br : ∀ {t : State} {o fall tgt : Nat} {cc' : X64Cond} {b : Bool},
      StateAt s0 t (base.add o) G → t.cpu.rflags.cond cc'.code = b →
      X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 cc' o fall tgt →
      tgt < (finalizeX64CodeBuf cb offs ptid).1.size → fall < 2 ^ 31 → tgt < 2 ^ 31 →
      ExecSteps prof 1 t (fun t' => StateAt s0 t' (base.add (if b then tgt else fall)) G) := by
    intro t o fall tgt cc' b h1 hc hs hin hf htg
    have hl := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
    refine (jcc_either_rel8_or_rel32_spec prof t base _ cc' _ _ _ hl h1.rip_eq h1.tf_false
      (fun _ => (hl _ hin).1) hf htg hs).mono (fun t' h2 => ?_)
    have h2' : StateAt t t' (if ({ t.cpu.rflags with rf := false } : Rflags).cond cc'.code
        then base.add tgt else base.add fall) t.cpu.gpr := h2
    rw [rflags_cond_rf_false, hc, h1.gprs_eq] at h2'
    have h := h1.trans h2'
    cases b <;> exact h
  cases hz : (refund == 0)
  · -- skip, refund, jump
    obtain ⟨-, l1, l2, l3⟩ := refundExit_layout offs ptid hw wf hz ext ht.lt ht.valid ht.bound
    have hfall : x64RemapOff cb offs c.bytes.size + 2 < 2 ^ 31 := by
      have := l2.1
      rcases l3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    cases taken
    · refine ⟨_, G, ExecSteps.trans hrun (fun t h => br (b := true) h.1
        (by rw [rflags_cond_invertCond, h.2]; rfl) l1 hnext hfall hE),
        fun _ _ => rfl, (BitVec.add_zero _).symm⟩
    · have hstep : ExecSteps prof (k + (1 + (1 + 1))) s0 (fun t => StateAt s0 t
          (base.add (x64RemapOff cb offs offs[tid.toNat]!.toNat))
          (G.set x64Cu (G.get x64Cu + BitVec.ofNat 64 refund))) := by
        refine ExecSteps.trans hrun (fun t h => ExecSteps.trans (br (b := false) h.1
          (by rw [rflags_cond_invertCond, h.2]; rfl) l1 hnext hfall hE)
          (fun t1 h1 => ?_))
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
        refine ExecSteps.trans (step_alu64ri32 prof t1 .add (by decide) x64Cu (Int32.ofInt refund)
          h1.tf_false (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 l2))
          (fun t2 h2 => ?_)
        have h12 := h1.trans h2
        rw [h1.rip_eq, addr_add_add, h1.gprs_eq] at h12
        have hl2 := loadedX64_of_same_mem_pkru hload (by rw [h12.proc_eq]) h12.pkru_eq
        refine (jmp_either_rel8_or_rel32_spec prof t2 base _ _ _ _ hl2 h12.rip_eq h12.tf_false
          (hl2 _ ht.inImg).1 hE hJ l3).mono (fun t3 h3 => ?_)
        have h := h12.trans h3
        rw [h12.gprs_eq] at h
        have e : evalX64Alu .add (G.get x64Cu) ((Int32.ofInt refund).toBitVec.signExtend 64) =
            G.get x64Cu + BitVec.ofNat 64 refund := by
          rw [int32_ofNat_lt31_sext64 refund hrefund]
          rfl
        rw [e] at h
        exact h
      exact ⟨_, _, hstep, fun r hr => gprs_get_set_ne _ (Ne.symm hr) _, gprs_get_set_self _ _ _⟩
  · -- one local branch
    have h0 : refund = 0 := beq_iff_eq.mp hz
    subst h0
    have hform : emitBranchWithOptionalRefund c (some cc) tid 0 target =
        emitLocalBranch c (some cc) tid target := rfl
    rw [hform] at ext hE ⊢
    have site := jccSite_local (ptid := ptid) cc hw wf ext ht.lt ht.valid (ht.bound _)
    refine ⟨_, G, ExecSteps.trans hrun (fun t h => br h.1 h.2 site ht.inImg hE hJ),
      fun _ _ => rfl, ?_⟩
    cases taken <;> exact (BitVec.add_zero _).symm

#trjitt_verify_axioms CondRun.of_run
#trjitt_verify_axioms branchRefund_short
#trjitt_verify_axioms refundExit_layout
#trjitt_verify_axioms condBranch_run

end Trjitt.Backend.X64CondBranch
