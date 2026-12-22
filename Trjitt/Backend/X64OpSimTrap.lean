import Trjitt.Backend.X64OpSim
import Trjitt.Backend.X64BranchSites

/-!
# Trap edges and refunded exits of the x86-64 backend

A slot that can trap emits a fixed-width `rel32` branch to a fault stub in the middle of its
bytes. `FixedSpan b b'` is the emission `b → b'` that records only such fixups;
`fixedSpan_rigid`, `fixedSpan_bytes` and `fixedSpan_field` carry it through
`finalizeX64CodeBuf`: relaxation shifts the whole span by one amount, every byte outside the
fixups' fields sits verbatim, and each field holds the displacement to the remapped offset its
target id is bound to. The bytes are those of the final cursor, so a byte the emitter patched
after emitting it is read patched.

`TrapStep` is the halting sibling of `SlotStep`: the guest step halts and the host stands at
the first byte of the fault stub in `FaultStubEntry`.
-/

namespace Trjitt.Backend.X64OpSimTrap

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot)
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg cu_refund_step)

/-! ## Spans that record fixed-width fixups -/

/-- The emission `b → b'` recorded only fixed-width `rel32` fixups, each with its field inside
    the appended bytes, and kept `b`'s own fixups up to pinning. -/
structure FixedSpan (b b' : CodeBuf) : Prop where
  size  : b.bytes.size ≤ b'.bytes.size
  count : b.fixups.size ≤ b'.fixups.size
  old   : ∀ i, i < b.fixups.size → Pinned b.fixups[i]! b'.fixups[i]!
  new   : ∀ k, b.fixups.size ≤ k → k < b'.fixups.size →
            b'.fixups[k]!.2.2 = fixupKindRel32 ∧ b.bytes.size ≤ b'.fixups[k]!.1.toNat ∧
            b'.fixups[k]!.1.toNat + 4 ≤ b'.bytes.size

theorem FixedSpan.refl (b : CodeBuf) : FixedSpan b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => Pinned.refl _, fun _ h1 h2 => absurd h2 (by omega)⟩

/-- An emission that records nothing. -/
theorem FixedSpan.of_pure {b b' : CodeBuf} (hfix : b'.fixups = b.fixups)
    (hle : b.bytes.size ≤ b'.bytes.size) : FixedSpan b b' :=
  ⟨hle, by rw [hfix]; exact Nat.le_refl _, fun _ _ => by rw [hfix]; exact Pinned.refl _,
    fun _ h1 h2 => by rw [hfix] at h2; omega⟩

/-- An extension that records nothing new, whether or not it pinned earlier fixups. -/
theorem FixedSpan.of_ext {b b' : CodeBuf} (hb : X64Ext b b')
    (hcount : b'.fixups.size = b.fixups.size) : FixedSpan b b' :=
  ⟨hb.bytes.1, by omega, fun i hi => hb.same i hi, fun _ h1 h2 => by omega⟩

theorem FixedSpan.trans {b₁ b₂ b₃ : CodeBuf} (h₁ : FixedSpan b₁ b₂) (h₂ : FixedSpan b₂ b₃) :
    FixedSpan b₁ b₃ := by
  refine ⟨Nat.le_trans h₁.size h₂.size, Nat.le_trans h₁.count h₂.count,
    fun i hi => (h₁.old i hi).trans (h₂.old i (by have := h₁.count; omega)), fun k hlo hhi => ?_⟩
  by_cases hk : k < b₂.fixups.size
  · obtain ⟨n1, n2, n3⟩ := h₁.new k hlo hk
    obtain ⟨p1, _, p3⟩ := h₂.old k hk
    refine ⟨?_, by rw [p1]; exact n2, by rw [p1]; have := h₂.size; omega⟩
    rcases p3 with e | ⟨_, e⟩
    · rw [e, n1]
    · exact e
  · obtain ⟨n1, n2, n3⟩ := h₂.new k (by omega) hhi
    exact ⟨n1, by have := h₁.size; omega, n3⟩

/-- The fixups after `emitRel32Fixup` on a cursor `b1` that appended bytes to `b` and recorded
    nothing. -/
theorem rel32Fixup_fixups {b b1 : CodeBuf} (tid : UInt32) (kind : UInt8)
    (hfix1 : b1.fixups = b.fixups) :
    (b1.emitRel32Fixup tid kind).fixups.size = b.fixups.size + 1 ∧
    (b1.emitRel32Fixup tid kind).fixups[b.fixups.size]! = (b1.bytes.size.toUInt32, tid, kind) ∧
    ∀ i, i < b.fixups.size → (b1.emitRel32Fixup tid kind).fixups[i]! = b.fixups[i]! := by
  have hfx := emitRel32Fixup_fixups b1 tid kind
  refine ⟨by rw [hfx, Array.size_push, hfix1], ?_, fun i hi => ?_⟩
  · rw [hfx, getElem!_pos _ _ (by rw [Array.size_push, hfix1]; omega)]
    simp [hfix1]
  · rw [hfx, getElem!_pos _ i (by rw [Array.size_push, hfix1]; omega),
      Array.getElem_push_lt (by rw [hfix1]; exact hi), getElem!_pos _ i hi]
    simp [hfix1]

/-- Opcode bytes `b → b1`, then one fixed-width `rel32` field. -/
theorem FixedSpan.rel32 {b b1 : CodeBuf} (tid : UInt32) (hfix1 : b1.fixups = b.fixups)
    (hle : b.bytes.size ≤ b1.bytes.size) (hsize : b1.bytes.size < 2 ^ 32) :
    FixedSpan b (b1.emitRel32Fixup tid fixupKindRel32) := by
  obtain ⟨hsz, hlast, hold⟩ := rel32Fixup_fixups (b := b) (b1 := b1) tid fixupKindRel32 hfix1
  have hbytes := emitRel32Fixup_size b1 tid fixupKindRel32
  refine ⟨by omega, by omega, fun i hi => by rw [hold i hi]; exact Pinned.refl _,
    fun k hlo hhi => ?_⟩
  have hk : k = b.fixups.size := by omega
  subst hk
  rw [hlast]
  exact ⟨rfl, by rw [toUInt32_toNat_of_lt hsize]; exact hle,
    by rw [toUInt32_toNat_of_lt hsize]; omega⟩

theorem spanStart_fixed {f : Fixup} (hk : f.2.2 = fixupKindRel32) :
    x64FixupSpanStart f = f.1.toNat := by
  have e2 : (f.2.2 == fixupKindJmpRelax) = false := by rw [hk]; rfl
  have e3 : (f.2.2 == fixupKindJccRelax) = false := by rw [hk]; rfl
  unfold x64FixupSpanStart
  simp only [e2, e3, Bool.false_eq_true, ↓reduceIte]

/-- A fixup the span recorded is, in every buffer extending it, the same fixed-width fixup. -/
theorem fixedSpan_final {b b' cb : CodeBuf} (fs : FixedSpan b b') (ext : X64Ext b' cb) {k : Nat}
    (hlo : b.fixups.size ≤ k) (hhi : k < b'.fixups.size) :
    cb.fixups[k]!.1 = b'.fixups[k]!.1 ∧ cb.fixups[k]!.2.1 = b'.fixups[k]!.2.1 ∧
      cb.fixups[k]!.2.2 = fixupKindRel32 := by
  obtain ⟨p1, p2, p3⟩ := ext.same k hhi
  have hk := (fs.new k hlo hhi).1
  refine ⟨p1, p2, ?_⟩
  rcases p3 with e | ⟨_, e⟩
  · rw [e, hk]
  · exact e

theorem fixedSpan_oldEnd {b b' cb : CodeBuf} (hw : CodeBufFixupsWf b) (fs : FixedSpan b b')
    (ext : X64Ext b' cb) {i : Nat} (hi : i < b.fixups.size) :
    cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size := by
  have hpos : cb.fixups[i]!.1 = b.fixups[i]!.1 :=
    (ext.same i (by have := fs.count; omega)).1.trans (fs.old i hi).1
  rw [hpos]
  exact wf_inBounds hw hi

/-- **Relaxation is rigid across a fixed span**: every offset of the span, inside a field or
    not, moves by the amount its start moves. -/
theorem fixedSpan_rigid {b b' cb : CodeBuf} (offs : Array UInt32) (hw : CodeBufFixupsWf b)
    (fs : FixedSpan b b') (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb) {o : Nat}
    (hlo : b.bytes.size ≤ o) (hhi : o ≤ b'.bytes.size) :
    x64RemapOff cb offs o = x64RemapOff cb offs b.bytes.size + (o - b.bytes.size) := by
  have hS : x64SavedUpTo cb offs o = x64SavedUpTo cb offs b.bytes.size := by
    refine savedUpTo_congr cb offs (fun i hi => ?_)
    by_cases h1 : i < b.fixups.size
    · left
      have := fixedSpan_oldEnd hw fs ext h1
      exact ⟨this, by omega⟩
    · by_cases h2 : i < b'.fixups.size
      · right; right
        obtain ⟨_, _, hk⟩ := fixedSpan_final fs ext (Nat.le_of_not_lt h1) h2
        exact saved_zero_of_kind offs (by rw [hk]; decide) (by rw [hk]; decide)
      · right; left
        have h3 := ext.later i (Nat.le_of_not_lt h2) hi
        have h4 := x64FixupSpanStart_le cb.fixups[i]!
        omega
  have hself := x64SavedUpTo_le_self wf offs b.bytes.size
  unfold x64RemapOff
  rw [hS]
  omega

/-- **The bytes of a fixed span in the relaxed image.** A run of bytes of the final cursor
    `b'` that lies in the span and meets no field the span recorded sits verbatim at the
    start's remapped offset plus its distance from the start. -/
theorem fixedSpan_bytes {b b' cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32)
    (hw : CodeBufFixupsWf b) (fs : FixedSpan b b') (ext : X64Ext b' cb)
    (wf : X64RelaxFixupsWf cb) {off : Nat} {bs : List UInt8}
    (hlo : b.bytes.size ≤ off) (hs : X64BytesAt b'.bytes off bs)
    (hfree : ∀ k, b.fixups.size ≤ k → k < b'.fixups.size →
      b'.fixups[k]!.1.toNat + 4 ≤ off ∨ off + bs.length ≤ b'.fixups[k]!.1.toNat) :
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size + (off - b.bytes.size)) bs := by
  have hoff : off ≤ b'.bytes.size := by have := hs.1; omega
  rw [← fixedSpan_rigid offs hw fs ext wf hlo hoff]
  refine finalizeX64CodeBuf_pure_x64BytesAt wf (x64BytesAt_mono ext.bytes hs) (fun i hi => ?_)
  by_cases h1 : i < b.fixups.size
  · left
    have := fixedSpan_oldEnd hw fs ext h1
    omega
  · by_cases h2 : i < b'.fixups.size
    · obtain ⟨hp, _, hk⟩ := fixedSpan_final fs ext (Nat.le_of_not_lt h1) h2
      rw [spanStart_fixed hk, hp]
      exact hfree i (Nat.le_of_not_lt h1) h2
    · right
      have h3 := ext.later i (Nat.le_of_not_lt h2) hi
      have := hs.1
      omega

/-- **The field of a fixup a fixed span recorded**: in the relaxed image it holds the
    displacement from its end to the remapped offset its target id is bound to. -/
theorem fixedSpan_field {b b' cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32)
    (hw : CodeBufFixupsWf b) (fs : FixedSpan b b') (ext : X64Ext b' cb)
    (wf : X64RelaxFixupsWf cb) {k : Nat} {pos : Nat} {tid : UInt32}
    (hlo : b.fixups.size ≤ k) (hhi : k < b'.fixups.size)
    (hpos : b'.fixups[k]!.1.toNat = pos) (htg : b'.fixups[k]!.2.1 = tid)
    (htid : tid.toNat < offs.size) (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size + (pos - b.bytes.size))
      (CodeBuf.i32LEBytes (Int32.ofInt
        ((x64RemapOff cb offs offs[tid.toNat]!.toNat : Int) -
          ((x64RemapOff cb offs b.bytes.size + (pos + 4 - b.bytes.size) : Nat) : Int)))) := by
  obtain ⟨hp, ht, hk⟩ := fixedSpan_final fs ext hlo hhi
  obtain ⟨_, hge, hend⟩ := fs.new k hlo hhi
  rw [hpos] at hge hend
  have hkc : k < cb.fixups.size := by have := ext.count; omega
  have hcbsz := ext.bytes.1
  generalize hg : cb.fixups[k]! = g at hp ht hk
  obtain ⟨gp, gt, gk⟩ := g
  dsimp only at hp ht hk
  rw [htg] at ht
  subst ht
  subst hk
  have hgp : gp.toNat = pos := by rw [hp, hpos]
  have hstart : x64FixupSpanStart cb.fixups[k]! = pos := by
    rw [hg, spanStart_fixed rfl]
    exact hgp
  have h := finalizeX64CodeBuf_fixedRel32_x64BytesAt (pcTableTargetId := ptid)
    (opcBytes := []) wf hkc hg (by decide) (by decide) (by decide) (Nat.zero_le _)
    ((x64BytesAt_nil _ _).mpr (by
      show gp.toNat - 0 ≤ cb.bytes.size
      omega))
    (fun i hi => by
      show cb.fixups[i]!.1.toNat + 4 ≤ gp.toNat - 0 ∨ _
      rcases Nat.lt_trichotomy i k with hlt | heq | hgt
      · left
        have := wf.ordered_lt hlt hkc
        omega
      · right
        rw [heq, hstart]
        omega
      · right
        have := wf.ordered_lt hgt hi
        rw [hg] at this
        change gp.toNat + 4 ≤ _ at this
        omega)
    htid hbound
  have h2 := h.2
  change X64BytesAt _ (x64RemapOff cb offs gp.toNat)
    (CodeBuf.i32LEBytes (Int32.ofInt ((x64RemapOff cb offs offs[gt.toNat]!.toNat : Int) -
      (x64RemapOff cb offs (gp.toNat + 4) : Int)))) at h2
  rw [hgp, fixedSpan_rigid offs hw fs ext wf hge (by omega),
    fixedSpan_rigid offs hw fs ext wf (o := pos + 4) (by omega) hend] at h2
  exact h2

/-! ## A head, a fixed conditional branch, a tail -/

/-- **Bytes `hd`, then `emitJccFixup`, then bytes `tl`, in the relaxed image.** The head sits
    at the remapped offset of the cursor, the branch after it in its six-byte form with the
    remapped offset bound to `tid` as its target, the tail after the branch, and the end of
    the emission at the end of the tail. -/
theorem headJccTail_final (offs : Array UInt32) (ptid : UInt32) {b bH bT cb : CodeBuf}
    {cc : X64Cond} {tid : UInt32} {hd tl : List UInt8}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hH : bH.bytes = CodeBuf.pushBytes b.bytes hd) (hHf : bH.fixups = b.fixups)
    (hT : bT.bytes = CodeBuf.pushBytes (emitJccFixup bH cc tid).bytes tl)
    (hTf : bT.fixups = (emitJccFixup bH cc tid).fixups)
    (ext : X64Ext bT cb) (htid : tid.toNat < offs.size)
    (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size) hd ∧
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 cc
      (x64RemapOff cb offs b.bytes.size + hd.length)
      (x64RemapOff cb offs b.bytes.size + hd.length + 6)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) ∧
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size + hd.length + 6) tl ∧
    x64RemapOff cb offs bT.bytes.size =
      x64RemapOff cb offs b.bytes.size + hd.length + 6 + tl.length := by
  have h32 := wf.sizeLt
  have hcb := ext.bytes.1
  let op : UInt8 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
  have hszH : bH.bytes.size = b.bytes.size + hd.length := by rw [hH, CodeBuf.pushBytes_size]
  have hb1f : ((bH.emitU8 0x0F).emitU8 op).fixups = b.fixups := hHf
  have hb1 : ((bH.emitU8 0x0F).emitU8 op).bytes = CodeBuf.pushBytes bH.bytes [0x0F, op] := rfl
  have hsz1 : ((bH.emitU8 0x0F).emitU8 op).bytes.size = b.bytes.size + hd.length + 2 := by
    rw [hb1, CodeBuf.pushBytes_size, hszH]
    rfl
  have hJdef : emitJccFixup bH cc tid =
      ((bH.emitU8 0x0F).emitU8 op).emitRel32Fixup tid fixupKindRel32 := rfl
  have hszJ : (emitJccFixup bH cc tid).bytes.size = b.bytes.size + hd.length + 6 := by
    rw [hJdef, emitRel32Fixup_size, hsz1]
  have hszT : bT.bytes.size = b.bytes.size + hd.length + 6 + tl.length := by
    rw [hT, CodeBuf.pushBytes_size, hszJ]
  obtain ⟨hfsz, hlast, -⟩ :=
    rel32Fixup_fixups (b := b) (b1 := (bH.emitU8 0x0F).emitU8 op) tid fixupKindRel32 hb1f
  have fs : FixedSpan b bT :=
    (hJdef ▸ FixedSpan.rel32 tid hb1f (by omega) (by omega) :
      FixedSpan b (emitJccFixup bH cc tid)).trans (FixedSpan.of_pure hTf (by omega))
  have hnew : ∀ k, b.fixups.size ≤ k → k < bT.fixups.size →
      bT.fixups[k]!.1.toNat = b.bytes.size + hd.length + 2 ∧ bT.fixups[k]!.2.1 = tid := by
    intro k hlo hhi
    rw [hTf, hJdef] at hhi ⊢
    have hk : k = b.fixups.size := by omega
    subst hk
    rw [hlast]
    exact ⟨by
      show ((bH.emitU8 0x0F).emitU8 op).bytes.size.toUInt32.toNat = _
      rw [toUInt32_toNat_of_lt (by omega), hsz1], rfl⟩
  have pre1 : CodeBuf.IsPrefix ((bH.emitU8 0x0F).emitU8 op).bytes bT.bytes :=
    (CodeBuf.isPrefix_emitRel32Fixup _ tid fixupKindRel32).trans
      (by rw [hT, hJdef]; exact CodeBuf.isPrefix_pushBytes _ _)
  have preH : CodeBuf.IsPrefix bH.bytes bT.bytes :=
    (by rw [hb1]; exact CodeBuf.isPrefix_pushBytes _ _ :
      CodeBuf.IsPrefix bH.bytes ((bH.emitU8 0x0F).emitU8 op).bytes).trans pre1
  have hkfix : b.fixups.size < bT.fixups.size := by rw [hTf, hJdef, hfsz]; omega
  have hhead := fixedSpan_bytes offs ptid hw fs ext wf (Nat.le_refl _)
    (x64BytesAt_mono preH (by rw [hH]; exact CodeBuf.sliceAt_pushBytes b.bytes hd))
    (fun k hlo hhi => Or.inr (by rw [(hnew k hlo hhi).1]; omega))
  rw [Nat.sub_self, Nat.add_zero] at hhead
  have hopc := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size + hd.length)
    (bs := [0x0F, op]) (by omega)
    (x64BytesAt_mono pre1 (by
      rw [hb1, ← hszH]
      exact CodeBuf.sliceAt_pushBytes bH.bytes [0x0F, op]))
    (fun k hlo hhi => Or.inr (by
      rw [(hnew k hlo hhi).1]
      show b.bytes.size + hd.length + 2 ≤ _
      omega))
  rw [Nat.add_sub_cancel_left] at hopc
  have hfld := fixedSpan_field offs ptid hw fs ext wf (k := b.fixups.size)
    (pos := b.bytes.size + hd.length + 2) (tid := tid) (Nat.le_refl _) hkfix
    (hnew _ (Nat.le_refl _) hkfix).1 (hnew _ (Nat.le_refl _) hkfix).2 htid hbound
  have e1 : b.bytes.size + hd.length + 2 - b.bytes.size = hd.length + 2 := by omega
  have e2 : b.bytes.size + hd.length + 2 + 4 - b.bytes.size = hd.length + 6 := by omega
  rw [e1, e2] at hfld
  have htail := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size + hd.length + 6)
    (bs := tl) (by omega)
    (by rw [hT, ← hszJ]; exact CodeBuf.sliceAt_pushBytes _ tl)
    (fun k hlo hhi => Or.inl (by rw [(hnew k hlo hhi).1]; omega))
  have e3 : b.bytes.size + hd.length + 6 - b.bytes.size = hd.length + 6 := by omega
  rw [e3] at htail
  have hend := fixedSpan_rigid offs hw fs ext wf (o := bT.bytes.size) (by omega) (Nat.le_refl _)
  refine ⟨hhead, Or.inr ⟨rfl, ?_⟩, by rw [Nat.add_assoc]; exact htail, by rw [hend, hszT]; omega⟩
  have henc : ∀ dd, (jccRel32 cc dd).map byteToU8 = [0x0F, op] ++ CodeBuf.i32LEBytes dd :=
    fun dd => by
      rw [← le32i_map_byteToU8_eq]
      rfl
  rw [henc, x64BytesAt_append_iff]
  refine ⟨hopc, ?_⟩
  have e4 : x64RemapOff cb offs b.bytes.size + hd.length + [0x0F, op].length =
      x64RemapOff cb offs b.bytes.size + (hd.length + 2) := by
    show _ + 2 = _
    omega
  have e5 : x64RemapOff cb offs b.bytes.size + hd.length + 6 =
      x64RemapOff cb offs b.bytes.size + (hd.length + 6) := by omega
  rw [e4, e5]
  exact hfld

/-- A flag-setting instruction that writes no register, then a conditional branch on `cc`
    standing right after it: two steps to the branch's target when the flags make `cc` hold
    and to its fall-through otherwise, with every register as before. -/
theorem exec_flagJcc (prof : Profile) (base : Addr) (img : ByteArray) {s0 : State} {L R0 J : Nat}
    {cc : X64Cond} {taken : Bool} {fPred : Rflags → Prop}
    (hload : CodeBuf.LoadedX64 prof.feat s0 base img) (hrip : s0.cpu.rip = base.add R0)
    (hstep : ExecSteps prof 1 s0 (fun s' =>
      StateAtFlags s0 s' (s0.cpu.rip.add L) s0.cpu.gpr fPred))
    (hflag : ∀ f, fPred f → f.cond cc.code = taken)
    (hJ : X64RelaxedJccAt img cc (R0 + L) (R0 + L + 6) J)
    (hcan : taken = true → J < img.size) (hfall : R0 + L + 6 < 2 ^ 31) (hJlt : J < 2 ^ 31) :
    ExecSteps prof (1 + 1) s0 (fun s2 =>
      StateAt s0 s2 (if taken then base.add J else base.add (R0 + L + 6)) s0.cpu.gpr) := by
  refine ExecSteps.trans hstep (fun s1 h1 => ?_)
  obtain ⟨hst1, hfl1⟩ := h1
  have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
  have hrip1 : s1.cpu.rip = base.add (R0 + L) := by rw [hst1.rip_eq, hrip, addr_add_add]
  have hc : ({ s1.cpu.rflags with rf := false } : Rflags).cond cc.code = taken := by
    rw [rflags_cond_rf_false]
    exact hflag _ hfl1
  refine (jcc_either_rel8_or_rel32_spec prof s1 base img cc _ _ J hload1 hrip1 hst1.tf_false
    (fun h => (hload1 J (hcan (hc.symm.trans h))).1) hfall hJlt hJ).mono (fun s2 h2 => ?_)
  have h2' : StateAt s1 s2
      (if ({ s1.cpu.rflags with rf := false } : Rflags).cond cc.code then base.add J
       else base.add (R0 + L + 6)) s1.cpu.gpr := h2
  rw [hc] at h2'
  have h := hst1.trans h2'
  rw [hst1.gprs_eq] at h
  exact h

/-! ## Trapping slots -/

/-- What holds at the first byte of the fault stub a trapping slot branches to. The host
    stands at image offset `off`. The guest registers are those of the halting state `vm`: a
    trapping slot writes none before it branches. The meter is the halting meter less the
    `refund` units of block debit the stub's descriptor returns. -/
structure FaultStubEntry (feat : Features) (base : Addr) (img : ByteArray) (off refund : Nat)
    (vm : VmState) (s : ZellicX86.State) : Prop where
  host  : X64At feat base img off s
  regs  : X64SimRel vm s
  meter : s.cpu.gpr.get x64Cu = vm.cu.toBitVec - BitVec.ofNat 64 refund

/-- One guest step from `st` halts with `code` in state `vm'`, matched by at least one host
    step from `ms` to the first byte of the fault stub at image offset `off'`, with `refund`
    units of the block debit outstanding. The host steps stay inside the hot footprint and
    write no memory. -/
def TrapStep (a : X64Arch) (base : Addr) (img : ByteArray) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState) (code : ExitCode)
    (vm' : VmState) (refund off' : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat),
    stepPackedIr ir sys st = .halt code vm' ∧ StepN a.machine (k + 1) ms mt ∧
    FaultStubEntry a.profile.feat base img off' refund vm' mt.1 ∧
    X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1

/-- A host state reached from a block-interior boundary with every register as before is a
    `FaultStubEntry` for the halting state of the slot. -/
theorem faultStubEntry_of_stateAt {feat : Features} {base : Addr} {img : ByteArray} {j n : Nat}
    {st : PackedIrState} {s t : ZellicX86.State} {fk : UInt8}
    (hrel : X64Boundary s st (n + 1)) (hload : CodeBuf.LoadedX64 feat s base img)
    (h : StateAt s t (base.add j) s.cpu.gpr) :
    FaultStubEntry feat base img j n { st.vm with cu := st.vm.cu - 1, faultKind := fk } t ∧
    X64Frame feat defaultZoneMap hotMask 0 s t := by
  refine ⟨⟨⟨h.rip_eq, loadedX64_of_same_mem_pkru hload (by rw [h.proc_eq]) h.pkru_eq⟩,
    x64SimRel_of_regs ⟨h.tf_false, hrel.1.2.1, fun i => by rw [h.gprs_eq]; exact hrel.1.2.2 i⟩
      rfl, ?_⟩, ?_⟩
  · rw [h.gprs_eq, hrel.2]
    exact cu_refund_step st.vm.cu n
  · exact (x64Frame_of_stateAt_mask (m := flagsBit) h (fun _ _ => rfl) (by decide)).weaken
      (by decide) (by decide)

theorem u64_beq_zero (y : UInt64) : (y.toBitVec == 0#64) = (y == 0) := by
  by_cases h : y = 0
  · subst h
    rfl
  · have hb : y.toBitVec ≠ 0#64 := fun hb => h (UInt64.eq_of_toBitVec_eq hb)
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hb]

theorem udiv64_bv (x y : UInt64) :
    (x / y).toBitVec = BitVec.ofNat 64 (x.toBitVec.toNat / y.toBitVec.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have h1 : (x / y).toBitVec.toNat = x.toBitVec.toNat / y.toBitVec.toNat := UInt64.toNat_div x y
  rw [h1]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt)).symm

theorem umod64_bv (x y : UInt64) :
    (x % y).toBitVec = BitVec.ofNat 64 (x.toBitVec.toNat % y.toBitVec.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have h1 : (x % y).toBitVec.toNat = x.toBitVec.toNat % y.toBitVec.toNat := UInt64.toNat_mod x y
  rw [h1]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.toBitVec.isLt)).symm

/-! ## 64-bit `div` and `mod` by a register -/

theorem mask_dst02f_hot (d : Fin 10) :
    (((FrameSpec.regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 |||
        flagsBit) &&& hotMask) ==
      (FrameSpec.regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 |||
        flagsBit)) = true := by
  revert d; decide

theorem mask_dst02f_cu (d : Fin 10) :
    (((FrameSpec.regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 |||
        flagsBit) &&& FrameSpec.regBit x64Cu.val) == 0) = true := by
  revert d; decide

theorem emitDiv64_bytes (b : CodeBuf) (src : X64Reg) :
    (emitDiv64 b src).bytes = CodeBuf.pushBytes b.bytes ((div64 src).map byteToU8) := rfl

/-- The guest result of an unsigned 64-bit division or remainder by a register. -/
theorem evalUdiv64 (ver : Version) {aop : AluOp} (hdm : aop = .div ∨ aop = .mod) (x y : UInt64) :
    evalAlu64 ver aop false x y =
      if y == 0 then none else some (if aop == .div then x / y else x % y) := by
  rcases hdm with rfl | rfl <;> rfl

theorem guest_alu64Reg_trap {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst src : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop dst src)
    (hv : evalAlu64 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = none) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1,
                   faultKind := divFaultKind64 aop (st.vm.getReg dst) (st.vm.getReg src) } := by
  have hv' : evalAlu64 ir.version aop false
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = none := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv']
  rfl

/-- For a trapping 64-bit register operation `emitX64Op` allocates the divide-by-zero stub
    and then the overflow stub from the incoming tasks and hands their ids to the ALU
    emitter. -/
theorem emitX64Op_alu64Reg_trap {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {aop : AluOp} {dst src : Sbpf.Reg} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} (ht : ¬ NoTrap aop) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Reg aop dst src) bmax cuB w0 w1 slow redirect).cb =
      emitX64Alu64RegToBuf b aop dst src (tk.targetOffs.size + tk.targets.skip).toUInt32
        ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32 w0 w1 := by
  cases aop <;> first | exact absurd trivial ht | rfl

/-- The two descriptors and stub tasks that emission appends: the first is the
    divide-by-zero stub's, with the slot's pc, the block debit left after the slot, the
    exit code, and fault kind 4 in the high nibble of `auxInfo`. -/
theorem emitX64Op_alu64Reg_trap_tasks {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {aop : AluOp} {dst src : Sbpf.Reg} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} (ht : ¬ NoTrap aop) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Reg aop dst src) bmax cuB w0 w1 slow
        redirect).faultDescs =
      (tk.faultDescs.push
        { haltPc := pc.toUInt32, cuRefund := (bmax - min bmax (cuB + 1)).toUInt16,
          exitCode := ExitCode.divByZeroOrOverflow.toUInt32.toUInt8, auxInfo := 0x40 }).push
        { haltPc := pc.toUInt32, cuRefund := (bmax - min bmax (cuB + 1)).toUInt16,
          exitCode := ExitCode.divByZeroOrOverflow.toUInt32.toUInt8, auxInfo := 0x50 } ∧
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Reg aop dst src) bmax cuB w0 w1 slow
        redirect).faultStubs =
      (tk.faultStubs.push
        { targetId := (tk.targetOffs.size + tk.targets.skip).toUInt32,
          faultIdx := tk.faultDescs.size.toUInt32,
          refundHigh := (bmax - min bmax (cuB + 1) - (bmax - min bmax (cuB + 1)) % 65536).toUInt32 }).push
        { targetId := ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32,
          faultIdx := (tk.faultDescs.push
            { haltPc := pc.toUInt32, cuRefund := (bmax - min bmax (cuB + 1)).toUInt16,
              exitCode := ExitCode.divByZeroOrOverflow.toUInt32.toUInt8,
              auxInfo := 0x40 }).size.toUInt32,
          refundHigh := (bmax - min bmax (cuB + 1) - (bmax - min bmax (cuB + 1)) % 65536).toUInt32 } := by
  cases aop <;> first | exact absurd trivial ht | exact ⟨rfl, rfl⟩

theorem alu64RegToBuf_udiv (b : CodeBuf) {aop : AluOp} (hdm : aop = .div ∨ aop = .mod)
    (d s : Fin 10) (zero ovf : UInt32) (w1 : Bool) :
    emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 zero ovf false w1 =
      emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr
        (emitJccFixup (emitTest64rr b (hostReg s) (hostReg s)) .e zero) rax (hostReg d))
        .xor rdx rdx) (hostReg s)) (hostReg d) (if aop == .div then rax else rdx) := by
  have hdm' : ¬ 10 ≤ d.val % 256 := by omega
  have hsm : s.val % 256 < 10 := by omega
  have hsm' : ¬ 10 ≤ s.val % 256 := by omega
  rcases hdm with rfl | rfl <;>
    simp [emitX64Alu64RegToBuf, emitX64Alu64Reg, resolveGuestSrc, reloadWindows,
      hostRegOf_fin10, hdm', hsm, hsm']

/-- The placement of the unsigned 64-bit register division in the relaxed image. -/
theorem udiv64_layout (offs : Array UInt32) (ptid : UInt32) {b cb : CodeBuf} {zero : UInt32}
    (S D R : X64Reg) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr
      (emitJccFixup (emitTest64rr b S S) .e zero) rax D) .xor rdx rdx) S) D R) cb)
    (htid : zero.toNat < offs.size) (hbound : offs[zero.toNat]!.toNat ≤ cb.bytes.size) :
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      ((test64rr S S).map byteToU8) ∧
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 .e
      (x64RemapOff cb offs b.bytes.size + 3) (x64RemapOff cb offs b.bytes.size + 3 + 6)
      (x64RemapOff cb offs offs[zero.toNat]!.toNat) ∧
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size + 3 + 6)
      ((mov64rr rax D).map byteToU8 ++ (alu32rr .xor rdx rdx).map byteToU8 ++
        (div64 S).map byteToU8 ++ (mov64rr D R).map byteToU8) ∧
    x64RemapOff cb offs (emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr
      (emitJccFixup (emitTest64rr b S S) .e zero) rax D) .xor rdx rdx) S) D R).bytes.size =
      x64RemapOff cb offs b.bytes.size + 3 + 6 + 11 :=
  headJccTail_final offs ptid (cc := X64Cond.e) (tid := zero) (bH := emitTest64rr b S S)
    hw wf (emitTest64rr_bytes b S S) rfl
    (by simp only [emitMov64rr_bytes, emitAlu32rr_bytes, emitDiv64_bytes,
          CodeBuf.pushBytes_append])
    rfl ext htid hbound

/-- The first two host steps of the unsigned 64-bit register division: `test s, s` and the
    branch to the divide-by-zero stub, taken exactly when guest `s` is zero. -/
theorem udiv64_head (a : X64Arch) (base : Addr) (img : ByteArray) {R0 J n : Nat}
    {st : PackedIrState} {s0 : ZellicX86.State} (s : Fin 10)
    (hrel : X64Boundary s0 st (n + 1)) (hat : X64At a.profile.feat base img R0 s0)
    (hT : X64BytesAt img R0 ((test64rr (hostReg s) (hostReg s)).map byteToU8))
    (hJ : X64RelaxedJccAt img .e (R0 + 3) (R0 + 3 + 6) J)
    (hcan : st.vm.getReg s.val.toUInt8 = 0 → J < img.size)
    (hfall : R0 + 3 + 6 < 2 ^ 31) (hJlt : J < 2 ^ 31) :
    ExecSteps a.profile (1 + 1) s0 (fun s2 =>
      StateAt s0 s2
        (if st.vm.getReg s.val.toUInt8 == 0 then base.add J else base.add (R0 + 3 + 6))
        s0.cpu.gpr) :=
  exec_flagJcc a.profile base img (L := 3) (cc := X64Cond.e)
    (taken := st.vm.getReg s.val.toUInt8 == 0) hat.2 hat.1
    (step_test64rr a.profile s0 (hostReg s) (hostReg s) hrel.1.1
      (by rw [hat.1]; exact zellic_bytesAt_of_x64BytesAt_enc hat.2 hT))
    (fun f hf => by
      obtain ⟨af, rfl⟩ := hf
      rw [show X64Cond.e.code = 4 from rfl, rflags_cond_e_test, BitVec.and_self, hrel.1.2.2 s]
      exact u64_beq_zero _)
    hJ (fun h => hcan (beq_iff_eq.mp h)) hfall hJlt

/-- **64-bit `div`/`mod` by a nonzero register**: `test s, s; je zero; mov rax, d;
    xor edx, edx; div s; mov d, rax` (`rdx` for `mod`), with no window reload after it. The
    branch to the fault stub is not taken. `rax` and `rdx` are clobbered, inside the hot
    footprint. -/
theorem sim_alu64Reg_udiv (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {d s : Fin 10} {zero ovf : UInt32} {w1 : Bool}
    (hdm : aop = .div ∨ aop = .mod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hnz : st.vm.getReg s.val.toUInt8 ≠ 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 zero ovf false w1) cb)
    (htid : zero.toNat < offs.size) (hbound : offs[zero.toNat]!.toNat ≤ cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n
      (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 zero ovf false w1).bytes.size) := by
  rw [alu64RegToBuf_udiv b hdm d s zero ovf w1] at ext ⊢
  obtain ⟨hT, hJ, hTl, hEnd⟩ :=
    udiv64_layout offs ptid (hostReg s) (hostReg d) _ hw wf ext htid hbound
  have hfit : x64RemapOff cb offs b.bytes.size + 3 + 6 + 11 ≤ cb.bytes.size := by
    rw [← hEnd]
    exact Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1
  rw [hEnd]
  have hguest : ∃ v, stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)) ∧
      ((if aop == AluOp.div then rax else rdx) = rax ∧
          v = st.vm.getReg d.val.toUInt8 / st.vm.getReg s.val.toUInt8 ∨
       (if aop == AluOp.div then rax else rdx) = rdx ∧
          v = st.vm.getReg d.val.toUInt8 % st.vm.getReg s.val.toUInt8) := by
    have hev := evalUdiv64 ir.version hdm (st.vm.getReg d.val.toUInt8)
      (st.vm.getReg s.val.toUInt8)
    rw [beq_eq_false_iff_ne.mpr hnz] at hev
    refine ⟨_, stepPackedIr_alu64Reg hcu hpc hcold hop hev, ?_⟩
    rcases hdm with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨v, hg, hRv⟩ := hguest
  generalize (if aop == AluOp.div then rax else rdx) = R at hTl hRv
  have hread : ∀ r : Fin 10,
      ms.1.cpu.gpr.get (hostReg r) = (st.vm.getReg r.val.toUInt8).toBitVec := hrel.1.2.2
  have hload0 := hat.2
  have hJlt : x64RemapOff cb offs offs[zero.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  have h2 := udiv64_head a base _ s hrel hat hT hJ (fun h => absurd h hnz) (by omega) hJlt
  rw [beq_eq_false_iff_ne.mpr hnz] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  rw [x64BytesAt_append_iff, x64BytesAt_append_iff, x64BytesAt_append_iff] at hTl
  obtain ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := hTl
  have exec : ExecSteps a.profile (1 + 1 + (1 + (1 + (1 + 1)))) ms.1 (fun t =>
      X64Frame a.profile.feat defaultZoneMap
        (regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) 0 ms.1 t ∧
      t.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size + 3 + 6 + 11) ∧
      CodeBuf.LoadedX64 a.profile.feat t base (finalizeX64CodeBuf cb offs ptid).1 ∧
      t.cpu.gpr.get (hostReg d) = v.toBitVec) := by
    refine ExecSteps.trans h2 (fun s2 hst2 => ?_)
    have hload2 := loadedX64_of_same_mem_pkru hload0 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hc3 : BytesAt a.profile.feat s2 s2.cpu.rip (mov64rr rax (hostReg d)) := by
      rw [hst2.rip_eq]
      exact zellic_bytesAt_of_x64BytesAt_enc hload2 hs1
    refine ExecSteps.trans (step_mov64rr a.profile s2 rax (hostReg d) hst2.tf_false hc3)
      (fun s3 hst3 => ?_)
    have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
    have hg3 : s3.cpu.gpr = ms.1.cpu.gpr.set rax (ms.1.cpu.gpr.get (hostReg d)) := by
      rw [hst3.gprs_eq, hst2.gprs_eq]
    have hc4 : BytesAt a.profile.feat s3 s3.cpu.rip (alu32rr .xor rdx rdx) := by
      rw [hst3.rip_eq, hst2.rip_eq, addr_add_add]
      exact zellic_bytesAt_of_x64BytesAt_enc hload3 hs2
    refine ExecSteps.trans
      (step_alu32rr a.profile s3 .xor (by decide) rdx rdx hst3.tf_false hc4) (fun s4 hst4 => ?_)
    have hload4 := loadedX64_of_same_mem_pkru hload3 (by rw [hst4.proc_eq]) hst4.pkru_eq
    have hrdx4 : s4.cpu.gpr.get rdx = 0 := by
      rw [hst4.gprs_eq, gprs_get_set_self]
      show ((s3.cpu.gpr.get rdx).setWidth 32 ^^^ (s3.cpu.gpr.get rdx).setWidth 32).setWidth 64 = 0
      rw [BitVec.xor_self]
      rfl
    have hS4 : s4.cpu.gpr.get (hostReg s) = (st.vm.getReg s.val.toUInt8).toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rdx s).symm, hg3,
        gprs_get_set_ne _ (hostReg_ne_rax s).symm, hread s]
    have hA4 : s4.cpu.gpr.get rax = (st.vm.getReg d.val.toUInt8).toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rax), hg3, gprs_get_set_self,
        hread d]
    have hc5 : BytesAt a.profile.feat s4 s4.cpu.rip (div64 (hostReg s)) := by
      rw [hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, addr_add_add, addr_add_add]
      exact zellic_bytesAt_of_x64BytesAt_enc hload4 hs3
    refine ExecSteps.trans (step_div64 a.profile s4 (hostReg s) hst4.tf_false hrdx4
      (by rw [hS4]; exact fun h => hnz (UInt64.eq_of_toBitVec_eq h)) hc5) (fun s5 hst5 => ?_)
    have hst5' : StateAt s4 s5 (s4.cpu.rip.add 3)
        ((s4.cpu.gpr.set rax (BitVec.ofNat 64
            ((s4.cpu.gpr.get rax).toNat / (s4.cpu.gpr.get (hostReg s)).toNat))).set rdx
          (BitVec.ofNat 64
            ((s4.cpu.gpr.get rax).toNat % (s4.cpu.gpr.get (hostReg s)).toNat))) := hst5
    have hload5 := loadedX64_of_same_mem_pkru hload4 (by rw [hst5'.proc_eq]) hst5'.pkru_eq
    have hc6 : BytesAt a.profile.feat s5 s5.cpu.rip (mov64rr (hostReg d) R) := by
      rw [hst5'.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, addr_add_add, addr_add_add,
        addr_add_add]
      exact zellic_bytesAt_of_x64BytesAt_enc hload5 hs4
    refine (step_mov64rr a.profile s5 (hostReg d) R hst5'.tf_false hc6).mono (fun s6 hst6 => ?_)
    have hall := (((hst2.trans hst3).trans hst4).trans hst5').trans hst6
    have hfr : X64Frame a.profile.feat defaultZoneMap
        (regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) 0 ms.1 s6 := by
      have hg : ∀ r : X64Reg,
          (((regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) &&&
            regBit r.val) == 0) = true → s6.cpu.gpr.get r = ms.1.cpu.gpr.get r := by
        intro r hclear
        have hneDst : hostReg d ≠ r := fun h => by
          subst h; rw [mask_dst02f_self d] at hclear; cases hclear
        have hneRax : rax ≠ r := fun h => by
          subst h; rw [mask_dst02f_rax d] at hclear; cases hclear
        have hneRdx : rdx ≠ r := fun h => by
          subst h; rw [mask_dst02f_rdx d] at hclear; cases hclear
        rw [hst6.gprs_eq, gprs_get_set_ne _ hneDst, hst5'.gprs_eq, gprs_get_set_ne _ hneRdx,
          gprs_get_set_ne _ hneRax, hst4.gprs_eq, gprs_get_set_ne _ hneRdx, hg3,
          gprs_get_set_ne _ hneRax]
      exact x64Frame_of_stateAt_mask hall
        (fun r hr => (congrArg (fun g => g.get r) hall.gprs_eq).symm.trans (hg r hr))
        ((by decide : ∀ d' : Fin 10,
          (((regBit (hostReg d').val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) &&&
            flagsBit) == 0) = false) d)
    refine ⟨hfr, ?_, loadedX64_of_same_mem_pkru hload5 (by rw [hst6.proc_eq]) hst6.pkru_eq, ?_⟩
    · rw [hst6.rip_eq, hst5'.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, addr_add_add,
        addr_add_add, addr_add_add, addr_add_add]
      rfl
    · rw [hst6.gprs_eq, gprs_get_set_self, hst5'.gprs_eq]
      rcases hRv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [gprs_get_set_ne _ (by decide : rdx ≠ rax), gprs_get_set_self, hA4, hS4]
        exact (udiv64_bv _ _).symm
      · rw [gprs_get_set_self, hA4, hS4]
        exact (umod64_bv _ _).symm
  obtain ⟨mt, hstep, hf, hripE, hloadE, hdst⟩ := a.of_execSteps exec ms.2
  have hsim : X64SimRel (st.vm.setReg d.val.toUInt8 v) mt.1 :=
    x64SimRel_update_of_frame hrel.1 hf
      (by
        have h := hostReg_mask_disj_other d (FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) (by decide)
        simpa [UInt32.or_assoc] using h) hdst
  refine ⟨_, mt, _, hg, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl,
    hstep, boundary_wrote hrel hsim (hf.gpr x64Cu (mask_dst02f_cu d)), ⟨hripE, hloadE⟩,
    quietFrame hf (mask_dst02f_hot d), rfl, rfl, ?_⟩
  exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _ (fun h => fin10_ne10 d (by rw [← h]; rfl))

/-- **64-bit `div`/`mod` by a register holding zero**: `test s, s; je zero` reaches the first
    byte of the divide-by-zero stub in two steps with every register as before, and the guest
    halts with `FAULT_DIV_BY_ZERO`. -/
theorem trap_alu64Reg_udiv (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {d s : Fin 10} {zero ovf : UInt32} {w1 : Bool}
    (hdm : aop = .div ∨ aop = .mod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hz : st.vm.getReg s.val.toUInt8 = 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 zero ovf false w1) cb)
    (htid : zero.toNat < offs.size) (hbound : offs[zero.toNat]!.toNat ≤ cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[zero.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
      (x64RemapOff cb offs offs[zero.toNat]!.toNat) := by
  rw [alu64RegToBuf_udiv b hdm d s zero ovf w1] at ext
  obtain ⟨hT, hJ, -, hEnd⟩ :=
    udiv64_layout offs ptid (hostReg s) (hostReg d) _ hw wf ext htid hbound
  have hfit : x64RemapOff cb offs b.bytes.size + 3 + 6 + 11 ≤ cb.bytes.size := by
    rw [← hEnd]
    exact Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1
  have hguest : stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } := by
    have hev := evalUdiv64 ir.version hdm (st.vm.getReg d.val.toUInt8)
      (st.vm.getReg s.val.toUInt8)
    rw [hz] at hev
    rcases hdm with rfl | rfl <;>
      exact guest_alu64Reg_trap hcu hpc hcold hop (by rw [hz]; exact hev)
  have hJlt : x64RemapOff cb offs offs[zero.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  have h2 := udiv64_head a base _ s hrel hat hT hJ (fun _ => hj) (by omega) hJlt
  rw [hz] at h2
  simp only [beq_self_eq_true, ↓reduceIte] at h2
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps h2 ms.2
  obtain ⟨hentry, hfr⟩ := faultStubEntry_of_stateAt (fk := FAULT_DIV_BY_ZERO) hrel hat.2 hst
  exact ⟨mt, 1, hguest, hstep, hentry, hfr⟩

/-- For a trapping register operation `emitX64SliceBody` emits what `emitX64Op` emits. -/
theorem sliceOp_alu64Reg_trap {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} {aop : AluOp} {dst src : Sbpf.Reg} (hlt : pc < env.endPc)
    (ht : ¬ NoTrap aop) (hop : ir.getSlot pc = .alu64Reg aop dst src) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (.alu64Reg aop dst src) env.blockMaxCu cuCur
        env.win0Spilled env.win1Spilled env.forceSlowWin none := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact absurd trivial ht | rfl

theorem udiv_trap {aop : AluOp} (hdm : aop = .div ∨ aop = .mod) : ¬ NoTrap aop := by
  rcases hdm with rfl | rfl <;> exact fun h => h

/-- **64-bit `div`/`mod` by a nonzero register at the bytes `emitX64Op` emits for it**, for
    any block debit, consumed-debit count, slow-window mode and redirect, when window 0 is not
    spilled. The divide-by-zero stub is the first target id `emitX64Op` allocates. -/
theorem sim_emitX64Op_alu64Reg_udiv (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d s : Fin 10} (hdm : aop = .div ∨ aop = .mod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hnz : st.vm.getReg s.val.toUInt8 ≠ 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB false w1
      slow redirect).cb cb)
    (htid : (tk.targetOffs.size + tk.targets.skip).toUInt32.toNat < offs.size)
    (hbound : offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        false w1 slow redirect).cb.bytes.size) := by
  rw [hop, emitX64Op_alu64Reg_trap (udiv_trap hdm)] at ext ⊢
  exact sim_alu64Reg_udiv a base hdm hcu hpc hcold hop hnz hrel hw wf ext htid hbound hsize hat

/-- **64-bit `div`/`mod` by a register holding zero at the bytes `emitX64Op` emits for it.**
    The host reaches the first byte of the stub `emitX64Op` allocated first; its descriptor is
    the first of `emitX64Op_alu64Reg_trap_tasks`. -/
theorem trap_emitX64Op_alu64Reg_udiv (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d s : Fin 10} (hdm : aop = .div ∨ aop = .mod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hz : st.vm.getReg s.val.toUInt8 = 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB false w1
      slow redirect).cb cb)
    (htid : (tk.targetOffs.size + tk.targets.skip).toUInt32.toNat < offs.size)
    (hbound : offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
      (x64RemapOff cb offs
        offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat) := by
  rw [hop, emitX64Op_alu64Reg_trap (udiv_trap hdm)] at ext
  exact trap_alu64Reg_udiv a base hdm hcu hpc hcold hop hz hrel hw wf ext htid hbound hsize hj hat

/-! ## The conditional exit with a refund -/

theorem byteToU8_ofNat (u : UInt8) : byteToU8 (BitVec.ofNat 8 u.toNat) = u := by
  unfold byteToU8
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 u.toNat).toNat = u.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt u.toBitVec.isLt

theorem bytesAt_cast {img : ByteArray} {o o' : Nat} {bs : List UInt8} (h : X64BytesAt img o bs)
    (e : o = o') : X64BytesAt img o' bs := e ▸ h

theorem alu64ri32_len_le (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (alu64ri32 op dst imm).length ≤ 7 := by
  unfold alu64ri32
  split <;> simp [le32i, le32]

/-- With a non-zero refund and a target that is not a short back edge,
    `emitBranchWithOptionalRefund` records what `jcc !cc rel8; add r15, refund; jmp rel32`
    records and holds its bytes with the `rel8` byte patched to the distance past the jump. -/
theorem branchRefund_far (c : CodeBuf) (cc : X64Cond) (tid target : UInt32) {refund : Nat}
    (hne : (refund == 0) = false)
    (hfar : shortBackEdge target (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes.size = false) :
    (emitBranchWithOptionalRefund c (some cc) tid refund target).fixups =
      (emitJmpFixup (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)) tid).fixups ∧
    (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes =
      (emitJmpFixup (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
        (Int32.ofInt refund)) tid).bytes.set! (c.bytes.size + 1)
        (Int8.ofInt (((emitJmpFixup (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
          (Int32.ofInt refund)) tid).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int))).toUInt8 := by
  unfold emitBranchWithOptionalRefund
  simp only [hne, hfar, Bool.false_eq_true, ↓reduceIte]
  constructor <;> first | rfl | trivial

/-- **The refunded conditional exit in the relaxed image.** `c` is the cursor after the
    slot's compare, emitted from the well-formed cursor `b` without recording a fixup. The
    compare's bytes sit at the remapped offset of `b`; then the two-byte skip on the inverted
    condition, whose patched displacement lands on the end of the emission; then the refund;
    then the five-byte jump to the remapped offset bound to `tid`. -/
theorem refundExit_final (offs : Array UInt32) (ptid : UInt32) {b c cb : CodeBuf} {cc : X64Cond}
    {tid target : UInt32} {refund : Nat} (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hcf : c.fixups = b.fixups) (hcle : b.bytes.size ≤ c.bytes.size)
    (hne : (refund == 0) = false)
    (hfar : shortBackEdge target (emitAlu64ri32 (emitJccRel8 c (invertCond cc) 0) .add x64Cu
      (Int32.ofInt refund)).bytes.size = false)
    (ext : X64Ext (emitBranchWithOptionalRefund c (some cc) tid refund target) cb)
    (htid : tid.toNat < offs.size) (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    EmittedAt b c (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size) ∧
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 (invertCond cc)
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size))
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2)
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5) ∧
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2)
      ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) ∧
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length)
      (x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) ∧
    x64RemapOff cb offs (emitBranchWithOptionalRefund c (some cc) tid refund target).bytes.size =
      x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
        (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5 := by
  have h32 := wf.sizeLt
  have hcb := ext.bytes.1
  have hLa := alu64ri32_len_le .add x64Cu (Int32.ofInt refund)
  obtain ⟨hfP, hbP⟩ := branchRefund_far c cc tid target hne hfar
  generalize emitBranchWithOptionalRefund c (some cc) tid refund target = cP at ext hfP hbP hcb ⊢
  have hb1 : (emitJccRel8 c (invertCond cc) 0).bytes =
      CodeBuf.pushBytes c.bytes ((jccRel8 (invertCond cc) 0).map byteToU8) :=
    emitJccRel8_bytes _ _ _
  have hf1 : (emitJccRel8 c (invertCond cc) 0).fixups = c.fixups := rfl
  generalize emitJccRel8 c (invertCond cc) 0 = c1 at hfP hbP hb1 hf1
  have hb2 : (emitAlu64ri32 c1 .add x64Cu (Int32.ofInt refund)).bytes =
      CodeBuf.pushBytes c1.bytes ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) :=
    emitAlu64ri32_bytes _ _ _ _
  have hf2 : (emitAlu64ri32 c1 .add x64Cu (Int32.ofInt refund)).fixups = c1.fixups := rfl
  generalize emitAlu64ri32 c1 .add x64Cu (Int32.ofInt refund) = c2 at hfP hbP hb2 hf2
  have h3def : emitJmpFixup c2 tid = (c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32 := rfl
  rw [h3def] at hfP hbP
  have hs1 : c1.bytes.size = c.bytes.size + 2 := by
    rw [hb1, CodeBuf.pushBytes_size]
    rfl
  have hs2 : c2.bytes.size =
      c1.bytes.size + (alu64ri32 .add x64Cu (Int32.ofInt refund)).length := by
    rw [hb2, CodeBuf.pushBytes_size, List.length_map]
  have hbE : (c2.emitU8 0xE9).bytes = CodeBuf.pushBytes c2.bytes [0xE9] := rfl
  have hsE : (c2.emitU8 0xE9).bytes.size = c2.bytes.size + 1 := ByteArray.size_push
  have hs3 : ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.size =
      c2.bytes.size + 5 := by rw [emitRel32Fixup_size, hsE]
  have hsP : cP.bytes.size = c2.bytes.size + 5 := by
    rw [hbP, CodeBuf.byteArray_size_set!, hs3]
  have hfE : (c2.emitU8 0xE9).fixups = b.fixups := by
    show c2.fixups = _
    rw [hf2, hf1, hcf]
  obtain ⟨hfsz, hlast, -⟩ :=
    rel32Fixup_fixups (b := b) (b1 := c2.emitU8 0xE9) tid fixupKindRel32 hfE
  have fs3 : FixedSpan b ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32) :=
    FixedSpan.rel32 tid hfE (by omega) (by omega)
  have fs : FixedSpan b cP :=
    ⟨by omega, by rw [hfP]; exact fs3.count, fun i hi => by rw [hfP]; exact fs3.old i hi,
      fun k hlo hhi => by
        rw [hfP] at hhi ⊢
        rw [hsP, ← hs3]
        exact fs3.new k hlo hhi⟩
  have hnew : ∀ k, b.fixups.size ≤ k → k < cP.fixups.size →
      cP.fixups[k]!.1.toNat = c2.bytes.size + 1 ∧ cP.fixups[k]!.2.1 = tid := by
    intro k hlo hhi
    rw [hfP] at hhi ⊢
    have hk : k = b.fixups.size := by omega
    subst hk
    rw [hlast]
    exact ⟨by
      show (c2.emitU8 0xE9).bytes.size.toUInt32.toNat = _
      rw [toUInt32_toNat_of_lt (by omega), hsE], rfl⟩
  have hkfix : b.fixups.size < cP.fixups.size := by rw [hfP, hfsz]; omega
  have pre0 : CodeBuf.IsPrefix c.bytes c1.bytes := by
    rw [hb1]; exact CodeBuf.isPrefix_pushBytes _ _
  have pre1 : CodeBuf.IsPrefix c1.bytes c2.bytes := by
    rw [hb2]; exact CodeBuf.isPrefix_pushBytes _ _
  have preE : CodeBuf.IsPrefix (c2.emitU8 0xE9).bytes
      ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes :=
    CodeBuf.isPrefix_emitRel32Fixup _ tid fixupKindRel32
  have pre2 : CodeBuf.IsPrefix c2.bytes
      ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes :=
    (CodeBuf.isPrefix_emitU8 c2 0xE9).trans preE
  have hget : ∀ i, i ≠ c.bytes.size + 1 → cP.bytes.get! i =
      ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.get! i := fun i hi => by
    rw [hbP]
    exact Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_ne _ _ _ _ (Ne.symm hi)
  have hmov : ∀ (off : Nat) (bs : List UInt8),
      X64BytesAt ((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes off bs →
      (off + bs.length ≤ c.bytes.size + 1 ∨ c.bytes.size + 2 ≤ off) →
      X64BytesAt cP.bytes off bs := fun off bs h hav =>
    ⟨by rw [hsP, ← hs3]; exact h.1, fun i hi => by
      rw [hget _ (by omega)]
      exact h.2 i hi⟩
  -- the compare
  have hemC : EmittedAt b c (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) := by
    let len := c.bytes.size - b.bytes.size
    let bs : List UInt8 := (List.range len).map (fun i => c.bytes.get! (b.bytes.size + i))
    have hlen : bs.length = len := by simp [bs]
    have hsC : X64BytesAt cP.bytes b.bytes.size bs := by
      refine ⟨by rw [hlen]; omega, fun i hi => ?_⟩
      have hi' : i < len := by rw [← hlen]; exact hi
      rw [hget _ (by omega), pre2.2 _ (by omega), pre1.2 _ (by omega), pre0.2 _ (by omega)]
      simp [bs]
    have hC := fixedSpan_bytes offs ptid hw fs ext wf (Nat.le_refl _) hsC
      (fun k hlo hhi => Or.inr (by rw [(hnew k hlo hhi).1, hlen]; omega))
    rw [Nat.sub_self, Nat.add_zero] at hC
    refine ⟨hcle, by have := hC.1; rw [hlen] at this; exact this, fun i hi => ?_⟩
    have hi' : i < bs.length := by rw [hlen]; exact hi
    rw [hC.2 i hi']
    simp [bs]
  -- the skip
  have hskipP : X64BytesAt cP.bytes c.bytes.size
      [byteToU8 (BitVec.ofNat 8 (0x70 + (invertCond cc).code)),
       (Int8.ofInt ((((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int))).toUInt8] := by
    have hx0 : X64BytesAt c1.bytes c.bytes.size ((jccRel8 (invertCond cc) 0).map byteToU8) := by
      rw [hb1]; exact CodeBuf.sliceAt_pushBytes c.bytes _
    refine ⟨by show c.bytes.size + 2 ≤ _; omega, fun i hi => ?_⟩
    match i, hi with
    | 0, _ =>
      rw [hget _ (by omega), pre2.2 _ (by omega), pre1.2 _ (by omega)]
      exact hx0.2 0 (Nat.zero_lt_succ _)
    | 1, _ =>
      rw [hbP]
      exact Trjitt.Emit.MemAndCallSim.byteArray_get!_set!_self _ _ _ (by omega)
  have hskip := fixedSpan_bytes offs ptid hw fs ext wf hcle hskipP
    (fun k hlo hhi => Or.inr (by
      rw [(hnew k hlo hhi).1]
      show c.bytes.size + 2 ≤ _
      omega))
  -- the refund
  have haddP : X64BytesAt cP.bytes (c.bytes.size + 2)
      ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) :=
    hmov _ _ (x64BytesAt_mono pre2 (by
      rw [hb2, ← hs1]; exact CodeBuf.sliceAt_pushBytes c1.bytes _)) (Or.inr (Nat.le_refl _))
  have hadd := fixedSpan_bytes offs ptid hw fs ext wf (off := c.bytes.size + 2) (by omega) haddP
    (fun k hlo hhi => Or.inr (by rw [(hnew k hlo hhi).1, List.length_map]; omega))
  -- the jump
  have hopcP : X64BytesAt cP.bytes c2.bytes.size [0xE9] :=
    hmov _ _ (x64BytesAt_mono preE (by rw [hbE]; exact CodeBuf.sliceAt_pushBytes c2.bytes _))
      (Or.inr (by omega))
  have hopc := fixedSpan_bytes offs ptid hw fs ext wf (off := c2.bytes.size) (by omega) hopcP
    (fun k hlo hhi => Or.inr (by
      rw [(hnew k hlo hhi).1]
      show c2.bytes.size + 1 ≤ _
      omega))
  have hfld := fixedSpan_field offs ptid hw fs ext wf (k := b.fixups.size)
    (pos := c2.bytes.size + 1) (tid := tid) (Nat.le_refl _) hkfix
    (hnew _ (Nat.le_refl _) hkfix).1 (hnew _ (Nat.le_refl _) hkfix).2 htid hbound
  have hend := fixedSpan_rigid offs hw fs ext wf (o := cP.bytes.size) (by omega) (Nat.le_refl _)
  refine ⟨hemC, Or.inl ⟨rfl, by omega, by omega, ?_⟩, bytesAt_cast hadd (by omega),
    Or.inr ⟨rfl, ?_⟩, by rw [hend]; omega⟩
  · have hD : (((x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
          (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5 : Nat) : Int) -
        ((x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 : Nat) : Int)) =
        ((((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int)) := by omega
    rw [hD]
    show X64BytesAt _ _ [byteToU8 (BitVec.ofNat 8 (0x70 + (invertCond cc).code)),
      byteToU8 (BitVec.ofNat 8 (Int8.ofInt
        ((((c2.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.size : Int) -
          ((c.bytes.size + 2 : Nat) : Int))).toUInt8.toNat)]
    rw [byteToU8_ofNat]
    exact hskip
  · have henc : ∀ dd, (jmpRel32 dd).map byteToU8 = [0xE9] ++ CodeBuf.i32LEBytes dd := fun dd => by
      rw [← le32i_map_byteToU8_eq]
      rfl
    rw [henc, x64BytesAt_append_iff]
    refine ⟨bytesAt_cast hopc (by omega), ?_⟩
    have e5 : x64RemapOff cb offs b.bytes.size + (c2.bytes.size + 1 + 4 - b.bytes.size) =
        x64RemapOff cb offs b.bytes.size + (c.bytes.size - b.bytes.size) + 2 +
          (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5 := by omega
    rw [e5] at hfld
    exact bytesAt_cast hfld (by show _ = _ + 1; omega)

/-- Without a redirect, `emitX64Op` hands `emitBranchWithOptionalRefund` the offset the
    emitter state binds to the target id at that moment. -/
theorem emitX64Op_jcc_none_bound {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn)
    {bmax cuB : Nat} {w0 w1 slow : Bool} :
    emitX64Op ir plan ⟨tk, b⟩ pc op bmax cuB w0 w1 slow none =
      ⟨tk, emitBranchWithOptionalRefund (cmp b) (some (jmpCondToX64 cond))
        (resolveJumpTarget tk.targets (jumpTargetPc pc off)) (bmax - min bmax (cuB + 1))
        (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc pc off)))⟩ := by
  cases hjcc <;> rfl

/-- **A conditional exit with a non-zero refund**: the compare, `jcc !cc rel8`,
    `add r15, refund`, `jmp rel32`. When the guest branches, the host returns the block's
    unconsumed debit and lands on the remapped offset bound to the target id with no debit
    outstanding; otherwise it skips to the end of the slot's bytes with the debit still held.
    The jump is the fixed-width form: the target is not a short back edge. -/
theorem sim_jcc_refund_far (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {refund : Nat} {tid target : UInt32} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView}
    {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool}
    (hjcc : JccOp op cond off cmp tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hne : refund ≠ 0) (hrefund : refund < 2 ^ 31)
    (hfar : shortBackEdge target (emitAlu64ri32 (emitJccRel8 (cmp b)
      (invertCond (jmpCondToX64 cond)) 0) .add x64Cu (Int32.ofInt refund)).bytes.size = false)
    (hrel : X64Boundary ms.1 st (refund + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitBranchWithOptionalRefund (cmp b) (some (jmpCondToX64 cond)) tid refund
      target) cb)
    (htid : tid.toNat < offs.size) (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hnext : x64RemapOff cb offs (emitBranchWithOptionalRefund (cmp b)
      (some (jmpCondToX64 cond)) tid refund target).bytes.size <
        (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms
      (if tkn st.vm then 0 else refund)
      (if tkn st.vm then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if tkn st.vm then x64RemapOff cb offs offs[tid.toNat]!.toNat
       else x64RemapOff cb offs (emitBranchWithOptionalRefund (cmp b)
        (some (jmpCondToX64 cond)) tid refund target).bytes.size) := by
  have guest := guest_jcc (sys := sys) hjcc hcu hpc hcold hop
  have hpure := jccOp_pure hjcc b
  obtain ⟨hemC, hSkip, hAdd, hJmp, hEnd⟩ := refundExit_final offs ptid hw wf hpure.1 hpure.2
    (beq_eq_false_iff_ne.mpr hne) hfar ext htid hbound
  have hLa := alu64ri32_len_le .add x64Cu (Int32.ofInt refund)
  have hfit : x64RemapOff cb offs b.bytes.size + ((cmp b).bytes.size - b.bytes.size) + 2 +
      (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5 ≤ cb.bytes.size := by
    rw [← hEnd]
    exact Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1
  have hJlt : x64RemapOff cb offs offs[tid.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  rw [hEnd] at hnext ⊢
  have hspec := (jccOp_spec a.profile defaultZoneMap b _ base _ st.vm hjcc hemC).sound ms.1
    hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩
  cases htk : tkn st.vm
  · simp only [htk, Bool.false_eq_true, ↓reduceIte] at guest ⊢
    have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
        ∃ s1, (X64Frame a.profile.feat defaultZoneMap flagsBit 0 ms.1 s1 ∧
            CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs ptid).1 ∧
            X64SimRel st.vm s1) ∧
          StateAt s1 s' (base.add (x64RemapOff cb offs b.bytes.size +
            ((cmp b).bytes.size - b.bytes.size) + 2 +
            (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5)) s1.cpu.gpr) := by
      refine ExecSteps.trans hspec (fun s1 h1 => ?_)
      obtain ⟨hf1, hrip1, hload1, hsim1, hc1⟩ := h1
      have hcc : ({ s1.cpu.rflags with rf := false } : Rflags).cond
          (invertCond (jmpCondToX64 cond)).code = true := by
        rw [rflags_cond_rf_false, rflags_cond_invertCond, hc1, htk]
        rfl
      refine (jcc_either_rel8_or_rel32_spec a.profile s1 base _ _ _ _ _ hload1 hrip1 hf1.tf
        (fun _ => (hload1 _ hnext).1) (by omega) (by omega) hSkip).mono
        (fun s2 h2 => ⟨s1, ⟨hf1, hload1, hsim1⟩, ?_⟩)
      have h2' : StateAt s1 s2
          (if ({ s1.cpu.rflags with rf := false } : Rflags).cond
              (invertCond (jmpCondToX64 cond)).code
           then base.add (x64RemapOff cb offs b.bytes.size +
              ((cmp b).bytes.size - b.bytes.size) + 2 +
              (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5)
           else base.add (x64RemapOff cb offs b.bytes.size +
              ((cmp b).bytes.size - b.bytes.size) + 2)) s1.cpu.gpr := h2
      simp only [hcc, ↓reduceIte] at h2'
      exact h2'
    obtain ⟨mt, hstep, s1, ⟨hf1, hload1, hsim1⟩, h2⟩ := a.of_execSteps exec ms.2
    have hsim : X64SimRel st.vm mt.1 :=
      ⟨h2.tf_false, hsim1.2.1, fun i => by rw [h2.gprs_eq]; exact hsim1.2.2 i⟩
    have hcuEq : mt.1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu := by
      rw [h2.gprs_eq]
      exact hf1.gpr x64Cu (by decide)
    have hf2 : X64Frame a.profile.feat defaultZoneMap flagsBit 0 s1 mt.1 :=
      x64Frame_of_stateAt_mask h2 (fun _ _ => rfl) (by decide)
    exact ⟨_, mt, 1 + 1, guest, rfl, rfl, rfl, rfl, hstep, boundary_charged hrel hsim hcuEq,
      ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hload1 (by rw [h2.proc_eq]) h2.pkru_eq⟩,
      (hf1.trans hf2).weaken (by decide) (by decide), rfl, rfl, rfl⟩
  · simp only [htk, ↓reduceIte] at guest ⊢
    have exec : ExecSteps a.profile (1 + (1 + (1 + 1))) ms.1 (fun s' =>
        ∃ s1 s2 s3, (X64Frame a.profile.feat defaultZoneMap flagsBit 0 ms.1 s1 ∧
            CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs ptid).1 ∧
            X64SimRel st.vm s1) ∧
          StateAt s1 s2 (base.add (x64RemapOff cb offs b.bytes.size +
            ((cmp b).bytes.size - b.bytes.size) + 2)) s1.cpu.gpr ∧
          StateAt s2 s3 (s2.cpu.rip.add (alu64ri32 .add x64Cu (Int32.ofInt refund)).length)
            (s2.cpu.gpr.set x64Cu (evalX64Alu .add (s2.cpu.gpr.get x64Cu)
              ((Int32.ofInt refund).toBitVec.signExtend 64))) ∧
          StateAt s3 s' (base.add (x64RemapOff cb offs offs[tid.toNat]!.toNat)) s3.cpu.gpr) := by
      refine ExecSteps.trans hspec (fun s1 h1 => ?_)
      obtain ⟨hf1, hrip1, hload1, hsim1, hc1⟩ := h1
      have hcc : ({ s1.cpu.rflags with rf := false } : Rflags).cond
          (invertCond (jmpCondToX64 cond)).code = false := by
        rw [rflags_cond_rf_false, rflags_cond_invertCond, hc1, htk]
        rfl
      refine ExecSteps.trans (jcc_either_rel8_or_rel32_spec a.profile s1 base _ _ _ _ _ hload1
        hrip1 hf1.tf (fun h => absurd h (by rw [hcc]; decide)) (by omega) (by omega) hSkip)
        (fun s2 h2 => ?_)
      have h2' : StateAt s1 s2
          (if ({ s1.cpu.rflags with rf := false } : Rflags).cond
              (invertCond (jmpCondToX64 cond)).code
           then base.add (x64RemapOff cb offs b.bytes.size +
              ((cmp b).bytes.size - b.bytes.size) + 2 +
              (alu64ri32 .add x64Cu (Int32.ofInt refund)).length + 5)
           else base.add (x64RemapOff cb offs b.bytes.size +
              ((cmp b).bytes.size - b.bytes.size) + 2)) s1.cpu.gpr := h2
      simp only [hcc, Bool.false_eq_true, ↓reduceIte] at h2'
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [h2'.proc_eq]) h2'.pkru_eq
      refine ExecSteps.trans (step_alu64ri32 a.profile s2 .add (by decide) x64Cu
        (Int32.ofInt refund) h2'.tf_false
        (by rw [h2'.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hload2 hAdd))
        (fun s3 h3 => ?_)
      have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [h3.proc_eq]) h3.pkru_eq
      have hrip3 : s3.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
          ((cmp b).bytes.size - b.bytes.size) + 2 +
          (alu64ri32 .add x64Cu (Int32.ofInt refund)).length) := by
        rw [h3.rip_eq, h2'.rip_eq, addr_add_add]
      exact (jmp_either_rel8_or_rel32_spec a.profile s3 base _ _ _ _ hload3 hrip3 h3.tf_false
        (hload3 _ hj).1 (by omega) hJlt hJmp).mono
        (fun s4 h4 => ⟨s1, s2, s3, ⟨hf1, hload1, hsim1⟩, h2', h3, h4⟩)
    obtain ⟨mt, hstep, s1, s2, s3, ⟨hf1, hload1, hsim1⟩, h2, h3, h4⟩ :=
      a.of_execSteps exec ms.2
    have hgpr : mt.1.cpu.gpr = s1.cpu.gpr.set x64Cu (s1.cpu.gpr.get x64Cu +
        (Int32.ofInt refund).toBitVec.signExtend 64) := by
      rw [h4.gprs_eq, h3.gprs_eq, h2.gprs_eq]
      rfl
    have hsim : X64SimRel st.vm mt.1 :=
      ⟨h4.tf_false, hsim1.2.1, fun i => by
        rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]; exact hsim1.2.2 i⟩
    have hmeter : mt.1.cpu.gpr.get x64Cu = (st.vm.cu - 1).toBitVec - BitVec.ofNat 64 0 := by
      rw [hgpr, gprs_get_set_self, hf1.gpr x64Cu (by decide), hrel.2,
        int32_ofNat_lt31_sext64 refund hrefund, cu_refund_step st.vm.cu refund,
        BitVec.sub_add_cancel]
      simp
    have hall := (h2.trans h3).trans h4
    have hfr : X64Frame a.profile.feat defaultZoneMap hotMask 0 s1 mt.1 :=
      x64Frame_of_stateAt_mask hall (fun r hr => by
        rw [h3.gprs_eq, h2.gprs_eq]
        exact gprs_get_set_ne _ (hotMask_ne_cu r hr) _) (by decide)
    exact ⟨_, mt, _, guest, rfl, rfl, rfl, rfl, hstep, ⟨x64SimRel_of_regs hsim rfl, hmeter⟩,
      ⟨h4.rip_eq, loadedX64_of_same_mem_pkru hload1 (by rw [hall.proc_eq]) hall.pkru_eq⟩,
      (hf1.trans hfr).weaken (by decide) (by decide), rfl, rfl, rfl⟩

/-- **A conditional exit with a non-zero refund at the bytes `emitX64Op` emits for it**
    without a redirect, for any spill flags and slow-window mode. The refund is the block
    debit left after the slot; `boundOffset` is the offset the emitter read for the target. -/
theorem sim_emitX64Op_jcc_refund (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool}
    (hjcc : JccOp op cond off cmp tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hne : bmax - min bmax (cuB + 1) ≠ 0) (hrefund : bmax - min bmax (cuB + 1) < 2 ^ 31)
    (hfar : shortBackEdge
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)))
      (emitAlu64ri32 (emitJccRel8 (cmp b) (invertCond (jmpCondToX64 cond)) 0) .add x64Cu
        (Int32.ofInt (bmax - min bmax (cuB + 1) : Nat))).bytes.size = false)
    (hrel : X64Boundary ms.1 st (bmax - min bmax (cuB + 1) + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb cb)
    (htid : (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat < offs.size)
    (hbound : offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs
        offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hnext : x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb.bytes.size <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms
      (if tkn st.vm then 0 else bmax - min bmax (cuB + 1))
      (if tkn st.vm then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if tkn st.vm then x64RemapOff cb offs
          offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat
       else x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb.bytes.size) := by
  rw [emitX64Op_jcc_none_bound hjcc] at ext hnext ⊢
  exact sim_jcc_refund_far a base hjcc hcu hpc hcold hop hne hrefund hfar hrel hw wf ext htid
    hbound hsize hj hnext hat

/-! ## 64-bit `div` and `mod` by an immediate that is zero -/

/-- **`emitJmpFixup` in the relaxed image**: the five-byte jump at the remapped offset of the
    cursor, to the remapped offset bound to `tid`. -/
theorem jmpFixed_final (offs : Array UInt32) (ptid : UInt32) {b cb : CodeBuf} {tid : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJmpFixup b tid) cb)
    (htid : tid.toNat < offs.size) (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs b.bytes.size + 5) (x64RemapOff cb offs offs[tid.toNat]!.toNat) ∧
    x64RemapOff cb offs (emitJmpFixup b tid).bytes.size =
      x64RemapOff cb offs b.bytes.size + 5 := by
  have h32 := wf.sizeLt
  have hcb := ext.bytes.1
  have h3def : emitJmpFixup b tid = (b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32 := rfl
  rw [h3def] at ext hcb ⊢
  have hbE : (b.emitU8 0xE9).bytes = CodeBuf.pushBytes b.bytes [0xE9] := rfl
  have hsE : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  have hs3 := emitRel32Fixup_size (b.emitU8 0xE9) tid fixupKindRel32
  rw [hsE] at hs3
  obtain ⟨hfsz, hlast, -⟩ :=
    rel32Fixup_fixups (b := b) (b1 := b.emitU8 0xE9) tid fixupKindRel32 rfl
  have fs : FixedSpan b ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32) :=
    FixedSpan.rel32 tid rfl (by omega) (by omega)
  have hnew : ∀ k, b.fixups.size ≤ k →
      k < ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).fixups.size →
      ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).fixups[k]!.1.toNat = b.bytes.size + 1 ∧
      ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).fixups[k]!.2.1 = tid := by
    intro k hlo hhi
    have hk : k = b.fixups.size := by omega
    subst hk
    rw [hlast]
    exact ⟨by
      show (b.emitU8 0xE9).bytes.size.toUInt32.toNat = _
      rw [toUInt32_toNat_of_lt (by omega), hsE], rfl⟩
  have hkfix : b.fixups.size <
      ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).fixups.size := by omega
  have hopc := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size) (bs := [0xE9])
    (Nat.le_refl _)
    (x64BytesAt_mono (CodeBuf.isPrefix_emitRel32Fixup _ tid fixupKindRel32)
      (by rw [hbE]; exact CodeBuf.sliceAt_pushBytes b.bytes _))
    (fun k hlo hhi => Or.inr (by
      rw [(hnew k hlo hhi).1]
      show b.bytes.size + 1 ≤ _
      omega))
  have hfld := fixedSpan_field offs ptid hw fs ext wf (k := b.fixups.size)
    (pos := b.bytes.size + 1) (tid := tid) (Nat.le_refl _) hkfix
    (hnew _ (Nat.le_refl _) hkfix).1 (hnew _ (Nat.le_refl _) hkfix).2 htid hbound
  have hend := fixedSpan_rigid offs hw fs ext wf
    (o := ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindRel32).bytes.size) (by omega)
    (Nat.le_refl _)
  refine ⟨Or.inr ⟨rfl, ?_⟩, by rw [hend, hs3]; omega⟩
  have henc : ∀ dd, (jmpRel32 dd).map byteToU8 = [0xE9] ++ CodeBuf.i32LEBytes dd := fun dd => by
    rw [← le32i_map_byteToU8_eq]
    rfl
  rw [henc, x64BytesAt_append_iff]
  refine ⟨bytesAt_cast hopc (by omega), ?_⟩
  have e5 : x64RemapOff cb offs b.bytes.size + (b.bytes.size + 1 + 4 - b.bytes.size) =
      x64RemapOff cb offs b.bytes.size + 5 := by omega
  rw [e5] at hfld
  exact bytesAt_cast hfld (by show _ = _ + 1; omega)

theorem guest_alu64Imm_trap {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop dst imm)
    (hv : evalAlu64 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = none) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1,
                   faultKind := divFaultKind64 aop (st.vm.getReg dst) (sext32To64 imm) } := by
  have hv' : evalAlu64 ir.version aop true
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst) (sext32To64 imm) = none := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv']
  rfl

theorem emitX64Op_alu64Imm_trap {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} (ht : ¬ NoTrap aop) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Imm aop dst imm) bmax cuB w0 w1 slow redirect).cb =
      emitX64Alu64ImmToBuf ir.version b aop dst imm
        (tk.targetOffs.size + tk.targets.skip).toUInt32
        ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32 w0 w1 := by
  cases aop <;> first | exact absurd trivial ht | rfl

/-- A zero divisor known at compile time: the slot is one jump to the divide-by-zero stub. -/
theorem alu64ImmToBuf_zero (ver : Version) (b : CodeBuf) {aop : AluOp}
    (hdm : aop = .div ∨ aop = .mod) (d : Fin 10) (imm : Int32) (zero ovf : UInt32)
    (w0 w1 : Bool)
    (hz : (if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) = 0) :
    emitX64Alu64ImmToBuf ver b aop d.val.toUInt8 imm zero ovf w0 w1 = emitJmpFixup b zero := by
  have hdm' : ¬ 10 ≤ d.val % 256 := by omega
  rcases hdm with rfl | rfl <;>
    simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, reloadWindows, hdm', hz]

/-- **64-bit `div`/`mod` by an immediate whose divisor is zero, at the bytes `emitX64Op`
    emits for it**: one jump to the first byte of the divide-by-zero stub with every register
    as before, and the guest halts with `FAULT_DIV_BY_ZERO`. -/
theorem trap_emitX64Op_alu64Imm_zero (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d : Fin 10} {imm : Int32} (hdm : aop = .div ∨ aop = .mod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 imm)
    (hz : (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) = 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1
      slow redirect).cb cb)
    (htid : (tk.targetOffs.size + tk.targets.skip).toUInt32.toNat < offs.size)
    (hbound : offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
      (x64RemapOff cb offs
        offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat) := by
  rw [hop, emitX64Op_alu64Imm_trap (udiv_trap hdm),
    alu64ImmToBuf_zero ir.version b hdm d imm _ _ w0 w1 hz] at ext
  obtain ⟨hsite, hEnd⟩ := jmpFixed_final offs ptid hw wf ext htid hbound
  have hfit : x64RemapOff cb offs b.bytes.size + 5 ≤ cb.bytes.size := by
    rw [← hEnd]
    exact Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1
  have hJlt : x64RemapOff cb offs
      offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  have hguest : stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } := by
    rcases hdm with rfl | rfl
    · refine guest_alu64Imm_trap hcu hpc hcold hop ?_
      show (if (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) == 0
        then none else _) = none
      rw [hz]
      rfl
    · refine guest_alu64Imm_trap hcu hpc hcold hop ?_
      show (if (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) == 0
        then none else _) = none
      rw [hz]
      rfl
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps
    (jmp_either_rel8_or_rel32_spec a.profile ms.1 base _ _ _ _ hat.2 hat.1 hrel.1.1
      (hat.2 _ hj).1 (by omega) hJlt hsite) ms.2
  obtain ⟨hentry, hfr⟩ := faultStubEntry_of_stateAt (fk := FAULT_DIV_BY_ZERO) hrel hat.2 hst
  exact ⟨mt, 0, hguest, hstep, hentry, hfr⟩

#trjitt_verify_axioms headJccTail_final
#trjitt_verify_axioms exec_flagJcc
#trjitt_verify_axioms faultStubEntry_of_stateAt
#trjitt_verify_axioms guest_alu64Reg_trap
#trjitt_verify_axioms emitX64Op_alu64Reg_trap
#trjitt_verify_axioms emitX64Op_alu64Reg_trap_tasks
#trjitt_verify_axioms udiv64_layout
#trjitt_verify_axioms sim_alu64Reg_udiv
#trjitt_verify_axioms trap_alu64Reg_udiv
#trjitt_verify_axioms sliceOp_alu64Reg_trap
#trjitt_verify_axioms sim_emitX64Op_alu64Reg_udiv
#trjitt_verify_axioms trap_emitX64Op_alu64Reg_udiv
#trjitt_verify_axioms branchRefund_far
#trjitt_verify_axioms refundExit_final
#trjitt_verify_axioms emitX64Op_jcc_none_bound
#trjitt_verify_axioms sim_jcc_refund_far
#trjitt_verify_axioms sim_emitX64Op_jcc_refund
#trjitt_verify_axioms jmpFixed_final
#trjitt_verify_axioms trap_emitX64Op_alu64Imm_zero
#trjitt_verify_axioms FixedSpan.trans
#trjitt_verify_axioms FixedSpan.rel32
#trjitt_verify_axioms fixedSpan_rigid
#trjitt_verify_axioms fixedSpan_bytes
#trjitt_verify_axioms fixedSpan_field

end Trjitt.Backend.X64OpSimTrap
