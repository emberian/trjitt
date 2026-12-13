import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Backend.BitVecBridges

/-!
# Universal Zero-Validator `PackedIr` Optimization Passes (`Trjitt.Ir.Passes`)

Implements and proves universal (`∀ p : PackedIrProg`, `0` `*ValidBool` runtime validators,
active even when `hasCallReg = true`) `VerifiedPackedPass packedSemantics.runFuel` passes:

1. **Generic Verified RPO Dataflow Engine (`RpoDataflowSpec` / `mkRpoDataflowPass`):**
   - Uses `CfgSummary` RPO ordering + `ExactFlow` (`buildExactFlow_sound`) + erased-`Prop`
     monotonic state accumulation and `runFuel_obsEq_of_stepRel`.
   - Supports single-predecessor cross-block propagation (`inDeg == 1`) AND 2-predecessor
     diamond `meet` (`inDeg == 2`), while keeping every intra-block optimization active even
     on indirect-call (`callReg`) binaries via cold mid-block `rawText` semantics.
2. **`affineOriginsPass`:**
   - Unboxed 88-byte (`11 × UInt64`) `OriginTable` (`root : UInt8`, `delta : Int32`) in flat
     `ByteArray`, preserving origins across single-predecessor guards and 2-pred diamonds,
     rewriting `[r + off] → [root + (delta + off)]` via `BitVecBridges.affine_mem_vaddr_eq`.
3. **`spillForwardPass`:**
   - Unboxed 64-byte (`16 × UInt32`) fixed 16-entry `SlotCache` stored ONLY per block exit
     (`numBlocks × 64 B`, zero 265K `List` snapshots!), non-overlapping `r10` store preservation
     via `guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10`, diamond intersection (`predCount == 2`),
     forwarding exact `.b8` `[r10 + off]` loads to `mov64Reg dst cachedReg`.
4. **`frameAndWindowRcePass`:**
   - Lowers `[r10 + off]` in `[-cfg.stackFrameSize, -w]` on `v0`/`v3` (and tracked dynamic
     frames on `v1`/`v2`, plus `add64 r10, imm → .frameBump`) to `.fastFrame*` (excluding `r10`
     from `WindowedRce`), and runs strict `O(N)` per-block dual-window (`win0`, `win1`)
     coalescing across interleaved ALU, `MacroOp`, and `.fastFrame*` ops.

Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero `Array (Option ...)`, zero runtime validators.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. Common Step Congruence, Macro-Tail Protection, & Raw-Call Lemma -/

private theorem decodeAtWithMode_call_rawOpcode (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec
    unfold readRawWord at hr
    dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]
      dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

/-- Congruence of `stepOpView` when `p'` and `p` share headers, `.empty` positions, and any
    `.macroOp` tail slots (`pc + 1`, `pc + 3`). -/
theorem stepOpView_congr_prog (p' p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (st : PackedIrState) (coldNext : Bool)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (htail : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3)) :
    stepOpView p' sys op st coldNext = stepOpView p sys op st coldNext := by
  have hL : ∀ x, p'.isLeader x = p.isLeader x := hhdr.isLeader_eq
  cases op with
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    have ⟨ht1, ht3⟩ := htail ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, rfl⟩
    unfold stepOpView stepMacroOp
    cases kind <;> simp only [hhdr.cfg_eq, ht1, ht3, stepWinStorePairCold]
  | _ =>
    unfold stepOpView
    simp only [hhdr.version_eq, hhdr.cfg_eq, hhdr.numSlots_eq, hL, hemp]

/-- Mark all tail slots `pc + 1`, `pc + 3` of any existing `.macroOp` in `p` so passes never
    clobber untouched macro tail slots (`0` overhead on lifted programs with no macros). -/
private def markMacroTailsLoop (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | rem + 1, pc, bs =>
    let bs' :=
      match p.getSlot pc with
      | .macroOp _ _ _ _ _ _ _ _ _ _ =>
        let b1 := if pc + 1 < p.numSlots then bs.set (pc + 1) else bs
        if pc + 3 < p.numSlots then b1.set (pc + 3) else b1
      | _ => bs
    markMacroTailsLoop p rem (pc + 1) bs'

private def buildMacroProtected (p : PackedIrProg) : BitSet :=
  markMacroTailsLoop p p.numSlots 0 (BitSet.empty p.numSlots)

private theorem markMacroTailsLoop_mono (p : PackedIrProg) :
    ∀ rem pc bs idx, bs.test idx = true → (markMacroTailsLoop p rem pc bs).test idx = true
  | 0, _, _, _, h => h
  | rem + 1, pc, bs, idx, h => by
    unfold markMacroTailsLoop
    apply markMacroTailsLoop_mono
    cases p.getSlot pc with
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      dsimp only
      have h1 : (if pc + 1 < p.numSlots then bs.set (pc + 1) else bs).test idx = true := by
        split; · exact BitSet.test_set_mono _ _ _ h
        · exact h
      split; · exact BitSet.test_set_mono _ _ _ h1
      · exact h1
    | _ => exact h

private theorem markMacroTailsLoop_size (p : PackedIrProg) :
    ∀ rem pc bs, (markMacroTailsLoop p rem pc bs).bytes.size = bs.bytes.size
  | 0, _, _ => rfl
  | rem + 1, pc, bs => by
    unfold markMacroTailsLoop
    rw [markMacroTailsLoop_size]
    cases p.getSlot pc with
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      dsimp only
      split <;> split <;> simp [BitSet.size_set]
    | _ => rfl

private theorem markMacroTailsLoop_spec (p : PackedIrProg) :
    ∀ rem pc bs q,
      pc ≤ q → q < pc + rem → bs.bytes.size = (p.numSlots + 7) / 8 →
      (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      (q + 1 < p.numSlots → (markMacroTailsLoop p rem pc bs).test (q + 1) = true) ∧
      (q + 3 < p.numSlots → (markMacroTailsLoop p rem pc bs).test (q + 3) = true)
  | 0, _, _, _, hle, hlt, _, _ => by omega
  | rem + 1, pc, bs, q, hle, hlt, hsz, hm => by
    unfold markMacroTailsLoop
    by_cases he : q = pc
    · subst he
      rcases hm with ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
      rw [hop]; dsimp only
      refine ⟨fun h1 => ?_, fun h3 => ?_⟩
      · apply markMacroTailsLoop_mono
        simp only [h1, ↓reduceIte]
        have hs1 : (bs.set (q + 1)).test (q + 1) = true := BitSet.test_set_self bs (q + 1) (by omega)
        split; · exact BitSet.test_set_mono _ _ _ hs1
        · exact hs1
      · apply markMacroTailsLoop_mono
        simp only [h3, ↓reduceIte]
        apply BitSet.test_set_self
        split <;> simp [BitSet.size_set, hsz] <;> omega
    · apply markMacroTailsLoop_spec p rem (pc + 1) _ q (by omega) (by omega) _ hm
      cases p.getSlot pc with
      | macroOp _ _ _ _ _ _ _ _ _ _ =>
        dsimp only; split <;> split <;> simp [BitSet.size_set, hsz]
      | _ => exact hsz

private def MacroProtectedSpec (p : PackedIrProg) (mprot : BitSet) : Prop :=
  ∀ q < p.numSlots,
    (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
    (q + 1 < p.numSlots → mprot.test (q + 1) = true) ∧
    (q + 3 < p.numSlots → mprot.test (q + 3) = true)

private theorem buildMacroProtected_spec (p : PackedIrProg) :
    MacroProtectedSpec p (buildMacroProtected p) :=
  fun q hq hm =>
    markMacroTailsLoop_spec p p.numSlots 0 (BitSet.empty p.numSlots) q (Nat.zero_le _) (by omega)
      (BitSet.size_empty p.numSlots) hm

/-- Every non-call / non-exit step of `stepOpView` reaches a `HasFlowEdge` successor PC. -/
private theorem stepOpView_hasFlowEdge (p : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (q : Nat) (hq : st.vm.pc = q)
    (hni : ∀ tgt, p.getSlot q ≠ .callImm tgt)
    (hns : ∀ h, p.getSlot q ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot q ≠ .callReg r)
    (hne : p.getSlot q ≠ .exit) :
    (stepOpView p sys (p.getSlot q) st false = .cont st' → HasFlowEdge p q st'.vm.pc) ∧
    (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → HasFlowEdge p q st'.vm.pc) := by
  subst hq
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hne
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; rfl
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> rfl
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | fastFrameLoad _ _ _
  | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; rfl
  | ja off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; rfl
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    dsimp only [PackedIrState.clearWins]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  | nop c =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; rfl
      · cases h
    · split at h; · split at h <;> cases h
      split at h; · cases h
      · injection h with _ h _; subst h; rfl
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    simp only [stepOpView, HasFlowEdge, hop, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    dsimp only [PackedIrState.clearWins]
    split <;> split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | macroOp kind span _ _ _ _ _ _ arg0 arg1 =>
    have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
        (stepMacroCond st cost oocPc nextSt = .cont st' → st'.vm.pc = nextSt.vm.pc) ∧
        (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.vm.pc = nextSt.vm.pc) := by
      intro cost oocPc nextSt
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · injection h with h; subst h; rfl
        · cases h
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · cases h
        · injection h with _ h _; subst h; rfl
    have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} {P : Prop},
        (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' → P) ∧
        (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv → P) := by
      intro _ _ _ _ _
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    simp only [stepOpView, stepMacroOp, HasFlowEdge, hop, IrOpView.slotSpan]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      dsimp only [stepMacroFixed]; exact hmc
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      dsimp only; exact hmc
    | constUdiv64 =>
      dsimp only [stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
    | constUdiv32 =>
      dsimp only [stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc
    | pubkeyEqBranch =>
      dsimp only
      let stride : Nat := if span == 0 then 1 else span.toNat
      have hdest : ∀ (taken : Bool),
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat ∨
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            st.vm.pc + stride := fun taken => by
        cases taken <;> simp
      split
      · split
        · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
          · rw [hmc.1 h]; exact hdest _
          · rw [hmc.2 _ _ h]; exact hdest _
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
            · rw [hmc.1 h]; exact hdest _
            · rw [hmc.2 _ _ h]; exact hdest _
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      dsimp only
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; rfl
    | winStorePair64 =>
      dsimp only
      have hcold : ∀ {r1 r2 : UInt8} {nextPc : Nat},
          (stepWinStorePairCold p st r1 r2 nextPc = .cont st' → st'.vm.pc = nextPc) ∧
          (∀ e sv, stepWinStorePairCold p st r1 r2 nextPc = .contSpan e st' sv → st'.vm.pc = nextPc) := by
        intro r1 r2 nextPc; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact hmf
            refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h; rfl
          | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
          injection h with _ h _; subst h; rfl
        · exact hcold
      · exact hcold

/-! ## 2. Generic Verified RPO Dataflow Pass Engine (`RpoDataflowSpec` / `mkRpoDataflowPass`) -/

/-- Specification of a sound RPO forward dataflow analysis + single-slot rewriter
    (instantiated once for `affineOriginsPass` and once for `spillForwardPass`). -/
structure RpoDataflowSpec where
  name         : String
  State        : Type
  [instInhab   : Inhabited State]
  empty        : State
  holds        : PackedIrProg → State → VmState → Prop
  holds_empty  : ∀ p vm, holds p empty vm
  meet         : State → State → State
  meet_left    : ∀ p s1 s2 vm, holds p s1 vm → holds p (meet s1 s2) vm
  meet_right   : ∀ p s1 s2 vm, holds p s2 vm → holds p (meet s1 s2) vm
  rewriteOp    : PackedIrProg → State → IrOpView → IrOpView
  rewrite_wf   : ∀ p s op, rewriteOp p s op ≠ op → (rewriteOp p s op).WellFormed
  rewrite_emp  : ∀ p s op, (rewriteOp p s op == .empty) = (op == .empty)
  rewrite_step : ∀ (p' p : PackedIrProg) (sys : SyscallHandler) (s : State) (st : PackedIrState),
    ProgHeaderEq p' p →
    (∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty)) →
    ((∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3)) →
    RegsWf st.vm →
    holds p s st.vm →
    stepOpView p' sys (rewriteOp p s (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false
  transferOp   : PackedIrProg → State → IrOpView → State
  transfer_sound : ∀ (p : PackedIrProg) (sys : SyscallHandler) (s : State) (st st' : PackedIrState),
    RegsWf st.vm → holds p s st.vm →
    (∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) →
    (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) →
    (∀ r, p.getSlot st.vm.pc ≠ .callReg r) →
    p.getSlot st.vm.pc ≠ .exit →
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      holds p (transferOp p s (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      holds p (transferOp p s (p.getSlot st.vm.pc)) st'.vm)

attribute [instance] RpoDataflowSpec.instInhab

/-- Erased-`Prop` invariant carried monotonically across the RPO dataflow pass. -/
private structure RpoAccInv (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet)
    (prog : PackedIrProg) (blkOut : Array spec.State) (blkExitPc : Array UInt32)
    (specState : Nat → spec.State) : Prop where
  hdr          : ProgHeaderEq prog p
  emptyEq      : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails   : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRewritten : ∀ q < p.numSlots,
    prog.getSlot q = p.getSlot q ∨ prog.getSlot q = spec.rewriteOp p (specState q) (p.getSlot q)
  barrierEmpty : ∀ q < p.numSlots, flow.inDegOf q ≥ 3 → specState q = spec.empty
  callRegEmpty : flow.hasCallReg = true → ∀ q < p.numSlots, p.isLeader q = true → specState q = spec.empty
  edgePres     : ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
    ∀ sys st st', RegsWf st.vm → spec.holds p (specState q) st.vm → st.vm.pc = q →
      (stepOpView p sys (p.getSlot q) st false = .cont st' → st'.vm.pc = tgt →
        spec.holds p (specState tgt) st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → st'.vm.pc = tgt →
        spec.holds p (specState tgt) st'.vm)
  exitSound    : ∀ b, b < blkExitPc.size → blkExitPc[b]! ≠ noBlockId →
    b < blkOut.size ∧
    let q := blkExitPc[b]!.toNat
    q < p.numSlots ∧
    ∀ sys st st', RegsWf st.vm → spec.holds p (specState q) st.vm → st.vm.pc = q →
      (∀ tgt, p.getSlot q ≠ .callImm tgt) →
      (∀ h, p.getSlot q ≠ .callSyscall h) →
      (∀ r, p.getSlot q ≠ .callReg r) →
      p.getSlot q ≠ .exit →
      (stepOpView p sys (p.getSlot q) st false = .cont st' → spec.holds p blkOut[b]! st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → spec.holds p blkOut[b]! st'.vm)

/-- Zero-runtime-cost erased ghost wrapper: its single computational field has type `α → Prop`,
    which Lean 4's LCNF compiler erases completely (`0` runtime fields, `0` heap closures,
    `0` reference-count increments on captured states, preserving `RC=1` in-place `ByteArray` mutation). -/
private def Ghost (α : Type u) : Type u := { P : α → Prop // ∃ x : α, P = (· = x) }

@[inline] private def Ghost.mk {α : Type u} (x : α) : Ghost α := ⟨(· = x), x, rfl⟩

private noncomputable def Ghost.val {α : Type u} (g : Ghost α) : α := Classical.choose g.2

private theorem Ghost.val_mk {α : Type u} (x : α) : (Ghost.mk x).val = x := by
  have h := Classical.choose_spec (Ghost.mk x).2
  have hx : (x = x) = (x = Classical.choose (Ghost.mk x).2) := congrFun h x
  exact (hx.mp rfl).symm

@[inline] private def Ghost.map {α : Type u} {β : Type v} (f : α → β) (g : Ghost α) : Ghost β :=
  ⟨fun y => ∃ x, g.1 x ∧ y = f x, by
    obtain ⟨x, hx⟩ := g.2
    refine ⟨f x, funext fun y => propext ⟨?_, ?_⟩⟩
    · rintro ⟨x', hx', rfl⟩; rw [hx] at hx'; subst hx'; rfl
    · rintro rfl; exact ⟨x, hx.symm ▸ rfl, rfl⟩⟩

private theorem Ghost.val_map {α : Type u} {β : Type v} (f : α → β) (g : Ghost α) :
    (g.map f).val = f g.val := by
  have h1 := Classical.choose_spec g.2
  have h2 := Classical.choose_spec (g.map f).2
  have hfg : (g.map f).1 (f g.val) := ⟨g.val, h1.symm ▸ rfl, rfl⟩
  have hfg' : (g.map f).1 (f g.val) = (f g.val = (g.map f).val) := congrFun h2 (f g.val)
  exact (hfg'.mp hfg).symm

/-- Zero-overhead erased-`Prop` accumulator for `mkRpoDataflowPass` (runtime size = `(prog, blkOut, blkExitPc)`). -/
private structure RpoAcc (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet) where
  prog      : PackedIrProg
  blkOut    : Array spec.State
  blkExitPc : Array UInt32
  specState : Ghost (Nat → spec.State)
  inv       : RpoAccInv spec p cfg flow mprot prog blkOut blkExitPc specState.val

/-- Strengthen `specState` at a single slot `pc` (provided `specState.val pc = spec.empty` and
    every incoming edge `q → pc` proves `spec.holds p newS st'.vm`), preserving `RpoAccInv`!
    Compiles to a zero-op identity (`ret acc`) because `Ghost` is completely erased. -/
private def rpoSetSpecState {spec : RpoDataflowSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : RpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (hcurEmpty : acc.specState.val pc = spec.empty)
    (hnotBarr : flow.inDegOf pc ≥ 3 → newS = spec.empty)
    (hnotCallReg : flow.hasCallReg = true → p.isLeader pc = true → newS = spec.empty)
    (hinEdges : ∀ q < p.numSlots, HasFlowEdge p q pc →
      ∀ sys st st', RegsWf st.vm → spec.holds p (acc.specState.val q) st.vm → st.vm.pc = q →
        (stepOpView p sys (p.getSlot q) st false = .cont st' → st'.vm.pc = pc → spec.holds p newS st'.vm) ∧
        (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → st'.vm.pc = pc → spec.holds p newS st'.vm))
    (hnotSelf : ∀ q < p.numSlots, HasFlowEdge p q pc → q ≠ pc)
    (hnotUnwritten : acc.prog.getSlot pc = p.getSlot pc) :
    RpoAcc spec p cfg flow mprot :=
  let specStateG : Ghost (Nat → spec.State) :=
    acc.specState.map (fun st x => if x == pc then newS else st x)
  have hval : ∀ x, specStateG.val x = if x == pc then newS else acc.specState.val x := fun x => by
    dsimp only [specStateG]; rw [Ghost.val_map]
  have hweaken : ∀ x vm, spec.holds p (specStateG.val x) vm → spec.holds p (acc.specState.val x) vm := by
    intro x vm hx
    rw [hval x] at hx
    split at hx
    · rename_i heq; have hxpc := beq_iff_eq.mp heq; subst hxpc
      rw [hcurEmpty]; exact spec.holds_empty p vm
    · exact hx
  { acc with
    specState := specStateG
    inv := {
      hdr := acc.inv.hdr
      emptyEq := acc.inv.emptyEq
      macroTails := acc.inv.macroTails
      slotRewritten := fun q hq => by
        by_cases he : q = pc
        · subst he; exact Or.inl hnotUnwritten
        · have hne : (q == pc) = false := beq_false_of_ne he
          rw [hval q]
          simpa only [hne, Bool.false_eq_true, ↓reduceIte] using acc.inv.slotRewritten q hq
      barrierEmpty := fun q hq hb => by
        rw [hval q]; split
        · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact hnotBarr hb
        · exact acc.inv.barrierEmpty q hq hb
      callRegEmpty := fun hcr q hq hl => by
        rw [hval q]; split
        · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact hnotCallReg hcr hl
        · exact acc.inv.callRegEmpty hcr q hq hl
      edgePres := fun q hq tgt ht hedge sys st st' hwf hs hpc => by
        have hs0 := hweaken q st.vm hs
        by_cases het : tgt = pc
        · subst het
          have hqne := hnotSelf q hq hedge
          have hqeq : specStateG.val q = acc.specState.val q := by
            rw [hval q, beq_false_of_ne hqne]; rfl
          rw [hval tgt]
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hinEdges q hq hedge sys st st' hwf (hqeq ▸ hs) hpc
        · have hne : (tgt == pc) = false := beq_false_of_ne het
          rw [hval tgt]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact acc.inv.edgePres q hq tgt ht hedge sys st st' hwf hs0 hpc
      exitSound := fun b hb hne => by
        obtain ⟨hbOut, hqLt, hstep⟩ := acc.inv.exitSound b hb hne
        refine ⟨hbOut, hqLt, fun sys st st' hwf hs hpc hni hns hnr hnx => ?_⟩
        exact hstep sys st st' hwf (hweaken _ st.vm hs) hpc hni hns hnr hnx
    } }

private theorem rpoSetSpecState_specState_val {spec : RpoDataflowSpec} {p : PackedIrProg}
    {cfg : CfgSummary} {flow : ExactFlow} {mprot : BitSet}
    (acc : RpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (h1 h2 h3 h4 h5 h6) (x : Nat) :
    (rpoSetSpecState acc pc newS h1 h2 h3 h4 h5 h6).specState.val x =
      if x == pc then newS else acc.specState.val x := by
  unfold rpoSetSpecState; dsimp only; rw [Ghost.val_map]

private theorem irOpView_beq_refl (op : IrOpView) : (op == op) = true := by
  have hAlu : ∀ x : AluOp, (x == x) = true := fun x => by cases x <;> rfl
  have hMem : ∀ x : MemWidth, (x == x) = true := fun x => by cases x <;> rfl
  have hJmp : ∀ x : JmpCond, (x == x) = true := fun x => by cases x <;> rfl
  have hEnd : ∀ x : EndianKind, (x == x) = true := fun x => by cases x <;> rfl
  have hMac : ∀ x : MacroKind, (x == x) = true := fun x => by cases x <;> rfl
  have hI16 : ∀ x : Int16, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  have hI32 : ∀ x : Int32, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  cases op <;> (
    change instBEqIrOpView.beq _ _ = true
    unfold instBEqIrOpView.beq
    split
    · simp only [hAlu, hMem, hJmp, hEnd, hMac, hI16, hI32, beq_self_eq_true, Bool.and_self]
    · rename_i hne _; exact absurd rfl hne)

private theorem slotSpan_pos (op : IrOpView) : 0 < op.slotSpan := by
  cases op with
  | macroOp _ sp _ _ _ _ _ _ _ _ =>
    simp only [IrOpView.slotSpan]
    by_cases h0 : (sp == 0) = true
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hne : sp ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hnt : sp.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
  | _ => simp [IrOpView.slotSpan]

/-- Rewrite a single unprotected slot `pc` using `spec.rewriteOp p (acc.specState.val pc) (p.getSlot pc)`. -/
private def rpoRewriteSlot {spec : RpoDataflowSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : RpoAcc spec p cfg flow mprot) (pc : Nat) (hlt : 16 * pc + 16 ≤ p.slots.size)
    (hunprot : mprot.test pc = false) (curS : spec.State) (hseq : acc.specState.val pc = curS) :
    RpoAcc spec p cfg flow mprot :=
  let oldOp := p.getSlot pc
  let newOp := spec.rewriteOp p curS oldOp
  if heq : (newOp == oldOp) = true then acc
  else
    have hne : newOp ≠ oldOp := fun h => heq (by rw [h]; exact irOpView_beq_refl oldOp)
    let prog' := acc.prog.setSlot pc newOp
    have hlt' : 16 * pc + 16 ≤ acc.prog.slots.size := by rw [acc.inv.hdr.slotsSz_eq]; exact hlt
    have hself : prog'.getSlot pc = newOp :=
      PackedIrProg.getSlot_setSlot_self acc.prog pc newOp hlt' (spec.rewrite_wf p curS oldOp hne)
    { acc with
      prog := prog'
      inv := {
        hdr := acc.inv.hdr.setSlot pc newOp
        emptyEq := fun q => by
          by_cases he : q = pc
          · subst he; rw [hself]; exact spec.rewrite_emp p curS oldOp
          · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q newOp (Ne.symm he)]
            exact acc.inv.emptyEq q
        macroTails := fun q hq => by
          by_cases he : q = pc
          · subst he; rw [hunprot] at hq; cases hq
          · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q newOp (Ne.symm he)]
            exact acc.inv.macroTails q hq
        slotRewritten := fun q hq => by
          by_cases he : q = pc
          · subst he; rw [hself, hseq]; exact Or.inr rfl
          · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q newOp (Ne.symm he)]
            exact acc.inv.slotRewritten q hq
        barrierEmpty := acc.inv.barrierEmpty
        callRegEmpty := acc.inv.callRegEmpty
        edgePres := acc.inv.edgePres
        exitSound := acc.inv.exitSound
      } }

/-- Record `(blkOut[b] := outS, blkExitPc[b] := exitPc)` after finishing block `b`. -/
private def rpoRecordExit {spec : RpoDataflowSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : RpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (hbOut : b < acc.blkOut.size) (hbExit : b < acc.blkExitPc.size)
    (hexitLt : exitPc < p.numSlots) (hexitU32 : exitPc.toUInt32.toNat = exitPc)
    (hspec : ∀ sys st st', RegsWf st.vm → spec.holds p (acc.specState.val exitPc) st.vm → st.vm.pc = exitPc →
      (∀ tgt, p.getSlot exitPc ≠ .callImm tgt) →
      (∀ h, p.getSlot exitPc ≠ .callSyscall h) →
      (∀ r, p.getSlot exitPc ≠ .callReg r) →
      p.getSlot exitPc ≠ .exit →
      (stepOpView p sys (p.getSlot exitPc) st false = .cont st' → spec.holds p outS st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot exitPc) st false = .contSpan e st' sv → spec.holds p outS st'.vm)) :
    RpoAcc spec p cfg flow mprot :=
  { acc with
    blkOut := acc.blkOut.set! b outS
    blkExitPc := acc.blkExitPc.set! b exitPc.toUInt32
    inv := {
      hdr := acc.inv.hdr
      emptyEq := acc.inv.emptyEq
      macroTails := acc.inv.macroTails
      slotRewritten := acc.inv.slotRewritten
      barrierEmpty := acc.inv.barrierEmpty
      callRegEmpty := acc.inv.callRegEmpty
      edgePres := acc.inv.edgePres
      exitSound := fun b' hb' hne' => by
        rw [array_set_bang_size] at hb'
        by_cases he : b' = b
        · subst he
          rw [getElem_bang_set_bang_self acc.blkExitPc b' exitPc.toUInt32 hbExit,
              getElem_bang_set_bang_self acc.blkOut b' outS hbOut, hexitU32]
          exact ⟨by rw [array_set_bang_size]; exact hbOut, hexitLt, hspec⟩
        · rw [getElem_bang_set_bang_ne acc.blkExitPc b b' exitPc.toUInt32 (Ne.symm he)] at hne' ⊢
          rw [getElem_bang_set_bang_ne acc.blkOut b b' outS (Ne.symm he)]
          obtain ⟨h1, h2, h3⟩ := acc.inv.exitSound b' hb' hne'
          exact ⟨by rw [array_set_bang_size]; exact h1, h2, h3⟩
    } }

/-- Whether `op` is a straight-line sequential op whose sole outgoing edge is `pc + op.slotSpan`. -/
@[inline] private def isSeqTransferOp : IrOpView → Bool
  | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ _ => false
  | _ => true

private theorem isSeqTransferOp_spec (p : PackedIrProg) (pc : Nat)
    (hseq : isSeqTransferOp (p.getSlot pc) = true) :
    HasFlowEdge p pc (pc + (p.getSlot pc).slotSpan) ∧
    (∀ tgt, p.getSlot pc ≠ .callImm tgt) ∧
    (∀ h, p.getSlot pc ≠ .callSyscall h) ∧
    (∀ r, p.getSlot pc ≠ .callReg r) ∧
    p.getSlot pc ≠ .exit ∧
    0 < (p.getSlot pc).slotSpan := by
  cases hop : p.getSlot pc with
  | empty | exit | callImm _ | callSyscall _ | callReg _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    rw [hop] at hseq; simp [isSeqTransferOp] at hseq
  | macroOp kind span _ _ _ _ _ _ _ _ =>
    cases kind with
    | pubkeyEqBranch => rw [hop] at hseq; simp [isSeqTransferOp] at hseq
    | _ =>
      refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun h => (by cases h), ?_⟩
      simp only [IrOpView.slotSpan]
      by_cases h0 : (span == 0) = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hne : span ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        have hnt : span.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
  | _ =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
            fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
            fun h => (by cases h), by simp [IrOpView.slotSpan]⟩

/-- Sequential interior propagation step extracted so `walkRpoBlockLoop` and `walkRpoBlockLoop_spec`
    share the exact same `rpoSetSpecState` term without metavariable synthesis ambiguity.
    Compiles to a zero-op identity (`ret acc1`) with zero duplicate `transferOp` evaluation. -/
private def rpoStepSeqAcc {spec : RpoDataflowSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (hflow : ExactFlowSound p cfg flow) (acc1 : RpoAcc spec p cfg flow mprot)
    (cur : Nat) (hcurN : cur < p.numSlots) (curS nextS : spec.State)
    (hcurEq : acc1.specState.val cur = curS)
    (hnextEq : nextS = spec.transferOp p curS (p.getSlot cur))
    (hnextN : cur + (p.getSlot cur).slotSpan < p.numSlots)
    (hseqCond : isSeqTransferOp (p.getSlot cur) = true ∧
      flow.inDegOf (cur + (p.getSlot cur).slotSpan) = 1 ∧
      p.isLeader (cur + (p.getSlot cur).slotSpan) = false)
    (hnextClean : acc1.specState.val (cur + (p.getSlot cur).slotSpan) = spec.empty ∧
      acc1.prog.getSlot (cur + (p.getSlot cur).slotSpan) = p.getSlot (cur + (p.getSlot cur).slotSpan)) :
    RpoAcc spec p cfg flow mprot :=
  let nextPc := cur + (p.getSlot cur).slotSpan
  have hseqSpec := isSeqTransferOp_spec p cur hseqCond.1
  rpoSetSpecState acc1 nextPc nextS hnextClean.1
    (fun hb => by rw [hseqCond.2.1] at hb; exact absurd hb (by decide))
    (fun _ hl => by rw [hseqCond.2.2] at hl; cases hl)
    (fun q hq hedge sys st st' hwf hs hpc => by
      have hqeq : q = cur := hflow.edgeUnique q hq cur hcurN nextPc hnextN hedge hseqSpec.1 hseqCond.2.1
      subst hqeq
      rw [hcurEq] at hs
      have htr := spec.transfer_sound p sys curS st st' hwf hs
        (by rw [hpc]; exact hseqSpec.2.1) (by rw [hpc]; exact hseqSpec.2.2.1)
        (by rw [hpc]; exact hseqSpec.2.2.2.1) (by rw [hpc]; exact hseqSpec.2.2.2.2.1)
      rw [hpc] at htr
      rw [hnextEq]
      exact ⟨fun h _ => htr.1 h, fun e sv h _ => htr.2 e sv h⟩)
    (fun q hq hedge => by
      have hqeq : q = cur := hflow.edgeUnique q hq cur hcurN nextPc hnextN hedge hseqSpec.1 hseqCond.2.1
      have hpos := hseqSpec.2.2.2.2.2
      omega)
    hnextClean.2

/-- Walk one basic block `[cur, endPc)` inside `mkRpoDataflowPass`, rewriting ops and propagating
    `curS` across verified sequential `inDeg == 1` steps, returning `(acc', exitPc, outS, hasExit)`. -/
private def walkRpoBlockLoop (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (_fuel cur : Nat) (acc : RpoAcc spec p cfg flow mprot) (curS : spec.State),
      (cur < endPc → acc.specState.val cur = curS) →
      (∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
      RpoAcc spec p cfg flow mprot × Nat × spec.State × Bool
  | 0, cur, acc, curS, _, _ => (acc, cur, curS, false)
  | fuel + 1, cur, acc, curS, hcurS, htailClean =>
    if hlt : cur < endPc then
      have hcurN : cur < p.numSlots := Nat.lt_of_lt_of_le hlt hend
      let op := p.getSlot cur
      let acc1 :=
        if hunp : mprot.test cur = false then
          rpoRewriteSlot acc cur (by rw [hszSlots]; omega) hunp curS (hcurS hlt)
        else acc
      have hspec1 : acc1.specState = acc.specState := by
        dsimp only [acc1]; split
        · unfold rpoRewriteSlot; dsimp only; split <;> rfl
        · rfl
      have htail1 : ∀ x, cur < x → x < endPc → acc1.specState.val x = spec.empty ∧ acc1.prog.getSlot x = p.getSlot x := by
        intro x hgt hxe
        refine ⟨by rw [hspec1]; exact (htailClean x hgt hxe).1, ?_⟩
        dsimp only [acc1]; split
        · unfold rpoRewriteSlot; dsimp only; split
          · exact (htailClean x hgt hxe).2
          · rw [PackedIrProg.getSlot_setSlot_ne _ cur x _ (by omega)]
            exact (htailClean x hgt hxe).2
        · exact (htailClean x hgt hxe).2
      let nextS := spec.transferOp p curS op
      let stride := op.slotSpan
      let nextPc := cur + stride
      if hterm : cfgOpIsTerminator op = true then
        -- Block terminator: record block exit `(cur, nextS)` (sound for non-call/non-exit!)
        (acc1, cur, nextS, true)
      else if hnextLt : nextPc < endPc then
        -- Interior sequential step `cur → nextPc` inside this block
        if hseqCond : isSeqTransferOp op = true ∧ flow.inDegOf nextPc = 1 ∧ p.isLeader nextPc = false then
          have hcurLtNext : cur < nextPc := by dsimp only [nextPc, stride]; have := slotSpan_pos op; omega
          have hnextClean := htail1 nextPc hcurLtNext hnextLt
          have hnextN : nextPc < p.numSlots := Nat.lt_of_lt_of_le hnextLt hend
          let acc2 := rpoStepSeqAcc hflow acc1 cur hcurN curS nextS (by rw [hspec1]; exact hcurS hlt)
            rfl hnextN hseqCond hnextClean
          walkRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc2 nextS
            (fun _ => by
              dsimp only [acc2, rpoStepSeqAcc]
              rw [rpoSetSpecState_specState_val]
              simp [nextPc, stride, op])
            (fun x hgx hxe => by
              have hne : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by dsimp only [nextPc, stride, op] at hgx; omega)
              refine ⟨?_, (htail1 x (by omega) hxe).2⟩
              dsimp only [acc2, rpoStepSeqAcc]
              rw [rpoSetSpecState_specState_val]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact (htail1 x (by omega) hxe).1)
        else
          have hcurLtNext : cur < nextPc := by
            dsimp only [nextPc, stride]; have := slotSpan_pos op; omega
          walkRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc1 spec.empty
            (fun _ => (htail1 nextPc hcurLtNext hnextLt).1)
            (fun x hgx hxe => htail1 x (by omega) hxe)
      else
        -- Reached `endPc` via fallthrough op at `cur`
        (acc1, cur, nextS, true)
    else
      (acc, cur, curS, false)

/-- Proof that `walkRpoBlockLoop` preserves `specState` and `prog` outside `[cur, endPc)` and
    produces a valid exit `(exitPc, outS)` whenever `hasExit = true`. -/
private theorem walkRpoBlockLoop_spec (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (fuel cur : Nat) (acc : RpoAcc spec p cfg flow mprot) (curS : spec.State)
      (hcurS : cur < endPc → acc.specState.val cur = curS)
      (htailClean : ∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x),
      let r := walkRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel cur acc curS hcurS htailClean
      (∀ x, (x < cur ∨ endPc ≤ x) → r.1.specState.val x = acc.specState.val x ∧ r.1.prog.getSlot x = acc.prog.getSlot x) ∧
      (r.2.2.2 = true →
        r.2.1 < p.numSlots ∧
        ∀ sys st st', RegsWf st.vm → spec.holds p (r.1.specState.val r.2.1) st.vm → st.vm.pc = r.2.1 →
          (∀ tgt, p.getSlot r.2.1 ≠ .callImm tgt) →
          (∀ h, p.getSlot r.2.1 ≠ .callSyscall h) →
          (∀ r', p.getSlot r.2.1 ≠ .callReg r') →
          p.getSlot r.2.1 ≠ .exit →
          (stepOpView p sys (p.getSlot r.2.1) st false = .cont st' → spec.holds p r.2.2.1 st'.vm) ∧
          (∀ e sv, stepOpView p sys (p.getSlot r.2.1) st false = .contSpan e st' sv → spec.holds p r.2.2.1 st'.vm)) ∧
      r.1.blkOut = acc.blkOut ∧ r.1.blkExitPc = acc.blkExitPc
  | 0, _, _, _, _, _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), rfl, rfl⟩
  | fuel + 1, cur, acc, curS, hcurS, htailClean => by
    unfold walkRpoBlockLoop
    split
    · rename_i hlt
      dsimp only
      let acc1 := if hunp : mprot.test cur = false then
        rpoRewriteSlot acc cur (by rw [hszSlots]; omega) hunp curS (hcurS hlt) else acc
      have hspec1 : acc1.specState = acc.specState := by
        dsimp only [acc1]; split
        · unfold rpoRewriteSlot; dsimp only; split <;> rfl
        · rfl
      have hblk1 : acc1.blkOut = acc.blkOut ∧ acc1.blkExitPc = acc.blkExitPc := by
        dsimp only [acc1]; split
        · unfold rpoRewriteSlot; dsimp only; split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hget1 : ∀ x, x ≠ cur → acc1.prog.getSlot x = acc.prog.getSlot x := fun x hne => by
        dsimp only [acc1]; split
        · unfold rpoRewriteSlot; dsimp only; split
          · rfl
          · exact PackedIrProg.getSlot_setSlot_ne _ cur x _ (Ne.symm hne)
        · rfl
      split
      · -- Terminator
        refine ⟨fun x hx => ⟨by rw [hspec1], hget1 x (by omega)⟩, fun _ => ?_, hblk1.1, hblk1.2⟩
        refine ⟨Nat.lt_of_lt_of_le hlt hend, fun sys st st' hwf hs hpc hni hns hnr hnx => ?_⟩
        rw [hspec1, hcurS hlt] at hs
        have htr := spec.transfer_sound p sys curS st st' hwf hs
          (by rw [hpc]; exact hni) (by rw [hpc]; exact hns)
          (by rw [hpc]; exact hnr) (by rw [hpc]; exact hnx)
        rw [hpc] at htr; exact htr
      · split
        · rename_i hnterm hnextLt
          split
          · rename_i hseqCond
            have hcurLtNext : cur < cur + (p.getSlot cur).slotSpan := by have := slotSpan_pos (p.getSlot cur); omega
            have hnextClean : acc1.specState.val (cur + (p.getSlot cur).slotSpan) = spec.empty ∧
                acc1.prog.getSlot (cur + (p.getSlot cur).slotSpan) = p.getSlot (cur + (p.getSlot cur).slotSpan) :=
              ⟨by rw [hspec1]; exact (htailClean _ hcurLtNext hnextLt).1,
               by rw [hget1 _ (by omega)]; exact (htailClean _ hcurLtNext hnextLt).2⟩
            let acc2 := rpoStepSeqAcc hflow acc1 cur (Nat.lt_of_lt_of_le hlt hend) curS
              (spec.transferOp p curS (p.getSlot cur))
              (by rw [hspec1]; exact hcurS hlt) rfl (Nat.lt_of_lt_of_le hnextLt hend) hseqCond hnextClean
            have ih := walkRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hend fuel
              (cur + (p.getSlot cur).slotSpan) acc2 (spec.transferOp p curS (p.getSlot cur))
              (fun _ => by dsimp only [acc2, rpoStepSeqAcc]; rw [rpoSetSpecState_specState_val]; simp)
              (fun x hgx hxe => by
                have hne : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
                refine ⟨?_, by dsimp only [acc2, rpoStepSeqAcc, rpoSetSpecState]; rw [hget1 x (by omega)]; exact (htailClean x (by omega) hxe).2⟩
                dsimp only [acc2, rpoStepSeqAcc]
                rw [rpoSetSpecState_specState_val]
                simp only [hne, Bool.false_eq_true, ↓reduceIte, hspec1]
                exact (htailClean x (by omega) hxe).1)
            refine ⟨fun x hx => ?_, ih.2.1, ih.2.2.1.trans hblk1.1, ih.2.2.2.trans hblk1.2⟩
            have hx2 : x < cur + (p.getSlot cur).slotSpan ∨ endPc ≤ x := by omega
            have h1 := ih.1 x hx2
            have hneN : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
            refine ⟨?_, ?_⟩
            · rw [h1.1]; dsimp only [acc2, rpoStepSeqAcc]
              rw [rpoSetSpecState_specState_val]
              simp only [hneN, Bool.false_eq_true, ↓reduceIte, hspec1]
            · rw [h1.2]; dsimp only [acc2, rpoStepSeqAcc, rpoSetSpecState]; exact hget1 x (by omega)
          · have hcurLtNext : cur < cur + (p.getSlot cur).slotSpan := by
              have := slotSpan_pos (p.getSlot cur); omega
            have ih := walkRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hend fuel
              (cur + (p.getSlot cur).slotSpan) acc1 spec.empty
              (fun _ => by rw [hspec1]; exact (htailClean _ hcurLtNext hnextLt).1)
              (fun x hgx hxe => ⟨by rw [hspec1]; exact (htailClean x (by omega) hxe).1,
                by rw [hget1 x (by omega)]; exact (htailClean x (by omega) hxe).2⟩)
            refine ⟨fun x hx => ?_, ih.2.1, ih.2.2.1.trans hblk1.1, ih.2.2.2.trans hblk1.2⟩
            have h1 := ih.1 x (by omega)
            exact ⟨by rw [h1.1, hspec1], by rw [h1.2]; exact hget1 x (by omega)⟩
        · -- Fallthrough to `endPc`
          refine ⟨fun x hx => ⟨by rw [hspec1], hget1 x (by omega)⟩, fun _ => ?_, hblk1.1, hblk1.2⟩
          refine ⟨Nat.lt_of_lt_of_le hlt hend, fun sys st st' hwf hs hpc hni hns hnr hnx => ?_⟩
          rw [hspec1, hcurS hlt] at hs
          have htr := spec.transfer_sound p sys curS st st' hwf hs
            (by rw [hpc]; exact hni) (by rw [hpc]; exact hns)
            (by rw [hpc]; exact hnr) (by rw [hpc]; exact hnx)
          rw [hpc] at htr; exact htr
    · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), rfl, rfl⟩

/-- Process blocks in `cfg.rpoOrder` left-to-right, maintaining clean unvisited block ranges via `vis`. -/
private def rpoBlocksLoop (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (hsmall : p.numSlots < 2 ^ 32)
    (hblkWf : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
      ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
        cfg.blockEnd[b]!.toNat ≤ p.numSlots ∧ p.isLeader cfg.blockStart[b]!.toNat = true)
    (hdisj : ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨ cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat) :
    ∀ (_rem _rpoIdx : Nat) (acc : RpoAcc spec p cfg flow mprot) (vis : BitSet),
      acc.blkOut.size = cfg.numBlocks →
      acc.blkExitPc.size = cfg.numBlocks →
      vis.bytes.size = (cfg.numBlocks + 7) / 8 →
      (∀ b < cfg.numBlocks, vis.test b = false →
        ∀ x, cfg.blockStart[b]!.toNat ≤ x → x < cfg.blockEnd[b]!.toNat →
          acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
      RpoAcc spec p cfg flow mprot
  | 0, _, acc, _, _, _, _, _ => acc
  | rem + 1, rpoIdx, acc, vis, hbOutSz, hbExitSz, hvisSz, hunvis =>
    if hrpo : rpoIdx < cfg.rpoOrder.size then
      let b := cfg.rpoOrder[rpoIdx]!.toNat
      if hbv : b < cfg.numBlocks ∧ vis.test b = false then
        let hb := hbv.1
        have hbw := hblkWf.2.2 b hb
        let startPc := cfg.blockStart[b]!.toNat
        let endPc := cfg.blockEnd[b]!.toNat
        have hcleanBlk := hunvis b hb hbv.2
        -- Compute block-entry abstract state `inS` via `ExactFlow` (`inDeg == 1` or `inDeg == 2` diamond meet)
        let accEntry :
            { t : RpoAcc spec p cfg flow mprot × spec.State //
              t.1.specState.val startPc = t.2 ∧
              (∀ x, x ≠ startPc → t.1.specState.val x = acc.specState.val x) ∧
              t.1.prog = acc.prog ∧ t.1.blkOut = acc.blkOut ∧ t.1.blkExitPc = acc.blkExitPc } :=
          if hcross : flow.hasCallReg = false ∧ b < 2 ^ 32 ∧ cfg.blockOfPc startPc = b.toUInt32 ∧ b.toUInt32 ≠ noBlockId then
            have hbu : b.toUInt32.toNat = b := by
              simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcross.2.1]
            if hd1 : flow.inDegOf startPc = 1 then
              let p0Pc := (flow.predPc0Of b).toNat
              let pb0 := (findEnclosingBlock cfg p0Pc).toNat
              if hp0ok : pb0 < acc.blkExitPc.size ∧ acc.blkExitPc[pb0]! ≠ noBlockId ∧
                  acc.blkExitPc[pb0]!.toNat = p0Pc ∧ p0Pc ≠ startPc then
                let s0 := acc.blkOut[pb0]!
                have hb0 := acc.inv.exitSound pb0 hp0ok.1 hp0ok.2.1
                let acc' := rpoSetSpecState acc startPc s0 (hcleanBlk startPc (Nat.le_refl _) hbw.1).1
                  (fun hbar => by rw [hd1] at hbar; exact absurd hbar (by decide))
                  (fun hcr _ => by rw [hcross.1] at hcr; cases hcr)
                  (fun q hq hedge sys st st' hwf hs hpc => by
                    have hqeq : q = p0Pc := by
                      have := hflow.edgeBlk1 hsmall q hq startPc (by omega) hedge hd1 b.toUInt32
                        hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb)
                        (by rw [hbu])
                      rw [hbu] at this; exact this
                    have hqex : acc.blkExitPc[pb0]!.toNat = q := hp0ok.2.2.1.trans hqeq.symm
                    have hnoCall : (∀ t, p.getSlot q ≠ .callImm t) ∧ (∀ h, p.getSlot q ≠ .callSyscall h) ∧
                        (∀ r, p.getSlot q ≠ .callReg r) ∧ p.getSlot q ≠ .exit := by
                      cases hop : p.getSlot q <;> simp [HasFlowEdge, hop] at hedge
                      all_goals exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                    have hstep := hb0.2.2 sys st st' hwf (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                      (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                      (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                    exact ⟨fun h _ => hstep.1 (hqex.symm ▸ h), fun e sv h _ => hstep.2 e sv (hqex.symm ▸ h)⟩)
                  (fun q hq hedge => by
                    have hqeq := hflow.edgeBlk1 hsmall q hq startPc (by omega) hedge hd1 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqeq; omega)
                  (hcleanBlk startPc (Nat.le_refl _) hbw.1).2
                ⟨(acc', s0), by dsimp only [acc']; rw [rpoSetSpecState_specState_val]; simp,
                  fun x hne => by dsimp only [acc']; rw [rpoSetSpecState_specState_val, beq_false_of_ne hne]; rfl, rfl, rfl, rfl⟩
              else
                ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
            else if hd2 : flow.inDegOf startPc = 2 then
              let p0Pc := (flow.predPc0Of b).toNat
              let p1Pc := (flow.predPc1Of b).toNat
              let pb0 := (findEnclosingBlock cfg p0Pc).toNat
              let pb1 := (findEnclosingBlock cfg p1Pc).toNat
              if hdiam : pb0 < acc.blkExitPc.size ∧ acc.blkExitPc[pb0]! ≠ noBlockId ∧
                  acc.blkExitPc[pb0]!.toNat = p0Pc ∧ p0Pc ≠ startPc ∧
                  pb1 < acc.blkExitPc.size ∧ acc.blkExitPc[pb1]! ≠ noBlockId ∧
                  acc.blkExitPc[pb1]!.toNat = p1Pc ∧ p1Pc ≠ startPc then
                let sMeet := spec.meet acc.blkOut[pb0]! acc.blkOut[pb1]!
                have hb0 := acc.inv.exitSound pb0 hdiam.1 hdiam.2.1
                have hb1 := acc.inv.exitSound pb1 hdiam.2.2.2.2.1 hdiam.2.2.2.2.2.1
                let acc' := rpoSetSpecState acc startPc sMeet (hcleanBlk startPc (Nat.le_refl _) hbw.1).1
                  (fun hbar => by rw [hd2] at hbar; exact absurd hbar (by decide))
                  (fun hcr _ => by rw [hcross.1] at hcr; cases hcr)
                  (fun q hq hedge sys st st' hwf hs hpc => by
                    have hqor := hflow.edgeBlk2 hsmall q hq startPc (by omega) hedge hd2 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqor
                    have hnoCall : (∀ t, p.getSlot q ≠ .callImm t) ∧ (∀ h, p.getSlot q ≠ .callSyscall h) ∧
                        (∀ r, p.getSlot q ≠ .callReg r) ∧ p.getSlot q ≠ .exit := by
                      cases hop : p.getSlot q <;> simp [HasFlowEdge, hop] at hedge
                      all_goals exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                    rcases hqor with hq0 | hq1
                    · have hqex : acc.blkExitPc[pb0]!.toNat = q := hdiam.2.2.1.trans hq0.symm
                      have hstep := hb0.2.2 sys st st' hwf (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                        (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                        (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                      exact ⟨fun h _ => spec.meet_left p _ _ _ (hstep.1 (hqex.symm ▸ h)),
                             fun e sv h _ => spec.meet_left p _ _ _ (hstep.2 e sv (hqex.symm ▸ h))⟩
                    · have hqex : acc.blkExitPc[pb1]!.toNat = q := hdiam.2.2.2.2.2.2.1.trans hq1.symm
                      have hstep := hb1.2.2 sys st st' hwf (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                        (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                        (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                      exact ⟨fun h _ => spec.meet_right p _ _ _ (hstep.1 (hqex.symm ▸ h)),
                             fun e sv h _ => spec.meet_right p _ _ _ (hstep.2 e sv (hqex.symm ▸ h))⟩)
                  (fun q hq hedge => by
                    have hqor := hflow.edgeBlk2 hsmall q hq startPc (by omega) hedge hd2 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqor; rcases hqor with hq0 | hq1 <;> omega)
                  (hcleanBlk startPc (Nat.le_refl _) hbw.1).2
                ⟨(acc', sMeet), by dsimp only [acc']; rw [rpoSetSpecState_specState_val]; simp,
                  fun x hne => by dsimp only [acc']; rw [rpoSetSpecState_specState_val, beq_false_of_ne hne]; rfl, rfl, rfl, rfl⟩
              else
                ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
            else
              ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
          else
            ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
        let walkRes :=
          walkRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hbw.2.1
            (endPc - startPc) startPc accEntry.1.1 accEntry.1.2
            (fun _ => accEntry.2.1)
            (fun x hgt hxe => by
              rw [accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
              exact hcleanBlk x (by omega) hxe)
        have hWspec := walkRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hbw.2.1
          (endPc - startPc) startPc accEntry.1.1 accEntry.1.2
          (fun _ => accEntry.2.1)
          (fun x hgt hxe => by
            rw [accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
            exact hcleanBlk x (by omega) hxe)
        have hWszOut : walkRes.1.blkOut.size = cfg.numBlocks := by
          dsimp only [walkRes]; rw [hWspec.2.2.1, accEntry.2.2.2.2.1]; exact hbOutSz
        have hWszExit : walkRes.1.blkExitPc.size = cfg.numBlocks := by
          dsimp only [walkRes]; rw [hWspec.2.2.2, accEntry.2.2.2.2.2]; exact hbExitSz
        let accFinal :=
          if hex : walkRes.2.2.2 = true ∧ b < walkRes.1.blkOut.size ∧ b < walkRes.1.blkExitPc.size then
            have hexS := hWspec.2.1 hex.1
            rpoRecordExit walkRes.1 b walkRes.2.1 walkRes.2.2.1 hex.2.1 hex.2.2 hexS.1
              (by
                have hlt32 : walkRes.2.1 < 2 ^ 32 := Nat.lt_trans hexS.1 hsmall
                simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32])
              hexS.2
          else walkRes.1
        let vis' := vis.set b
        rpoBlocksLoop spec p cfg flow hflow mprot hszSlots hsmall hblkWf hdisj rem (rpoIdx + 1)
          accFinal vis'
          (by dsimp only [accFinal]; split
              · unfold rpoRecordExit; rw [array_set_bang_size, hWszOut]
              · exact hWszOut)
          (by dsimp only [accFinal]; split
              · unfold rpoRecordExit; rw [array_set_bang_size, hWszExit]
              · exact hWszExit)
          (by rw [BitSet.size_set]; exact hvisSz)
          (fun b' hb' hvis' x hxs hxe => by
            have hneb : b' ≠ b := fun heq => by
              subst heq
              have ht := BitSet.test_set_self vis b (by omega)
              rw [ht] at hvis'; cases hvis'
            have hvis0 : vis.test b' = false := by
              rwa [BitSet.test_set_ne vis b b' (Ne.symm hneb)] at hvis'
            have hdisj' := hdisj b b' hb hb' (Ne.symm hneb)
            have hxout : x < startPc ∨ endPc ≤ x := by omega
            have hax := hWspec.1 x hxout
            have hrecEq : accFinal.specState.val x = walkRes.1.specState.val x ∧ accFinal.prog.getSlot x = walkRes.1.prog.getSlot x := by
              dsimp only [accFinal]; split <;> exact ⟨rfl, rfl⟩
            rw [hrecEq.1, hrecEq.2]
            dsimp only [walkRes]
            rw [hax.1, hax.2, accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
            exact hunvis b' hb' hvis0 x hxs hxe)
      else
        rpoBlocksLoop spec p cfg flow hflow mprot hszSlots hsmall hblkWf hdisj rem (rpoIdx + 1)
          acc vis hbOutSz hbExitSz hvisSz hunvis
    else
      acc

private theorem array_push_get!_lt {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get! {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

private theorem array_back!_eq {α : Type} [Inhabited α] (a : Array α) :
    a.back! = a[a.size - 1]! := rfl

private theorem stepOpView_ofInsn_cold_step (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepOpView_nonCall_preserves_frames_and_cold (p : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) {st st' : PackedIrState} (hcold : st.coldMidBlock = false)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      nextSt.coldMidBlock = false → nextSt.vm.frames = st.vm.frames →
      (stepMacroCond st cost oocPc nextSt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro cost oocPc nextSt hnc hnf
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact ⟨hnc, hnf⟩
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact ⟨hnc, hnf⟩
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], rfl⟩
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact ⟨by simp, rfl⟩
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]; exact hmc (by simp) rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; exact ⟨rfl, rfl⟩
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc hcold rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc hcold rfl
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc hcold rfl
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc rfl rfl
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact hmc rfl rfl
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact ⟨hcold, rfl⟩
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (e : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold p st ra rb npc = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
          (stepWinStorePairCold p st ra rb npc = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)),
                             fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h))⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
        · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩
      · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩

/-- Scan one basic block `[cur, endPc)` for outgoing CFG edges `(succ0, succ1, calleeBlk)` only,
    skipping all `opUseDefMasks`, `genMask`/`killMask`, `predCount`/`singlePred`, and liveness work. -/
private def scanOneBlockSuccOnly (p : PackedIrProg) (p2b : ByteArray) :
    Nat → Nat → Nat → UInt32 × UInt32 × UInt32
  | 0, _, endPc =>
    let off := 4 * endPc
    (if off + 4 ≤ p2b.size then readU32LE p2b off else noBlockId, noBlockId, noBlockId)
  | fuel + 1, cur, endPc =>
    if cur < endPc then
      let op := p.getSlot cur
      let stride := cfgOpStride op
      let nextPc := cur + stride
      let lookup (pc : Nat) : UInt32 :=
        let off := 4 * pc
        if off + 4 ≤ p2b.size then readU32LE p2b off else noBlockId
      match op with
      | .ja off => (lookup (jumpTargetPc cur off), noBlockId, noBlockId)
      | .jcc64Imm _ _ off _ | .jcc32Imm _ _ off _
      | .jcc64Reg _ _ _ off | .jcc32Reg _ _ _ off =>
        let s0 := lookup (jumpTargetPc cur off)
        let ft := lookup nextPc
        (s0, if ft == s0 then noBlockId else ft, noBlockId)
      | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
        let s0 := lookup (jumpTargetPc (cur + 1) brOff)
        let ft := lookup nextPc
        (s0, if ft == s0 then noBlockId else ft, noBlockId)
      | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ arg1 =>
        let off := Int16.ofUInt16 arg1.toUInt16
        let tgt := ((cur : Int) + (stride : Int) + off.toInt).toNat
        let s0 := lookup tgt
        let ft := lookup nextPc
        (s0, if ft == s0 then noBlockId else ft, noBlockId)
      | .callImm tgt => (lookup nextPc, noBlockId, lookup tgt.toNat)
      | .callSyscall _ | .callReg _ => (lookup nextPc, noBlockId, noBlockId)
      | .exit => (noBlockId, noBlockId, noBlockId)
      | _ => scanOneBlockSuccOnly p p2b fuel nextPc endPc
    else
      let off := 4 * endPc
      (if off + 4 ≤ p2b.size then readU32LE p2b off else noBlockId, noBlockId, noBlockId)

/-- Iterative explicit-stack RPO over `0 .. numBlocks - 1` for `buildFastCfgNoLiveness`. -/
private def computeRpoOrderFast (numBlocks : Nat) (entryBlk : UInt32)
    (succ0 succ1 calleeBlk : Array UInt32) : Array UInt32 :=
  if numBlocks == 0 then #[]
  else
    Id.run do
      let mut vis := BitSet.empty numBlocks
      let mut post : Array UInt32 := Array.mkEmpty numBlocks
      let mut stack : Array UInt32 := Array.mkEmpty (min numBlocks 64 + 16)
      let runRoot (root : Nat) (visIn : BitSet) (postIn stackIn : Array UInt32) :
          BitSet × Array UInt32 × Array UInt32 := Id.run do
        if root ≥ numBlocks || visIn.test root then
          return (visIn, postIn, stackIn)
        let mut v := visIn.set root
        let mut po := postIn
        let mut st := stackIn.push (root.toUInt32 <<< 1)
        let mut fuel := 2 * numBlocks + 4
        while !st.isEmpty && fuel > 0 do
          fuel := fuel - 1
          let top := st.back!
          st := st.pop
          let bid := (top >>> 1).toNat
          if (top &&& 1) == 1 then
            po := po.push bid.toUInt32
          else
            st := st.push (top ||| 1)
            let cb := if bid < calleeBlk.size then calleeBlk[bid]! else noBlockId
            if cb != noBlockId && cb.toNat < numBlocks && !v.test cb.toNat then
              v := v.set cb.toNat
              st := st.push (cb <<< 1)
            let s1 := if bid < succ1.size then succ1[bid]! else noBlockId
            if s1 != noBlockId && s1.toNat < numBlocks && !v.test s1.toNat then
              v := v.set s1.toNat
              st := st.push (s1 <<< 1)
            let s0 := if bid < succ0.size then succ0[bid]! else noBlockId
            if s0 != noBlockId && s0.toNat < numBlocks && !v.test s0.toNat then
              v := v.set s0.toNat
              st := st.push (s0 <<< 1)
        return (v, po, st)
      if entryBlk != noBlockId && entryBlk.toNat < numBlocks then
        let (v', po', st') := runRoot entryBlk.toNat vis post stack
        vis := v'; post := po'; stack := st'
      for b in [0 : numBlocks] do
        if !vis.test b then
          let (v', po', st') := runRoot b vis post stack
          vis := v'; post := po'; stack := st'
      return post.reverse

/-- Build lightweight `CfgSummary` (block bounds + `pcToBlock` + `rpoOrder` ONLY, skipping all
    `opUseDefMasks`, `genMask`/`killMask`, `predCount`/`singlePred`, and iterative liveness).
    Shares `partitionBlocksLoop` definitionally with `buildCfgSummary`, so `blocks_wf` and
    `blocks_disjoint` transfer by `rfl`! -/
private def buildFastCfgNoLiveness (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop p n 0 #[] #[] (zeroByteArray (4 * n))
  let numBlocks := starts.size
  let entryBlk : UInt32 :=
    let off := 4 * p.entryPc
    if off + 4 ≤ p2b.size then readU32LE p2b off else noBlockId
  let (succ0, succ1, calleeBlk) := Id.run do
    let mut s0Arr := Array.replicate numBlocks noBlockId
    let mut s1Arr := Array.replicate numBlocks noBlockId
    let mut cbArr := Array.replicate numBlocks noBlockId
    for b in [0 : numBlocks] do
      let sp := starts[b]!.toNat
      let ep := ends[b]!.toNat
      let (s0, s1, cb) := scanOneBlockSuccOnly p p2b (ep - sp) sp ep
      s0Arr := s0Arr.set! b s0
      s1Arr := s1Arr.set! b s1
      cbArr := cbArr.set! b cb
    return (s0Arr, s1Arr, cbArr)
  let rpoOrder := computeRpoOrderFast numBlocks entryBlk succ0 succ1 calleeBlk
  { numBlocks        := numBlocks
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := p2b
    rpoOrder         := rpoOrder
    predCount        := ByteArray.empty
    singlePred       := ByteArray.empty
    liveIn           := ByteArray.empty
    liveOut          := ByteArray.empty
    hasInternalCalls := false
    hasSyscalls      := false
    hasCallReg       := false }

/-- Partition leader basic-block bounds only (used by standalone `frameAndWindowRcePass` with zero
    edge scan, zero RPO DFS, and zero liveness fixpoint). -/
private def buildBlockBoundsOnly (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop p n 0 #[] #[] (zeroByteArray (4 * n))
  { numBlocks        := starts.size
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := p2b
    rpoOrder         := #[]
    predCount        := ByteArray.empty
    singlePred       := ByteArray.empty
    liveIn           := ByteArray.empty
    liveOut          := ByteArray.empty
    hasInternalCalls := false
    hasSyscalls      := false
    hasCallReg       := false }

private theorem buildFastCfgNoLiveness_blocks_wf (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildFastCfgNoLiveness p
    cfg.blockStart.size = cfg.numBlocks ∧
    cfg.blockEnd.size = cfg.numBlocks ∧
    cfg.pcToBlock.size = 4 * p.numSlots ∧
    ∀ i, i < cfg.numBlocks →
      cfg.blockStart[i]!.toNat < cfg.blockEnd[i]!.toNat ∧
      cfg.blockEnd[i]!.toNat ≤ p.numSlots ∧
      p.isLeader cfg.blockStart[i]!.toNat = true :=
  buildCfgSummary_blocks_wf p hsmall

private theorem buildFastCfgNoLiveness_blocks_disjoint (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildFastCfgNoLiveness p
    ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨
      cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat :=
  buildCfgSummary_blocks_disjoint p hsmall

/-- Run a verified `RpoDataflowSpec` pass over `p` reusing pre-computed `(cfg, flow, mprot)`. -/
private def runRpoAccWith (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) (hsmall : p.numSlots < 2 ^ 32)
    (hblkWf : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
      ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
        cfg.blockEnd[b]!.toNat ≤ p.numSlots ∧ p.isLeader cfg.blockStart[b]!.toNat = true)
    (hdisj : ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨ cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat) :
    RpoAcc spec p cfg flow mprot :=
  let initAcc : RpoAcc spec p cfg flow mprot := {
    prog := p
    blkOut := Array.replicate cfg.numBlocks spec.empty
    blkExitPc := Array.replicate cfg.numBlocks noBlockId
    specState := Ghost.mk (fun _ => spec.empty)
    inv := {
      hdr := ProgHeaderEq.refl p
      emptyEq := fun _ => rfl
      macroTails := fun _ _ => rfl
      slotRewritten := fun _ _ => Or.inl rfl
      barrierEmpty := fun _ _ _ => by rw [Ghost.val_mk]
      callRegEmpty := fun _ _ _ _ => by rw [Ghost.val_mk]
      edgePres := fun _ _ _ _ _ _ _ _ _ _ _ => by
        rw [Ghost.val_mk]; exact ⟨fun _ _ => spec.holds_empty _ _, fun _ _ _ _ => spec.holds_empty _ _⟩
      exitSound := fun b hb hne => by
        rw [getElem!_pos _ b hb, Array.getElem_replicate] at hne
        exact absurd rfl hne
    }
  }
  rpoBlocksLoop spec p cfg flow hflow mprot hsz hsmall hblkWf hdisj
    cfg.rpoOrder.size 0 initAcc (BitSet.empty cfg.numBlocks)
    (Array.size_replicate) (Array.size_replicate) (zeroByteArray_size _)
    (fun _ _ _ _ _ _ => ⟨by rw [Ghost.val_mk], rfl⟩)

/-- Run a verified `RpoDataflowSpec` pass over `p`, returning the final `RpoAcc` (erased `Prop` certificate). -/
private def runRpoAcc (spec : RpoDataflowSpec) (p : PackedIrProg)
    (hsz : p.slots.size = 16 * p.numSlots) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildFastCfgNoLiveness p
    let flow := buildExactFlow p cfg
    let mprot := buildMacroProtected p
    RpoAcc spec p cfg flow mprot :=
  let cfg := buildFastCfgNoLiveness p
  let flow := buildExactFlow p cfg
  let hflow := buildExactFlow_sound p cfg
  let mprot := buildMacroProtected p
  let hbw := buildFastCfgNoLiveness_blocks_wf p hsmall
  let hdisj := buildFastCfgNoLiveness_blocks_disjoint p hsmall
  runRpoAccWith spec p cfg flow hflow mprot hsz hsmall ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj

/-- Execute a `RpoDataflowSpec` pass on `p : PackedIrProg`. -/
def runRpoDataflowPass (spec : RpoDataflowSpec) (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32 then
    (runRpoAcc spec p h.1 h.2).prog
  else p

private theorem runRpoDataflowPass_hdr (spec : RpoDataflowSpec) (p : PackedIrProg) :
    ProgHeaderEq (runRpoDataflowPass spec p) p := by
  unfold runRpoDataflowPass
  split
  · exact (runRpoAcc spec p _ _).inv.hdr
  · exact ProgHeaderEq.refl p

/-- Universal soundness of any `RpoAcc` certificate with respect to `(cfg, flow, mprot)`. -/
private theorem rpoAcc_sound (spec : RpoDataflowSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hmprot : MacroProtectedSpec p mprot) (hsz : p.slots.size = 16 * p.numSlots)
    (acc : RpoAcc spec p cfg flow mprot)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState)
    (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel acc.prog sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
      let p' := acc.prog
      have hinv := acc.inv
      let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
        st1 = st2 ∧
        RegsWf st2.vm ∧
        (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
          spec.holds p (acc.specState.val st2.vm.pc) st2.vm) ∧
        (st2.coldMidBlock = true → flow.hasCallReg = true) ∧
        (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
          acc.specState.val st2.vm.frames[i]!.returnPc = spec.empty)
      apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
      · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
        subst hstEq
        unfold stepPackedIr
        rw [hinv.hdr.numSlots_eq, hinv.hdr.isLeader_eq, hinv.emptyEq,
            hinv.hdr.version_eq, hinv.hdr.rawText_eq]
        split
        · exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · rename_i hcu hpcGe
            have hpcLt : st.vm.pc < p.numSlots := by omega
            split
            · -- Cold mid-block `rawText` execution
              rename_i hcoldCond
              have hcoldT : st.coldMidBlock = true := by
                simp only [Bool.and_eq_true] at hcoldCond; exact hcoldCond.1
              have hcr : flow.hasCallReg = true := hcrImp hcoldT
              split
              · exact ⟨rfl, rfl⟩
              · cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
                | error _ => exact ⟨rfl, rfl⟩
                | ok insn =>
                  have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                      stepOpView p sys (IrOpView.ofInsn insn) st true := by
                    apply stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true
                      hinv.hdr hinv.emptyEq
                    rintro ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩
                    cases insn <;> cases hmac
                  dsimp only
                  rw [hcongr]
                  cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
                  | halt c v => exact ⟨rfl, rfl⟩
                  | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                  | contSpan e st' sv =>
                    exact False.elim ((stepOpView_ofInsn_cold_step p sys hsys insn (st := st) (st' := st') hregs).2 e sv hres)
                  | cont st' =>
                    have hcoldStep := stepOpView_ofInsn_cold_step p sys hsys insn (st := st) (st' := st') hregs
                    have hregStep := stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) (st := st) (st' := st') true hregs
                    obtain ⟨hcold', hfrCase⟩ := hcoldStep.1 hres
                    refine ⟨rfl, hregStep.1 hres, fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
                    · have hlead : p.isLeader st'.vm.pc = true := by
                        rw [hcF] at hcold'
                        cases hl : p.isLeader st'.vm.pc
                        · rw [hl] at hcold'; cases hcold'
                        · rfl
                      rw [hinv.callRegEmpty hcr st'.vm.pc hlt' hlead]; exact spec.holds_empty p st'.vm
                    · rcases hfrCase with hfeq | ⟨hpos, hfpop⟩ | ⟨hcall, f, hfret, hfpush⟩
                      · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                      · rw [hfpop, Array.size_pop] at hi
                        rw [hfpop, array_pop_get! _ i hi] at hretLt ⊢
                        exact hframes i (by omega) hretLt
                      · rw [hfpush, Array.size_push] at hi
                        by_cases hilt : i < st.vm.frames.size
                        · have hgetLt : (st.vm.frames.push f)[i]! = st.vm.frames[i]! := by
                            rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hilt,
                                getElem!_pos _ i hilt]
                          rw [hfpush, hgetLt] at hretLt ⊢
                          exact hframes i hilt hretLt
                        · have hieq : i = st.vm.frames.size := by omega
                          subst hieq
                          have hgetEq : (st.vm.frames.push f)[st.vm.frames.size]! = f := by
                            rw [getElem!_pos _ st.vm.frames.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
                          rw [hfpush, hgetEq, hfret] at hretLt ⊢
                          have hraw := decodeAtWithMode_call_rawOpcode p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                          have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                            unfold rawTextIsCallOpcode
                            simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
                            exact hraw.2
                          exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hflow.rawCallBarr st.vm.pc hpcLt hrawB hretLt)
            · -- Normal fast-path execution (`coldMidBlock := false`)
              rename_i hnotCold
              let st0 : PackedIrState := { st with coldMidBlock := false }
              have hholds0 : spec.holds p (acc.specState.val st.vm.pc) st.vm := by
                cases hc : st.coldMidBlock with
                | false => exact hholds hc hpcLt
                | true =>
                  have hlead : p.isLeader st.vm.pc = true := by
                    cases hl : p.isLeader st.vm.pc
                    · exfalso; apply hnotCold; simp [hc, hl]
                    · rfl
                  rw [hinv.callRegEmpty (hcrImp hc) st.vm.pc hpcLt hlead]
                  exact spec.holds_empty p st.vm
              have hmacroProt : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
                  p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
                  p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3) := fun hm => by
                have hmp := hmprot st.vm.pc hpcLt hm
                have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
                  by_cases hltq : q < p.numSlots
                  · exact hinv.macroTails q (hq hltq)
                  · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                    rw [hinv.hdr.slotsSz_eq]
                    have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                    simp [hge]
                exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩
              have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
                  stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
                rcases hinv.slotRewritten st.vm.pc hpcLt with heq | hrew
                · rw [heq]
                  exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false
                    hinv.hdr hinv.emptyEq hmacroProt
                · rw [hrew]
                  exact spec.rewrite_step p' p sys (acc.specState.val st.vm.pc) st0
                    hinv.hdr hinv.emptyEq hmacroProt hregs hholds0
              rw [hstepEq]
              have hregStep := fun st' => stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st0) (st' := st') false hregs
              cases hop : p.getSlot st.vm.pc with
              | callImm tgt =>
                cases hres : stepOpView p sys (.callImm tgt) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  injection hres with hst'; subst hst'
                  have hcb := hflow.callImmBarr st.vm.pc hpcLt tgt hop
                  refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                  · simp only [PackedIrState.clearWins] at hlt' ⊢
                    rw [hinv.barrierEmpty tgt.toNat hlt' (hcb.1 hlt')]; exact spec.holds_empty p _
                  · simp only [PackedIrState.clearWins, Array.size_push] at hi
                    dsimp only [st0] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · simp only [PackedIrState.clearWins] at hretLt ⊢
                      dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_lt _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      simp only [PackedIrState.clearWins] at hretLt ⊢
                      dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_eq] at hretLt ⊢
                      exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hcb.2 hretLt)
              | callSyscall hash =>
                cases hres : stepOpView p sys (.callSyscall hash) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  dsimp only [st0] at hres
                  cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } <;> (rw [hs] at hres; cases hres)
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  dsimp only [st0] at hres
                  cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                  | halt _ _ => rw [hs] at hres; cases hres
                  | cont vm' =>
                    rw [hs] at hres; injection hres with hst'; subst hst'
                    have hsw := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                    have hsb := hflow.callSysBarr st.vm.pc hpcLt hash hop
                    refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                    · simp only [PackedIrState.clearWins, hsw.2.1] at hlt' ⊢
                      rw [hinv.barrierEmpty (st.vm.pc + 1) hlt' (hsb hlt')]; exact spec.holds_empty p _
                    · simp only [PackedIrState.clearWins, hsw.2.2] at hi hretLt ⊢
                      exact hframes i hi hretLt
              | callReg r =>
                have hcr : flow.hasCallReg = true := by
                  cases hf : flow.hasCallReg with
                  | true => rfl
                  | false => exact absurd hop (hflow.noCallReg hf st.vm.pc hpcLt r)
                cases hres : stepOpView p sys (.callReg r) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  injection hres with hst'; subst hst'
                  have hrb := hflow.callRegBarr st.vm.pc hpcLt r hop
                  refine ⟨rfl, hreg', fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
                  · simp only [PackedIrState.clearWins] at hcF hlt' ⊢
                    dsimp only [st0] at hcF hlt' ⊢
                    have hlead : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8) = true := by
                      cases hl : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8)
                      · rw [hl] at hcF; cases hcF
                      · rfl
                    rw [hinv.callRegEmpty hcr _ hlt' hlead]; exact spec.holds_empty p _
                  · simp only [PackedIrState.clearWins, Array.size_push] at hi
                    dsimp only [st0] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · simp only [PackedIrState.clearWins] at hretLt ⊢
                      dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_lt _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      simp only [PackedIrState.clearWins] at hretLt ⊢
                      dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_eq] at hretLt ⊢
                      exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hrb hretLt)
              | exit =>
                cases hres : stepOpView p sys .exit st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView] at hres; split at hres <;> cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView] at hres
                  dsimp only [st0] at hres
                  split at hres
                  · rename_i hpos
                    injection hres with hst'; subst hst'
                    refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                    · simp only [PackedIrState.clearWins] at hlt' ⊢
                      rw [array_back!_eq] at hlt' ⊢
                      rw [hframes (st.vm.frames.size - 1) (by omega) hlt']
                      exact spec.holds_empty p _
                    · simp only [PackedIrState.clearWins, Array.size_pop] at hi
                      simp only [PackedIrState.clearWins] at hretLt ⊢
                      rw [array_pop_get! _ i hi] at hretLt ⊢
                      exact hframes i (by omega) hretLt
                  · cases hres
              | _ =>
                have hnoCall : (∀ t, p.getSlot st.vm.pc ≠ .callImm t) ∧
                    (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) ∧
                    (∀ r, p.getSlot st.vm.pc ≠ .callReg r) ∧ p.getSlot st.vm.pc ≠ .exit := by
                  rw [hop]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                cases hres : stepOpView p sys _ st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | cont st' =>
                  have hfc := stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc)
                    (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  have hedgeAll := stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl
                    hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  obtain ⟨hcF', hfrEq⟩ := hfc.1 (by rw [hop]; exact hres)
                  refine ⟨rfl, (hregStep st').1 (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩
                  · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.1 (by rw [hop]; exact hres)
                    exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hholds0 rfl).1
                      (by rw [hop]; exact hres) rfl
                  · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
                | contSpan e st' sv =>
                  have hfc := stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc)
                    (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  have hedgeAll := stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl
                    hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  obtain ⟨hcF', hfrEq⟩ := hfc.2 e sv (by rw [hop]; exact hres)
                  refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩, fun _ => rfl⟩
                  · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.2 e sv (by rw [hop]; exact hres)
                    exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hholds0 rfl).2 e sv
                      (by rw [hop]; exact hres) rfl
                  · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
      · -- Initial entry state satisfies `R`
        refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi _ => ?_⟩
        · rw [hentry.pc] at hlt ⊢
          rw [hinv.barrierEmpty p.entryPc hlt (hflow.entryBarr hlt)]
          exact spec.holds_empty p vm
        · rw [hentry.frames] at hi; simp at hi

/-- **Universal Soundness Compiler for `RpoDataflowSpec` (`mkRpoDataflowPass`):**
    Produces a zero-validator `VerifiedPackedPass packedSemantics.runFuel` active across every
    `PackedIrProg` (including `hasCallReg = true` via cold mid-block `rawText` soundness). -/
def mkRpoDataflowPass (spec : RpoDataflowSpec) : VerifiedPackedPass packedSemantics.runFuel where
  name       := spec.name
  run        := runRpoDataflowPass spec
  entryPc_eq := fun p => (runRpoDataflowPass_hdr spec p).entryPc_eq
  wf         := fun p hwf => (runRpoDataflowPass_hdr spec p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runRpoDataflowPass
    split
    · rename_i hcond
      exact rpoAcc_sound spec p (buildFastCfgNoLiveness p) (buildExactFlow p (buildFastCfgNoLiveness p))
        (buildExactFlow_sound p (buildFastCfgNoLiveness p)) (buildMacroProtected p)
        (buildMacroProtected_spec p) hcond.1 (runRpoAcc spec p hcond.1 hcond.2) sys hsys fuel vm hentry
    · exact OutcomeObsEq.refl _

theorem mkRpoDataflowPass_numSlots_eq (spec : RpoDataflowSpec) (p : PackedIrProg) :
    ((mkRpoDataflowPass spec).run p).numSlots = p.numSlots :=
  (runRpoDataflowPass_hdr spec p).numSlots_eq

/-! ## 3. Pass 1: `affineOriginsPass` (92-Byte Unboxed `OriginTable` with O(1) Active-Mask Clear, Cross-Block RPO + Diamond Meet) -/

@[inline] private def maskBit32 (i : Nat) : UInt32 :=
  (1 : UInt32) <<< i.toUInt32

private theorem maskBit32_getLsbD (i k : Nat) (hi : i < 32) (hk : k < 32) :
    (maskBit32 i).toBitVec.getLsbD k = decide (k = i) := by
  unfold maskBit32
  rw [UInt32.toBitVec_shiftLeft]
  have hi32 : (i.toUInt32.toBitVec % 32#32).toNat = i := by
    rw [BitVec.toNat_umod]
    change (i % 2 ^ 32) % 32 = i
    have : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt hi
  change ((1 : UInt32).toBitVec <<< (i.toUInt32.toBitVec % 32#32).toNat).getLsbD k = decide (k = i)
  rw [hi32, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < i
  · simp [hk, hlt, show k ≠ i by omega]
  · by_cases heq : k = i
    · subst heq; simp [hk]
    · simp [hk, hlt, heq]; omega

private theorem maskBit32_and_bne_zero_iff (m : UInt32) (i : Nat) (hi : i < 32) :
    ((m &&& maskBit32 i) != 0) = m.toBitVec.getLsbD i := by
  cases hb : m.toBitVec.getLsbD i with
  | false =>
    have h0 : m &&& maskBit32 i = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, maskBit32_getLsbD i k hi hk]
      by_cases he : k = i
      · subst he; simp [hb]
      · simp [he]
    rw [h0]; rfl
  | true =>
    have hne : m &&& maskBit32 i ≠ 0 := fun h0 => by
      have hg := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h0
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, maskBit32_getLsbD i i hi hi, hb] at hg
      simp at hg
    simp [bne_iff_ne, hne]

private theorem maskBit32_set_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m ||| maskBit32 i) &&& maskBit32 i) != 0) = true := by
  rw [maskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_or, BitVec.getLsbD_or,
      maskBit32_getLsbD i i hi hi]
  simp

private theorem maskBit32_clear_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m &&& ~~~maskBit32 i) &&& maskBit32 i) != 0) = false := by
  have hnot : (~~~maskBit32 i).toBitVec = ~~~(maskBit32 i).toBitVec := rfl
  rw [maskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and,
      hnot, BitVec.getLsbD_not, maskBit32_getLsbD i i hi hi]
  simp

private theorem maskBit32_set_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m ||| maskBit32 i) &&& maskBit32 j) != 0) = ((m &&& maskBit32 j) != 0) := by
  rw [maskBit32_and_bne_zero_iff _ j hj, maskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_or, BitVec.getLsbD_or, maskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne]

private theorem maskBit32_clear_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m &&& ~~~maskBit32 i) &&& maskBit32 j) != 0) = ((m &&& maskBit32 j) != 0) := by
  have hnot : (~~~maskBit32 i).toBitVec = ~~~(maskBit32 i).toBitVec := rfl
  rw [maskBit32_and_bne_zero_iff _ j hj, maskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_and, BitVec.getLsbD_and, hnot, BitVec.getLsbD_not,
      maskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne, hj]

private theorem readU32LE_writeU64LE_disjoint (buf : ByteArray) (off8 off4 : Nat) (v : UInt64)
    (hdisj : off8 + 8 ≤ off4 ∨ off4 + 4 ≤ off8) :
    readU32LE (writeU64LE buf off8 v) off4 = readU32LE buf off4 := by
  unfold writeU64LE readU32LE
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  repeat rw [writeBytesLE_get!_out buf off8 _ .b8 v (by omega)]

/-- Unboxed 92-byte (`11 × UInt64` + 4B `UInt32` active bitmask at byte 88) affine origin table.
    Word `r ∈ [0, 10]` stores `0` for none (or mask bit `r = 0`), or
    `delta.toUInt32.toUInt64 ||| ((root + 1).toUInt64 <<< 32)`. Clearing & empty-skip are O(1)! -/
abbrev OriginTable := ByteArray

private def emptyOriginTable : OriginTable := zeroByteArray 92

@[inline] private def originWord (t : OriginTable) (r : Nat) : UInt64 :=
  if r < 11 && (92 ≤ t.size && ((readU32LE t 88 &&& maskBit32 r) != 0)) then readU64LE t (8 * r) else 0

@[inline] private def originClear (t : OriginTable) : OriginTable :=
  if 92 ≤ t.size then (if readU32LE t 88 == 0 then t else writeU32LE t 88 0) else emptyOriginTable

@[inline] private def originValid (w : UInt64) : Bool :=
  let tag := (w >>> 32).toUInt8
  1 ≤ tag && tag ≤ 11

@[inline] private def originRoot (w : UInt64) : Reg :=
  (w >>> 32).toUInt8 - 1

@[inline] private def originDelta (w : UInt64) : Int32 :=
  Int32.ofUInt32 w.toUInt32

@[inline] private def packOrigin (root : Reg) (delta : Int32) : UInt64 :=
  delta.toUInt32.toUInt64 ||| ((root + 1).toUInt64 <<< 32)

@[inline] private def originSet (t : OriginTable) (r : Nat) (w : UInt64) : OriginTable :=
  if r < 11 && 92 ≤ t.size then
    let m := readU32LE t 88
    if w == 0 then
      if (m &&& maskBit32 r) == 0 then t
      else writeU32LE t 88 (m &&& ~~~maskBit32 r)
    else
      writeU32LE (writeU64LE t (8 * r) w) 88 (m ||| maskBit32 r)
  else t

private theorem originSet_size (t : OriginTable) (r : Nat) (w : UInt64) :
    (originSet t r w).size = t.size := by
  unfold originSet; split
  · dsimp only; split
    · split
      · rfl
      · exact writeU32LE_size _ _ _
    · rw [writeU32LE_size, writeU64LE_size]
  · rfl

private theorem originClear_size (t : OriginTable) : 92 ≤ (originClear t).size := by
  unfold originClear; split
  · split
    · assumption
    · rw [writeU32LE_size]; assumption
  · unfold emptyOriginTable; rw [zeroByteArray_size]; omega

private theorem originWord_empty (r : Nat) : originWord emptyOriginTable r = 0 := by
  unfold originWord emptyOriginTable
  rw [readU32LE_zeroByteArray 92 88]
  have hz : ((0 : UInt32) &&& maskBit32 r) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem originWord_mask_zero (t : OriginTable) (hm : readU32LE t 88 = 0) (r : Nat) :
    originWord t r = 0 := by
  unfold originWord; rw [hm]
  have hz : ((0 : UInt32) &&& maskBit32 r) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem originWord_clear (t : OriginTable) (r : Nat) :
    originWord (originClear t) r = 0 := by
  unfold originClear; split
  · rename_i hsz
    split
    · rename_i hz; exact originWord_mask_zero t (beq_iff_eq.mp hz) r
    · exact originWord_mask_zero _ (readU32LE_writeU32LE_self t 88 0 (by omega)) r
  · exact originWord_empty r

private theorem originValid_zero : originValid 0 = false := by decide

private theorem originWord_set_self (t : OriginTable) (r : Nat) (w : UInt64)
    (hr : r < 11) (hsz : 92 ≤ t.size) :
    originWord (originSet t r w) r = w := by
  have hcond : (r < 11 && 92 ≤ t.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr, hsz⟩
  unfold originSet; simp only [hcond, ↓reduceIte]
  by_cases hw0 : (w == 0) = true
  · have hwEq : w = 0 := beq_iff_eq.mp hw0
    subst hwEq
    simp only [hw0, ↓reduceIte]
    by_cases hm0 : ((readU32LE t 88 &&& maskBit32 r) == 0) = true
    · simp only [hm0, ↓reduceIte]
      unfold originWord
      have hbf : ((readU32LE t 88 &&& maskBit32 r) != 0) = false := by simp [bne, hm0]
      simp [hbf]
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      unfold originWord
      rw [readU32LE_writeU32LE_self t 88 _ (by omega), maskBit32_clear_self _ r (by omega)]
      simp
  · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    unfold originWord
    have hsz1 : 92 ≤ (writeU32LE (writeU64LE t (8 * r) w) 88 (readU32LE t 88 ||| maskBit32 r)).size := by
      rw [writeU32LE_size, writeU64LE_size]; exact hsz
    have hm1 : readU32LE (writeU32LE (writeU64LE t (8 * r) w) 88 (readU32LE t 88 ||| maskBit32 r)) 88 =
        readU32LE t 88 ||| maskBit32 r :=
      readU32LE_writeU32LE_self _ 88 _ (by rw [writeU64LE_size]; omega)
    rw [hm1, maskBit32_set_self _ r (by omega)]
    simp only [hr, hsz1, decide_true, Bool.and_self, ↓reduceIte]
    unfold writeU32LE
    rw [readU64LE_writeBytesLE_disjoint _ 88 (8 * r) .b4 _ (by have : MemWidth.b4.bytes.toNat = 4 := rfl; omega)]
    exact readU64LE_writeU64LE_self t (8 * r) w (by omega)

private theorem originWord_set_ne (t : OriginTable) (r1 r2 : Nat) (w : UInt64) (hne : r1 ≠ r2) :
    originWord (originSet t r1 w) r2 = originWord t r2 := by
  unfold originSet
  by_cases hcond : (r1 < 11 && 92 ≤ t.size) = true
  · simp only [hcond, ↓reduceIte]
    have hc := (Bool.and_eq_true _ _).mp hcond
    have hr1 : r1 < 11 := decide_eq_true_eq.mp hc.1
    have hsz : 92 ≤ t.size := decide_eq_true_eq.mp hc.2
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte]
      by_cases hm0 : ((readU32LE t 88 &&& maskBit32 r1) == 0) = true
      · simp only [hm0, ↓reduceIte]
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        unfold originWord
        by_cases hr2 : r2 < 11
        · rw [writeU32LE_size, readU32LE_writeU32LE_self t 88 _ (by omega),
              maskBit32_clear_ne _ r1 r2 (by omega) (by omega) hne]
          simp only [hr2, hsz, decide_true, Bool.true_and]
          split
          · unfold writeU32LE
            exact readU64LE_writeBytesLE_disjoint t 88 (8 * r2) .b4 _ (by have : MemWidth.b4.bytes.toNat = 4 := rfl; omega)
          · rfl
        · simp [hr2]
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
      unfold originWord
      by_cases hr2 : r2 < 11
      · rw [writeU32LE_size, writeU64LE_size,
            readU32LE_writeU32LE_self _ 88 _ (by rw [writeU64LE_size]; omega),
            maskBit32_set_ne _ r1 r2 (by omega) (by omega) hne]
        simp only [hr2, hsz, decide_true, Bool.true_and]
        split
        · unfold writeU32LE
          rw [readU64LE_writeBytesLE_disjoint _ 88 (8 * r2) .b4 _ (by have : MemWidth.b4.bytes.toNat = 4 := rfl; omega)]
          exact readU64LE_writeBytesLE_disjoint t (8 * r1) (8 * r2) .b8 w (by have : MemWidth.b8.bytes.toNat = 8 := rfl; omega)
        · rfl
      · simp [hr2]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem uint8_ofNat_toNat (x : UInt8) : x.toNat.toUInt8 = x := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.toNat % 256 = x.toNat
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem bitvec_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit]
  have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt hpow
  have hdiv : x.toNat >>> i = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  rw [hdiv]; rfl

private theorem packOrigin_unpack (root : Reg) (hroot : root.toNat < 11) (delta : Int32) :
    originValid (packOrigin root delta) = true ∧
    originRoot (packOrigin root delta) = root ∧
    originDelta (packOrigin root delta) = delta := by
  have hhi : ((packOrigin root delta) >>> 32).toUInt8 = root + 1 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hto8 : ∀ x : UInt64, x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := fun x => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 x
    have h32m : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
    rw [hto8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight]
    change (decide (i < 8) && ((packOrigin root delta).toBitVec >>> ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i) = _
    rw [h32m, BitVec.getLsbD_ushiftRight]
    unfold packOrigin
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, uint32_toUInt64_toBitVec, BitVec.getLsbD_setWidth,
        UInt64.toBitVec_shiftLeft]
    change (decide (i < 8) && ((decide (32 + i < 64) && delta.toUInt32.toBitVec.getLsbD (32 + i)) ||
      ((root + 1).toUInt64.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD (32 + i))) = _
    rw [h32m, BitVec.getLsbD_shiftLeft, bitvec_getLsbD_ge _ (by omega)]
    have hru : (root + 1).toUInt64.toBitVec = (root + 1).toBitVec.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change (root + 1).toUInt64.toNat = (root + 1).toBitVec.toNat % 2 ^ 64
      rw [UInt8.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (Nat.lt_trans (root + 1).toBitVec.isLt (by omega))).symm
    rw [hru, BitVec.getLsbD_setWidth]
    simp [hi, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega,
          show 32 + i - 32 = i by omega, show i < 64 by omega]
  have hlo : (packOrigin root delta).toUInt32 = delta.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h32m : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
    rw [uint64_toUInt32_toBitVec, BitVec.getLsbD_setWidth]
    unfold packOrigin
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, uint32_toUInt64_toBitVec, BitVec.getLsbD_setWidth,
        UInt64.toBitVec_shiftLeft]
    change (decide (i < 32) && ((decide (i < 64) && delta.toUInt32.toBitVec.getLsbD i) ||
      ((root + 1).toUInt64.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i)) = _
    rw [h32m, BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 64 by omega]
  have haddNat : (root + 1).toNat = root.toNat + 1 := by
    rw [UInt8.toNat_add]; change (root.toNat + 1) % 256 = root.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold originValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : (1 : UInt8) ≤ root + 1 := by change 1 ≤ (root + 1).toNat; omega
    have h11 : root + 1 ≤ (11 : UInt8) := by change (root + 1).toNat ≤ 11; omega
    exact ⟨h1, h11⟩
  · unfold originRoot; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (root + 1 - 1).toNat = root.toNat
    rw [UInt8.toNat_sub]; simp only [UInt8.toNat_ofNat]; omega
  · unfold originDelta; rw [hlo]

private theorem originValid_root_lt (w : UInt64) (hv : originValid w = true) :
    (originRoot w).toNat < 11 := by
  unfold originValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have h1 : 1 ≤ (w >>> 32).toUInt8.toNat := hv.1
  have h11 : (w >>> 32).toUInt8.toNat ≤ 11 := hv.2
  unfold originRoot
  rw [UInt8.toNat_sub]; simp only [UInt8.toNat_ofNat]; omega

private theorem int32_ofInt_toInt_eq (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 32 : Nat) + 1 : Int) / 2 = 2147483648 := by decide
  rw [hdiv]
  by_cases hnonneg : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnonneg (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) := by
      have h1 : (x + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm, ite_eq_right (by omega)]; omega

/-- Invalidate `dst` and every register rooted at `dst`. -/
private def originKillLoop (dst : Reg) : Nat → OriginTable → OriginTable
  | 0, t => t
  | k + 1, t =>
    let w := originWord t k
    let t' := if k == dst.toNat || (originValid w && originRoot w == dst) then originSet t k 0 else t
    originKillLoop dst k t'

@[inline] private def originKillReg (t : OriginTable) (dst : Reg) : OriginTable :=
  if 92 ≤ t.size && readU32LE t 88 == 0 then t else originKillLoop dst 11 t

private theorem originKillLoop_size (dst : Reg) :
    ∀ k t, (originKillLoop dst k t).size = t.size
  | 0, _ => rfl
  | k + 1, t => by
    unfold originKillLoop
    rw [originKillLoop_size dst k]
    split
    · exact originSet_size _ _ _
    · rfl

private theorem originKillLoop_word (dst : Reg) :
    ∀ k t r, r < 11 → 92 ≤ t.size →
      let w' := originWord (originKillLoop dst k t) r
      if r < k then
        if r = dst.toNat ∨ (originValid (originWord t r) = true ∧ originRoot (originWord t r) = dst)
        then w' = 0 else w' = originWord t r
      else w' = originWord t r
  | 0, _, _, _, _ => by simp [originKillLoop]
  | k + 1, t, r, hr, hsz => by
    unfold originKillLoop
    dsimp only
    let cond := (k == dst.toNat || (originValid (originWord t k) && originRoot (originWord t k) == dst))
    let t1 := if cond then originSet t k 0 else t
    have hsz1 : 92 ≤ t1.size := by
      dsimp only [t1]; split
      · rw [originSet_size]; exact hsz
      · exact hsz
    have ih := originKillLoop_word dst k t1 r hr hsz1
    by_cases hlt : r < k
    · have hne : k ≠ r := by omega
      have hwt1 : originWord t1 r = originWord t r := by
        dsimp only [t1]; split
        · exact originWord_set_ne t k r 0 hne
        · rfl
      simp only [show r < k + 1 by omega, ↓reduceIte]
      simp only [hlt, hwt1, ↓reduceIte] at ih
      exact ih
    · by_cases heq : r = k
      · subst heq
        simp only [show r < r + 1 by omega, ↓reduceIte]
        simp only [show ¬ (r < r) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hc : r = dst.toNat ∨ (originValid (originWord t r) = true ∧ originRoot (originWord t r) = dst)
        · have hcB : cond = true := by
            simp only [cond, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]; exact hc
          simp only [hc, ↓reduceIte, t1, hcB]
          exact originWord_set_self t r 0 hr hsz
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true =>
              simp only [cond, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hcb
              exact absurd hcb hc
          simp only [hc, ↓reduceIte, t1, hcB, Bool.false_eq_true]
      · have hne : k ≠ r := by omega
        have hwt1 : originWord t1 r = originWord t r := by
          dsimp only [t1]; split
          · exact originWord_set_ne t k r 0 hne
          · rfl
        simp only [show ¬ (r < k + 1) by omega, ↓reduceIte]
        simp only [hlt, hwt1, ↓reduceIte] at ih
        exact ih

/-- Diamond intersection of two `OriginTable`s (keeps identical entries across all 11 registers). -/
private def originMeetLoop (t1 t2 : OriginTable) : Nat → OriginTable → OriginTable
  | 0, acc => acc
  | k + 1, acc =>
    let w1 := originWord t1 k
    let acc' := if w1 == originWord t2 k then originSet acc k w1 else acc
    originMeetLoop t1 t2 k acc'

private def originMeet (t1 t2 : OriginTable) : OriginTable :=
  if 92 ≤ t1.size && 92 ≤ t2.size && (readU32LE t1 88 &&& readU32LE t2 88) == 0 then
    emptyOriginTable
  else
    originMeetLoop t1 t2 11 emptyOriginTable

private theorem originMeetLoop_word (t1 t2 : OriginTable) :
    ∀ k acc r, r < 11 → 92 ≤ acc.size →
      (r < k → originWord (originMeetLoop t1 t2 k acc) r =
        if originWord t1 r = originWord t2 r then originWord t1 r else originWord acc r) ∧
      (k ≤ r → originWord (originMeetLoop t1 t2 k acc) r = originWord acc r)
  | 0, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, acc, r, hr, hsz => by
    unfold originMeetLoop; dsimp only
    let acc1 := if originWord t1 k == originWord t2 k then originSet acc k (originWord t1 k) else acc
    have hsz1 : 92 ≤ acc1.size := by
      dsimp only [acc1]; split
      · rw [originSet_size]; exact hsz
      · exact hsz
    have ih := originMeetLoop_word t1 t2 k acc1 r hr hsz1
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · by_cases hrk : r < k
      · rw [ih.1 hrk]
        have hacc1 : originWord acc1 r = originWord acc r := by
          dsimp only [acc1]; split
          · exact originWord_set_ne acc k r _ (by omega)
          · rfl
        rw [hacc1]
      · have heq : r = k := by omega
        subst heq
        rw [ih.2 (Nat.le_refl r)]
        dsimp only [acc1]
        by_cases hweq : originWord t1 r = originWord t2 r
        · simp only [beq_iff_eq.mpr hweq, ↓reduceIte]
          rw [originWord_set_self acc r (originWord t1 r) hr hsz]; simp [hweq]
        · simp only [beq_false_of_ne hweq, Bool.false_eq_true, ↓reduceIte, hweq]
    · rw [ih.2 (by omega)]
      dsimp only [acc1]; split
      · exact originWord_set_ne acc k r _ (by omega)
      · rfl

/-- Exact semantic meaning of `OriginTable` on `VmState`. -/
private def originHolds (_ : PackedIrProg) (t : OriginTable) (vm : VmState) : Prop :=
  92 ≤ t.size ∧
  ∀ r : Nat, r < 11 →
    let w := originWord t r
    originValid w = true →
      vm.getReg r.toUInt8 = vm.getReg (originRoot w) + sextInt64 (originDelta w).toInt

private theorem originHolds_empty (p : PackedIrProg) (vm : VmState) :
    originHolds p emptyOriginTable vm :=
  ⟨by unfold emptyOriginTable; rw [zeroByteArray_size]; omega,
   fun r _ hv => by rw [originWord_empty r, originValid_zero] at hv; cases hv⟩

private theorem originHolds_clear (p : PackedIrProg) (t : OriginTable) (vm : VmState) :
    originHolds p (originClear t) vm :=
  ⟨originClear_size t, fun r _ hv => by rw [originWord_clear t r, originValid_zero] at hv; cases hv⟩

private theorem originHolds_setReg_kill (p : PackedIrProg) (t : OriginTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (_hwf : RegsWf vm) (h : originHolds p t vm) :
    originHolds p (originKillReg t dst) (vm.setReg dst v) := by
  unfold originKillReg
  by_cases hm0 : (92 ≤ t.size && readU32LE t 88 == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hz : readU32LE t 88 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
    exact ⟨h.1, fun r _ hv => by rw [originWord_mask_zero t hz r, originValid_zero] at hv; cases hv⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [originKillLoop_size]; exact h.1, fun r hr hv => ?_⟩
    have hk := originKillLoop_word dst 11 t r hr h.1
    simp only [hr, ↓reduceIte] at hk
    by_cases hkill : r = dst.toNat ∨ (originValid (originWord t r) = true ∧ originRoot (originWord t r) = dst)
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk, originValid_zero] at hv; cases hv
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk] at hv ⊢
      have hneR : r.toUInt8 ≠ dst := fun heq => hkill (Or.inl (by
        have h1 : r.toUInt8.toNat = r := by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show r < 256 by omega)]
        rw [← h1, heq]))
      have hneRoot : originRoot (originWord t r) ≠ dst := fun heq => hkill (Or.inr ⟨hv, heq⟩)
      rw [vmState_getReg_setReg_ne vm dst r.toUInt8 v hneR,
          vmState_getReg_setReg_ne vm dst (originRoot (originWord t r)) v hneRoot]
      exact h.2 r hr hv

private theorem originHolds_sameRegs (p : PackedIrProg) (t : OriginTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (h : originHolds p t vm1) :
    originHolds p t vm2 := by
  refine ⟨h.1, fun r hr hv => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
  rw [hg, hg]; exact h.2 r hr hv

/-- Forward abstract transfer for `affineOriginsPass`. -/
private def originTransferOp (p : PackedIrProg) (t : OriginTable) (op : IrOpView) : OriginTable :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == src then t
    else if dst.toNat < 11 && src.toNat < 11 then
      let ws := originWord t src.toNat
      let newW := if originValid ws && originRoot ws != dst then ws else packOrigin src 0
      originSet (originKillReg t dst) dst.toNat newW
    else originKillReg t dst
  | .alu64Imm .add dst imm =>
    if dst.toNat < 11 then
      let wd := originWord t dst.toNat
      if originValid wd && originRoot wd != dst then
        let d : Int := (originDelta wd).toInt + imm.toInt
        if -2147483648 ≤ d && d ≤ 2147483647 then
          originSet (originKillReg t dst) dst.toNat (packOrigin (originRoot wd) (Int32.ofInt d))
        else originKillReg t dst
      else originKillReg t dst
    else originKillReg t dst
  | .alu64Imm .sub dst imm =>
    if !p.version.swapSubImm && dst.toNat < 11 then
      let wd := originWord t dst.toNat
      if originValid wd && originRoot wd != dst then
        let d : Int := (originDelta wd).toInt - imm.toInt
        if -2147483648 ≤ d && d ≤ 2147483647 then
          originSet (originKillReg t dst) dst.toNat (packOrigin (originRoot wd) (Int32.ofInt d))
        else originKillReg t dst
      else originKillReg t dst
    else originKillReg t dst
  | .frameBump delta =>
    let wd := originWord t 10
    if originValid wd && originRoot wd != 10 then
      let d : Int := (originDelta wd).toInt + delta.toInt
      if -2147483648 ≤ d && d ≤ 2147483647 then
        originSet (originKillReg t 10) 10 (packOrigin (originRoot wd) (Int32.ofInt d))
      else originKillReg t 10
    else originKillReg t 10
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    originKillReg t dst
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => t
  | .callImm _ | .callSyscall _ | .callReg _ | .exit | .empty | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    originClear t

/-- Single-slot affine base-register rewriter using `BitVecBridges.affine_mem_vaddr_eq`. -/
private def originRewriteOp (_ : PackedIrProg) (t : OriginTable) (op : IrOpView) : IrOpView :=
  match op with
  | .ldx w dst src off =>
    let ws := originWord t src.toNat
    if originValid ws then
      let root := originRoot ws
      let d : Int := (originDelta ws).toInt + off.toInt
      if -32768 ≤ d && d ≤ 32767 then .ldx w dst root (Int16.ofInt d) else op
    else op
  | .stx w dst src off =>
    let wd := originWord t dst.toNat
    if originValid wd then
      let root := originRoot wd
      let d : Int := (originDelta wd).toInt + off.toInt
      if -32768 ≤ d && d ≤ 32767 then .stx w root src (Int16.ofInt d) else op
    else op
  | .stImm w dst off imm =>
    let wd := originWord t dst.toNat
    if originValid wd then
      let root := originRoot wd
      let d : Int := (originDelta wd).toInt + off.toInt
      if -32768 ≤ d && d ≤ 32767 then .stImm w root (Int16.ofInt d) imm else op
    else op
  | _ => op

private theorem originRewriteOp_wf (p : PackedIrProg) (t : OriginTable) (op : IrOpView)
    (hne : originRewriteOp p t op ≠ op) : (originRewriteOp p t op).WellFormed := by
  cases op <;> simp only [originRewriteOp] at hne ⊢
  all_goals try exact absurd rfl hne
  all_goals (repeat split) <;> try exact absurd rfl hne
  all_goals trivial

private theorem originRewriteOp_emp (p : PackedIrProg) (t : OriginTable) (op : IrOpView) :
    (originRewriteOp p t op == .empty) = (op == .empty) := by
  cases op <;> simp only [originRewriteOp]
  all_goals (repeat split) <;> rfl

private theorem originRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : OriginTable) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hholds : originHolds p t st.vm) :
    stepOpView p' sys (originRewriteOp p t (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  cases hop : p.getSlot st.vm.pc with
  | ldx w dst src off =>
    simp only [originRewriteOp]
    by_cases hv : originValid (originWord t src.toNat) = true
    · simp only [hv, ↓reduceIte]
      by_cases hrange : (-32768 ≤ (originDelta (originWord t src.toNat)).toInt + off.toInt &&
          (originDelta (originWord t src.toNat)).toInt + off.toInt ≤ 32767) = true
      · simp only [hrange, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        have hsrcLt : src.toNat < 11 := by
          unfold originWord at hv; split at hv
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          · rw [originValid_zero] at hv; cases hv
        have horig : st.vm.getReg src =
            st.vm.getReg (originRoot (originWord t src.toNat)) +
            sextInt64 (originDelta (originWord t src.toNat)).toInt := by
          have h2 := hholds.2 src.toNat hsrcLt hv
          rwa [uint8_ofNat_toNat] at h2
        have haddr : st.vm.getReg src + sextInt64 off.toInt =
            st.vm.getReg (originRoot (originWord t src.toNat)) +
            sextInt64 (Int16.ofInt ((originDelta (originWord t src.toNat)).toInt + off.toInt)).toInt :=
          affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
        simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
      · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | stx w dst src off =>
    simp only [originRewriteOp]
    by_cases hv : originValid (originWord t dst.toNat) = true
    · simp only [hv, ↓reduceIte]
      by_cases hrange : (-32768 ≤ (originDelta (originWord t dst.toNat)).toInt + off.toInt &&
          (originDelta (originWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
      · simp only [hrange, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        have hdstLt : dst.toNat < 11 := by
          unfold originWord at hv; split at hv
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          · rw [originValid_zero] at hv; cases hv
        have horig : st.vm.getReg dst =
            st.vm.getReg (originRoot (originWord t dst.toNat)) +
            sextInt64 (originDelta (originWord t dst.toNat)).toInt := by
          have h2 := hholds.2 dst.toNat hdstLt hv
          rwa [uint8_ofNat_toNat] at h2
        have haddr : st.vm.getReg dst + sextInt64 off.toInt =
            st.vm.getReg (originRoot (originWord t dst.toNat)) +
            sextInt64 (Int16.ofInt ((originDelta (originWord t dst.toNat)).toInt + off.toInt)).toInt :=
          affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
        simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
      · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.stx w dst src off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.stx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | stImm w dst off imm =>
    simp only [originRewriteOp]
    by_cases hv : originValid (originWord t dst.toNat) = true
    · simp only [hv, ↓reduceIte]
      by_cases hrange : (-32768 ≤ (originDelta (originWord t dst.toNat)).toInt + off.toInt &&
          (originDelta (originWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
      · simp only [hrange, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        have hdstLt : dst.toNat < 11 := by
          unfold originWord at hv; split at hv
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          · rw [originValid_zero] at hv; cases hv
        have horig : st.vm.getReg dst =
            st.vm.getReg (originRoot (originWord t dst.toNat)) +
            sextInt64 (originDelta (originWord t dst.toNat)).toInt := by
          have h2 := hholds.2 dst.toNat hdstLt hv
          rwa [uint8_ofNat_toNat] at h2
        have haddr : st.vm.getReg dst + sextInt64 off.toInt =
            st.vm.getReg (originRoot (originWord t dst.toNat)) +
            sextInt64 (Int16.ofInt ((originDelta (originWord t dst.toNat)).toInt + off.toInt)).toInt :=
          affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
        simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
      · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.stImm w dst off imm) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.stImm w dst off imm) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    simp only [originRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

private theorem originTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : OriginTable) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : originHolds p t st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      originHolds p (originTransferOp p t (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      originHolds p (originTransferOp p t (p.getSlot st.vm.pc)) st'.vm) := by
  have h1 : RegsWf { st.vm with cu := st.vm.cu - 1 } := hwf
  have hh1 : originHolds p t { st.vm with cu := st.vm.cu - 1 } := originHolds_sameRegs p t st.vm _ rfl hholds
  have hsetNew : ∀ (dst : Reg) (val : UInt64) (newW : UInt64),
      dst.toNat < 11 →
      (originValid newW = true →
        ((st.vm.setReg dst val).getReg dst =
          (st.vm.setReg dst val).getReg (originRoot newW) + sextInt64 (originDelta newW).toInt)) →
      originHolds p (originSet (originKillReg t dst) dst.toNat newW)
        ({ (st.vm.setReg dst val) with pc := st.vm.pc + 1, cu := st.vm.cu - 1 }) := by
    intro dst val newW hdstLt hnew
    have hkill := originHolds_setReg_kill p t st.vm dst val hwf hholds
    have hkillSz : 92 ≤ (originKillReg t dst).size := hkill.1
    refine ⟨by rw [originSet_size]; exact hkillSz, fun r hr hv => ?_⟩
    by_cases heq : r = dst.toNat
    · subst heq
      rw [originWord_set_self (originKillReg t dst) dst.toNat newW hdstLt hkillSz] at hv ⊢
      rw [uint8_ofNat_toNat]; exact hnew hv
    · rw [originWord_set_ne (originKillReg t dst) dst.toNat r newW (Ne.symm heq)] at hv ⊢
      exact hkill.2 r hr hv
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => originHolds_clear p t _, fun _ _ _ => originHolds_clear p t _⟩
  | alu64Reg aop dst src =>
    cases aop with
    | mov =>
      simp only [stepOpView, evalAlu64, originTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hds : (dst == src) = true
      · simp only [hds, ↓reduceIte]
        have heq : dst = src := beq_iff_eq.mp hds
        subst heq
        have hregEq : ∀ (x : Reg), (({ st.vm with cu := st.vm.cu - 1 }.setReg dst st.vm.regs[dst.toNat]!).regs)[x.toNat]! = st.vm.regs[x.toNat]! := fun x => by
          by_cases hxd : x = dst
          · subst hxd
            by_cases hlt : x.toNat < st.vm.regs.size
            · exact vmState_getReg_setReg_self { st.vm with cu := st.vm.cu - 1 } x _ hlt
            · unfold VmState.setReg; dsimp only
              rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds]; simp [hlt]
          · exact vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } dst x _ hxd
        refine ⟨hholds.1, fun r hr hv => ?_⟩
        dsimp only [PackedIrState.setReg, VmState.getReg]
        rw [hregEq, hregEq]; exact hholds.2 r hr hv
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        have hne : dst ≠ src := fun h => hds (beq_iff_eq.mpr h)
        by_cases hlt2 : (dst.toNat < 11 && src.toNat < 11) = true
        · simp only [hlt2, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
          have hdstLt := hlt2.1; have hsrcLt := hlt2.2
          have hres := hsetNew dst (st.vm.getReg src)
            (if originValid (originWord t src.toNat) && originRoot (originWord t src.toNat) != dst
             then originWord t src.toNat else packOrigin src 0) hdstLt (fun hv => by
            rw [vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega)]
            by_cases hc : (originValid (originWord t src.toNat) && originRoot (originWord t src.toNat) != dst) = true
            · simp only [hc, ↓reduceIte] at hv ⊢
              simp only [Bool.and_eq_true, bne_iff_ne] at hc
              rw [vmState_getReg_setReg_ne st.vm dst _ _ hc.2]
              have := hholds.2 src.toNat hsrcLt hc.1
              rwa [uint8_ofNat_toNat] at this
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              obtain ⟨_, hrp, hdp⟩ := packOrigin_unpack src hsrcLt 0
              rw [hrp, hdp, vmState_getReg_setReg_ne st.vm dst src _ hne.symm]
              have h0 : sextInt64 (0 : Int32).toInt = 0 := sextInt64_zero
              rw [h0, UInt64.add_zero])
          exact originHolds_sameRegs p _ _ _ rfl hres
        · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
          exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
    | _ =>
      simp only [stepOpView, originTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
  | alu64Imm aop dst imm =>
    cases aop with
    | add =>
      simp only [stepOpView, evalAlu64, originTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hdstLt : dst.toNat < 11
      · simp only [hdstLt, ↓reduceIte]
        by_cases hc : (originValid (originWord t dst.toNat) && originRoot (originWord t dst.toNat) != dst) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          by_cases hrng : (-2147483648 ≤ (originDelta (originWord t dst.toNat)).toInt + imm.toInt &&
              (originDelta (originWord t dst.toNat)).toInt + imm.toInt ≤ 2147483647) = true
          · simp only [hrng, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
            have hrootLt := originValid_root_lt _ hc.1
            have hres := hsetNew dst (st.vm.getReg dst + sext32To64 imm)
              (packOrigin (originRoot (originWord t dst.toNat))
                (Int32.ofInt ((originDelta (originWord t dst.toNat)).toInt + imm.toInt))) hdstLt (fun _ => by
              obtain ⟨_, hrp, hdp⟩ := packOrigin_unpack _ hrootLt _
              rw [hrp, hdp, vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                  vmState_getReg_setReg_ne st.vm dst _ _ hc.2,
                  int32_ofInt_toInt_eq _ hrng.1 hrng.2]
              have hdOld := hholds.2 dst.toNat hdstLt hc.1
              rw [uint8_ofNat_toNat] at hdOld
              rw [hdOld, UInt64.add_assoc, sext32To64_eq_sextInt64, ← sextInt64_add])
            exact originHolds_sameRegs p _ _ _ rfl hres
          · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
            exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
      · simp only [hdstLt, ↓reduceIte]
        exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
    | sub =>
      simp only [stepOpView, evalAlu64, originTransferOp]
      cases hsw : p.version.swapSubImm with
      | true =>
        simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
      | false =>
        simp only [Bool.true_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        by_cases hdstLt : dst.toNat < 11
        · simp only [hdstLt, decide_true, ↓reduceIte]
          by_cases hc : (originValid (originWord t dst.toNat) && originRoot (originWord t dst.toNat) != dst) = true
          · simp only [hc, ↓reduceIte]
            simp only [Bool.and_eq_true, bne_iff_ne] at hc
            by_cases hrng : (-2147483648 ≤ (originDelta (originWord t dst.toNat)).toInt - imm.toInt &&
                (originDelta (originWord t dst.toNat)).toInt - imm.toInt ≤ 2147483647) = true
            · simp only [hrng, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
              have hrootLt := originValid_root_lt _ hc.1
              have hres := hsetNew dst (st.vm.getReg dst - sext32To64 imm)
                (packOrigin (originRoot (originWord t dst.toNat))
                  (Int32.ofInt ((originDelta (originWord t dst.toNat)).toInt - imm.toInt))) hdstLt (fun _ => by
                obtain ⟨_, hrp, hdp⟩ := packOrigin_unpack _ hrootLt _
                rw [hrp, hdp, vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                    vmState_getReg_setReg_ne st.vm dst _ _ hc.2,
                    int32_ofInt_toInt_eq _ hrng.1 hrng.2]
                have hdOld := hholds.2 dst.toNat hdstLt hc.1
                rw [uint8_ofNat_toNat] at hdOld
                rw [hdOld, sext32To64_eq_sextInt64, sextInt64_sub]
                apply UInt64.eq_of_toBitVec_eq
                simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc])
              exact originHolds_sameRegs p _ _ _ rfl hres
            · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
              exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
        · simp only [hdstLt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
    | _ =>
      simp only [stepOpView, originTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
  | frameBump delta =>
    simp only [stepOpView, originTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    by_cases hc : (originValid (originWord t 10) && originRoot (originWord t 10) != 10) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      by_cases hrng : (-2147483648 ≤ (originDelta (originWord t 10)).toInt + delta.toInt &&
          (originDelta (originWord t 10)).toInt + delta.toInt ≤ 2147483647) = true
      · simp only [hrng, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
        have hrootLt := originValid_root_lt _ hc.1
        have hres := hsetNew 10 (st.vm.getReg 10 + sext32To64 delta)
          (packOrigin (originRoot (originWord t 10))
            (Int32.ofInt ((originDelta (originWord t 10)).toInt + delta.toInt))) (by decide) (fun _ => by
          obtain ⟨_, hrp, hdp⟩ := packOrigin_unpack _ hrootLt _
          rw [hrp, hdp, vmState_getReg_setReg_self st.vm 10 _ (show (10 : Reg).toNat < st.vm.regs.size by unfold RegsWf at hwf; have : (10 : Reg).toNat = 10 := rfl; omega),
              vmState_getReg_setReg_ne st.vm 10 _ _ hc.2,
              int32_ofInt_toInt_eq _ hrng.1 hrng.2]
          have hdOld := hholds.2 10 (by decide) hc.1
          change st.vm.getReg 10 = st.vm.getReg (originRoot (originWord t 10)) + sextInt64 (originDelta (originWord t 10)).toInt at hdOld
          rw [hdOld, UInt64.add_assoc, sext32To64_eq_sextInt64, ← sextInt64_add])
        exact originHolds_sameRegs p _ _ _ rfl hres
      · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
        exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm 10 _ hwf hholds)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm 10 _ hwf hholds)
  | alu32Imm _ dst _ | alu32Reg _ dst _ | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, originTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, originTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact originHolds_sameRegs p _ _ _ rfl (originHolds_setReg_kill p t st.vm dst _ hwf hholds)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, originTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact originHolds_sameRegs p t st.vm _ rfl hholds
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, originTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact originHolds_sameRegs p t st.vm _ rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, originTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact originHolds_sameRegs p t st.vm _ rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, originTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact originHolds_sameRegs p t st.vm _ rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact originHolds_sameRegs p t st.vm _ rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, originTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact originHolds_sameRegs p t st.vm _ rfl hholds

/-- `RpoDataflowSpec` instance for `affineOriginsPass`. -/
private def affineOriginsSpec : RpoDataflowSpec where
  name           := "affineOrigins"
  State          := OriginTable
  empty          := emptyOriginTable
  holds          := originHolds
  holds_empty    := originHolds_empty
  meet           := originMeet
  meet_left      := fun p t1 t2 vm h1 => by
    unfold originMeet; split
    · exact originHolds_empty p vm
    · refine ⟨by
        have hsz : ∀ k acc, 92 ≤ acc.size → 92 ≤ (originMeetLoop t1 t2 k acc).size := fun k => by
          induction k with
          | zero => intro _ h; exact h
          | succ k ih =>
            intro acc h; unfold originMeetLoop; apply ih; split
            · rw [originSet_size]; exact h
            · exact h
        exact hsz 11 emptyOriginTable (by unfold emptyOriginTable; rw [zeroByteArray_size]; omega),
        fun r hr hv => ?_⟩
      have hm := (originMeetLoop_word t1 t2 11 emptyOriginTable r hr
        (by unfold emptyOriginTable; rw [zeroByteArray_size]; omega)).1 hr
      rw [hm] at hv ⊢
      by_cases hweq : originWord t1 r = originWord t2 r
      · simp only [hweq, ↓reduceIte] at hv ⊢
        rw [← hweq] at hv ⊢
        exact h1.2 r hr hv
      · simp only [hweq, ↓reduceIte] at hv
        rw [originWord_empty r, originValid_zero] at hv; cases hv
  meet_right     := fun p t1 t2 vm h2 => by
    unfold originMeet; split
    · exact originHolds_empty p vm
    · refine ⟨by
        have hsz : ∀ k acc, 92 ≤ acc.size → 92 ≤ (originMeetLoop t1 t2 k acc).size := fun k => by
          induction k with
          | zero => intro _ h; exact h
          | succ k ih =>
            intro acc h; unfold originMeetLoop; apply ih; split
            · rw [originSet_size]; exact h
            · exact h
        exact hsz 11 emptyOriginTable (by unfold emptyOriginTable; rw [zeroByteArray_size]; omega),
        fun r hr hv => ?_⟩
      have hm := (originMeetLoop_word t1 t2 11 emptyOriginTable r hr
        (by unfold emptyOriginTable; rw [zeroByteArray_size]; omega)).1 hr
      rw [hm] at hv ⊢
      by_cases hweq : originWord t1 r = originWord t2 r
      · simp only [hweq, ↓reduceIte] at hv ⊢
        exact h2.2 r hr hv
      · simp only [hweq, ↓reduceIte] at hv
        rw [originWord_empty r, originValid_zero] at hv; cases hv
  rewriteOp      := originRewriteOp
  rewrite_wf     := originRewriteOp_wf
  rewrite_emp    := originRewriteOp_emp
  rewrite_step   := originRewriteOp_step
  transferOp     := originTransferOp
  transfer_sound := originTransferOp_sound

/-- **Pass 1 (`affineOriginsPass`):** Universal zero-validator cross-block affine base-register
    canonicalization pass (active even when `hasCallReg = true`). -/
def affineOriginsPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkRpoDataflowPass affineOriginsSpec

theorem affineOriginsPass_numSlots_eq (p : PackedIrProg) :
    (affineOriginsPass.run p).numSlots = p.numSlots :=
  mkRpoDataflowPass_numSlots_eq affineOriginsSpec p

/-! ## 4. Pass 2: `spillForwardPass` (68-Byte Unboxed 16-Entry `SlotCache` with O(1) Active-Mask Clear, Stack-Disjoint RPO + Diamond Meet) -/

/-- Unboxed 68-byte (`16 × UInt32` + 4B `UInt32` active bitmask at byte 64) `r10` stack-spill cache
    stored only per block exit. Word `i ∈ [0, 15]` stores `0` for empty (or mask bit `i = 0`), or
    `off.toUInt16.toUInt32 ||| ((reg.toUInt32 + 1) <<< 16)`. Clearing & empty-skip are O(1) with zero allocs! -/
abbrev SlotCache := ByteArray

private def emptySlotCache : SlotCache := zeroByteArray 68

@[inline] private def slotCacheWord (c : SlotCache) (i : Nat) : UInt32 :=
  if i < 16 && (68 ≤ c.size && ((readU32LE c 64 &&& maskBit32 i) != 0)) then readU32LE c (4 * i) else 0

@[inline] private def slotCacheClear (c : SlotCache) : SlotCache :=
  if 68 ≤ c.size then (if readU32LE c 64 == 0 then c else writeU32LE c 64 0) else emptySlotCache

@[inline] private def slotCacheValid (w : UInt32) : Bool :=
  let tag := w >>> 16
  1 ≤ tag && tag ≤ 11

@[inline] private def slotCacheOff (w : UInt32) : Int16 :=
  Int16.ofUInt16 w.toUInt16

@[inline] private def slotCacheReg (w : UInt32) : Reg :=
  ((w >>> 16) - 1).toUInt8

@[inline] private def slotCachePack (off : Int16) (reg : Reg) : UInt32 :=
  off.toUInt16.toUInt32 ||| ((reg.toUInt32 + 1) <<< 16)

@[inline] private def slotCacheIdx (off : Int16) : Nat :=
  (off.toUInt16.toNat / 8) % 16

@[inline] private def slotCacheSet (c : SlotCache) (i : Nat) (w : UInt32) : SlotCache :=
  if i < 16 && 68 ≤ c.size then
    let m := readU32LE c 64
    if w == 0 then
      if (m &&& maskBit32 i) == 0 then c
      else writeU32LE c 64 (m &&& ~~~maskBit32 i)
    else
      writeU32LE (writeU32LE c (4 * i) w) 64 (m ||| maskBit32 i)
  else c

private theorem slotCacheSet_size (c : SlotCache) (i : Nat) (w : UInt32) :
    (slotCacheSet c i w).size = c.size := by
  unfold slotCacheSet; split
  · dsimp only; split
    · split
      · rfl
      · exact writeU32LE_size _ _ _
    · rw [writeU32LE_size, writeU32LE_size]
  · rfl

private theorem slotCacheClear_size (c : SlotCache) : 68 ≤ (slotCacheClear c).size := by
  unfold slotCacheClear; split
  · split
    · assumption
    · rw [writeU32LE_size]; assumption
  · unfold emptySlotCache; rw [zeroByteArray_size]; omega

private theorem slotCacheWord_empty (i : Nat) : slotCacheWord emptySlotCache i = 0 := by
  unfold slotCacheWord emptySlotCache
  rw [readU32LE_zeroByteArray 68 64]
  have hz : ((0 : UInt32) &&& maskBit32 i) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem slotCacheWord_mask_zero (c : SlotCache) (hm : readU32LE c 64 = 0) (i : Nat) :
    slotCacheWord c i = 0 := by
  unfold slotCacheWord; rw [hm]
  have hz : ((0 : UInt32) &&& maskBit32 i) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem slotCacheWord_clear (c : SlotCache) (i : Nat) :
    slotCacheWord (slotCacheClear c) i = 0 := by
  unfold slotCacheClear; split
  · rename_i hsz
    split
    · rename_i hz; exact slotCacheWord_mask_zero c (beq_iff_eq.mp hz) i
    · exact slotCacheWord_mask_zero _ (readU32LE_writeU32LE_self c 64 0 (by omega)) i
  · exact slotCacheWord_empty i

private theorem slotCacheValid_zero : slotCacheValid 0 = false := by decide

private theorem slotCacheWord_set_self (c : SlotCache) (i : Nat) (w : UInt32)
    (hi : i < 16) (hsz : 68 ≤ c.size) :
    slotCacheWord (slotCacheSet c i w) i = w := by
  have hcond : (i < 16 && 68 ≤ c.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hsz⟩
  unfold slotCacheSet; simp only [hcond, ↓reduceIte]
  by_cases hw0 : (w == 0) = true
  · have hwEq : w = 0 := beq_iff_eq.mp hw0
    subst hwEq
    simp only [hw0, ↓reduceIte]
    by_cases hm0 : ((readU32LE c 64 &&& maskBit32 i) == 0) = true
    · simp only [hm0, ↓reduceIte]
      unfold slotCacheWord
      have hbf : ((readU32LE c 64 &&& maskBit32 i) != 0) = false := by simp [bne, hm0]
      simp [hbf]
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      unfold slotCacheWord
      rw [readU32LE_writeU32LE_self c 64 _ (by omega), maskBit32_clear_self _ i (by omega)]
      simp
  · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    unfold slotCacheWord
    have hsz1 : 68 ≤ (writeU32LE (writeU32LE c (4 * i) w) 64 (readU32LE c 64 ||| maskBit32 i)).size := by
      rw [writeU32LE_size, writeU32LE_size]; exact hsz
    have hm1 : readU32LE (writeU32LE (writeU32LE c (4 * i) w) 64 (readU32LE c 64 ||| maskBit32 i)) 64 =
        readU32LE c 64 ||| maskBit32 i :=
      readU32LE_writeU32LE_self _ 64 _ (by rw [writeU32LE_size]; omega)
    rw [hm1, maskBit32_set_self _ i (by omega)]
    simp only [hi, hsz1, decide_true, Bool.and_self, ↓reduceIte]
    rw [readU32LE_writeU32LE_disjoint _ 64 (4 * i) _ (by omega)]
    exact readU32LE_writeU32LE_self c (4 * i) w (by omega)

private theorem slotCacheWord_set_ne (c : SlotCache) (i1 i2 : Nat) (w : UInt32) (hne : i1 ≠ i2) :
    slotCacheWord (slotCacheSet c i1 w) i2 = slotCacheWord c i2 := by
  unfold slotCacheSet
  by_cases hcond : (i1 < 16 && 68 ≤ c.size) = true
  · simp only [hcond, ↓reduceIte]
    have hc := (Bool.and_eq_true _ _).mp hcond
    have hi1 : i1 < 16 := decide_eq_true_eq.mp hc.1
    have hsz : 68 ≤ c.size := decide_eq_true_eq.mp hc.2
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte]
      by_cases hm0 : ((readU32LE c 64 &&& maskBit32 i1) == 0) = true
      · simp only [hm0, ↓reduceIte]
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        unfold slotCacheWord
        by_cases hi2 : i2 < 16
        · rw [writeU32LE_size, readU32LE_writeU32LE_self c 64 _ (by omega),
              maskBit32_clear_ne _ i1 i2 (by omega) (by omega) hne]
          simp only [hi2, hsz, decide_true, Bool.true_and]
          split
          · exact readU32LE_writeU32LE_disjoint c 64 (4 * i2) _ (by omega)
          · rfl
        · simp [hi2]
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
      unfold slotCacheWord
      by_cases hi2 : i2 < 16
      · rw [writeU32LE_size, writeU32LE_size,
            readU32LE_writeU32LE_self _ 64 _ (by rw [writeU32LE_size]; omega),
            maskBit32_set_ne _ i1 i2 (by omega) (by omega) hne]
        simp only [hi2, hsz, decide_true, Bool.true_and]
        split
        · rw [readU32LE_writeU32LE_disjoint _ 64 (4 * i2) _ (by omega)]
          exact readU32LE_writeU32LE_disjoint c (4 * i1) (4 * i2) w (by omega)
        · rfl
      · simp [hi2]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem slotCachePack_unpack (off : Int16) (reg : Reg) (hreg : reg.toNat < 11) :
    slotCacheValid (slotCachePack off reg) = true ∧
    slotCacheOff (slotCachePack off reg) = off ∧
    slotCacheReg (slotCachePack off reg) = reg := by
  have hhi : (slotCachePack off reg) >>> 16 = reg.toUInt32 + 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [UInt32.toBitVec_shiftRight]
    change ((slotCachePack off reg).toBitVec >>> ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i = _
    rw [h16m, BitVec.getLsbD_ushiftRight]
    unfold slotCachePack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change ((decide (16 + i < 32) && off.toUInt16.toBitVec.getLsbD (16 + i)) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD (16 + i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft, bitvec_getLsbD_ge _ (by omega)]
    by_cases hi16 : i < 16
    · simp [show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega]
    · have hge : (reg.toUInt32 + 1).toBitVec.getLsbD i = false := by
        have hlt16 : (reg.toUInt32 + 1).toBitVec.toNat < 2 ^ 16 := by
          change (reg.toUInt32 + 1).toNat < 2 ^ 16
          rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
          change (reg.toNat + 1) % 2 ^ 32 < 2 ^ 16; omega
        rw [BitVec.getLsbD, Nat.testBit]
        have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : (reg.toUInt32 + 1).toBitVec.toNat >>> i = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt16 hpow)
        rw [hdiv]; rfl
      rw [hge]; simp [show ¬ (16 + i < 32) by omega]
  have hlo : (slotCachePack off reg).toUInt16 = off.toUInt16 := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hto16 : ∀ x : UInt32, x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := fun x => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt16 x
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [hto16, BitVec.getLsbD_setWidth]
    unfold slotCachePack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change (decide (i < 16) && ((decide (i < 32) && off.toUInt16.toBitVec.getLsbD i) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 32 by omega]
  have haddNat : (reg.toUInt32 + 1).toNat = reg.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    change (reg.toNat + 1) % 2 ^ 32 = reg.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold slotCacheValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : (1 : UInt32) ≤ reg.toUInt32 + 1 := by change 1 ≤ (reg.toUInt32 + 1).toNat; omega
    have h11 : reg.toUInt32 + 1 ≤ (11 : UInt32) := by change (reg.toUInt32 + 1).toNat ≤ 11; omega
    exact ⟨h1, h11⟩
  · unfold slotCacheOff; rw [hlo]
  · unfold slotCacheReg; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (reg.toUInt32 + 1 - 1).toUInt8.toNat = reg.toNat
    rw [UInt32.toNat_toUInt8, UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat]; omega

/-- Look up an `.b8` `[r10 + off]` cache hit; returns `0..10` on hit or `0xFF` on miss (zero `Option`). -/
@[inline] private def slotCacheLookup (c : SlotCache) (off : Int16) : UInt8 :=
  let w := slotCacheWord c (slotCacheIdx off)
  if slotCacheValid w && slotCacheOff w == off then slotCacheReg w else 0xFF

private def slotCacheKillRegLoop (dst : Reg) : Nat → SlotCache → SlotCache
  | 0, c => c
  | k + 1, c =>
    let w := slotCacheWord c k
    let c' := if slotCacheValid w && slotCacheReg w == dst then slotCacheSet c k 0 else c
    slotCacheKillRegLoop dst k c'

@[inline] private def slotCacheKillReg (c : SlotCache) (dst : Reg) : SlotCache :=
  if dst == 10 then slotCacheClear c
  else if 68 ≤ c.size && readU32LE c 64 == 0 then c
  else slotCacheKillRegLoop dst 16 c

private theorem slotCacheKillRegLoop_size (dst : Reg) :
    ∀ k c, (slotCacheKillRegLoop dst k c).size = c.size
  | 0, _ => rfl
  | k + 1, c => by
    unfold slotCacheKillRegLoop; rw [slotCacheKillRegLoop_size dst k]
    split
    · exact slotCacheSet_size _ _ _
    · rfl

private theorem slotCacheKillRegLoop_word (dst : Reg) :
    ∀ k c i, i < 16 → 68 ≤ c.size →
      let w' := slotCacheWord (slotCacheKillRegLoop dst k c) i
      if i < k then
        if slotCacheValid (slotCacheWord c i) = true ∧ slotCacheReg (slotCacheWord c i) = dst
        then w' = 0 else w' = slotCacheWord c i
      else w' = slotCacheWord c i
  | 0, _, _, _, _ => by simp [slotCacheKillRegLoop]
  | k + 1, c, i, hi, hsz => by
    unfold slotCacheKillRegLoop; dsimp only
    let cond := slotCacheValid (slotCacheWord c k) && slotCacheReg (slotCacheWord c k) == dst
    let c1 := if cond then slotCacheSet c k 0 else c
    have hsz1 : 68 ≤ c1.size := by
      dsimp only [c1]; split
      · rw [slotCacheSet_size]; exact hsz
      · exact hsz
    have ih := slotCacheKillRegLoop_word dst k c1 i hi hsz1
    by_cases hlt : i < k
    · have hwc1 : slotCacheWord c1 i = slotCacheWord c i := by
        dsimp only [c1]; split
        · exact slotCacheWord_set_ne c k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, hwc1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst heq
        simp only [show i < i + 1 by omega, ↓reduceIte]
        simp only [show ¬ (i < i) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hc : slotCacheValid (slotCacheWord c i) = true ∧ slotCacheReg (slotCacheWord c i) = dst
        · have hcB : cond = true := by simp only [cond, Bool.and_eq_true, beq_iff_eq]; exact hc
          simp only [hc, ↓reduceIte, c1, hcB]; exact slotCacheWord_set_self c i 0 hi hsz
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true => simp only [cond, Bool.and_eq_true, beq_iff_eq] at hcb; exact absurd hcb hc
          simp only [hc, ↓reduceIte, c1, hcB, Bool.false_eq_true]
      · have hwc1 : slotCacheWord c1 i = slotCacheWord c i := by
          dsimp only [c1]; split
          · exact slotCacheWord_set_ne c k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, hwc1, ↓reduceIte] at ih; exact ih

/-- Invalidate ONLY cache entries overlapping `[r10 + storeOff, r10 + storeOff + storeBytes)`. -/
private def slotCacheKillOverlapLoop (storeOff : Int16) (storeBytes : Int) : Nat → SlotCache → SlotCache
  | 0, c => c
  | k + 1, c =>
    let w := slotCacheWord c k
    let c' :=
      if slotCacheValid w then
        let off1 := (slotCacheOff w).toInt
        if off1 + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ off1 then c
        else slotCacheSet c k 0
      else c
    slotCacheKillOverlapLoop storeOff storeBytes k c'

@[inline] private def slotCacheKillOverlap (c : SlotCache) (storeOff : Int16) (w : MemWidth) : SlotCache :=
  if 68 ≤ c.size && readU32LE c 64 == 0 then c
  else slotCacheKillOverlapLoop storeOff (w.bytes.toNat : Int) 16 c

private theorem slotCacheKillOverlapLoop_size (storeOff : Int16) (storeBytes : Int) :
    ∀ k c, (slotCacheKillOverlapLoop storeOff storeBytes k c).size = c.size
  | 0, _ => rfl
  | k + 1, c => by
    unfold slotCacheKillOverlapLoop; rw [slotCacheKillOverlapLoop_size storeOff storeBytes k]
    dsimp only
    split
    · split
      · rfl
      · exact slotCacheSet_size _ _ _
    · rfl

private theorem slotCacheKillOverlapLoop_word (storeOff : Int16) (storeBytes : Int) :
    ∀ k c i, i < 16 → 68 ≤ c.size →
      let w' := slotCacheWord (slotCacheKillOverlapLoop storeOff storeBytes k c) i
      if i < k then
        if slotCacheValid (slotCacheWord c i) = true ∧
           ¬ ((slotCacheOff (slotCacheWord c i)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (slotCacheOff (slotCacheWord c i)).toInt)
        then w' = 0 else w' = slotCacheWord c i
      else w' = slotCacheWord c i
  | 0, _, _, _, _ => by simp [slotCacheKillOverlapLoop]
  | k + 1, c, i, hi, hsz => by
    unfold slotCacheKillOverlapLoop; dsimp only
    let wk := slotCacheWord c k
    let disjK := ((slotCacheOff wk).toInt + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ (slotCacheOff wk).toInt)
    let c1 := if slotCacheValid wk then (if disjK then c else slotCacheSet c k 0) else c
    have hsz1 : 68 ≤ c1.size := by
      dsimp only [c1]; split
      · split
        · exact hsz
        · rw [slotCacheSet_size]; exact hsz
      · exact hsz
    have ih := slotCacheKillOverlapLoop_word storeOff storeBytes k c1 i hi hsz1
    by_cases hlt : i < k
    · have hwc1 : slotCacheWord c1 i = slotCacheWord c i := by
        dsimp only [c1]; split
        · split
          · rfl
          · exact slotCacheWord_set_ne c k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, hwc1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst heq
        simp only [show i < i + 1 by omega, ↓reduceIte]
        simp only [show ¬ (i < i) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hv : slotCacheValid (slotCacheWord c i) = true
        · by_cases hd : (slotCacheOff (slotCacheWord c i)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (slotCacheOff (slotCacheWord c i)).toInt
          · have hdB : disjK = true := by simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq]; exact hd
            simp only [hv, hd, not_true_eq_false, and_false, ↓reduceIte, c1, wk, hdB]
          · have hdB : disjK = false := by
              cases hdb : disjK with
              | false => rfl
              | true => simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq] at hdb; exact absurd hdb hd
            simp only [hv, hd, not_false_eq_true, and_self, ↓reduceIte, c1, wk, hdB, Bool.false_eq_true]
            exact slotCacheWord_set_self c i 0 hi hsz
        · simp only [hv, false_and, ↓reduceIte, c1, wk, Bool.false_eq_true]
      · have hwc1 : slotCacheWord c1 i = slotCacheWord c i := by
          dsimp only [c1]; split
          · split
            · rfl
            · exact slotCacheWord_set_ne c k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, hwc1, ↓reduceIte] at ih; exact ih

/-- Diamond intersection of two `SlotCache`s (`predCount == 2`). -/
private def slotCacheMeetLoop (c1 c2 : SlotCache) : Nat → SlotCache → SlotCache
  | 0, acc => acc
  | k + 1, acc =>
    let w1 := slotCacheWord c1 k
    let acc' := if w1 == slotCacheWord c2 k then slotCacheSet acc k w1 else acc
    slotCacheMeetLoop c1 c2 k acc'

private def slotCacheMeet (c1 c2 : SlotCache) : SlotCache :=
  if 68 ≤ c1.size && 68 ≤ c2.size && (readU32LE c1 64 &&& readU32LE c2 64) == 0 then
    emptySlotCache
  else
    slotCacheMeetLoop c1 c2 16 emptySlotCache

private theorem slotCacheMeetLoop_word (c1 c2 : SlotCache) :
    ∀ k acc i, i < 16 → 68 ≤ acc.size →
      (i < k → slotCacheWord (slotCacheMeetLoop c1 c2 k acc) i =
        if slotCacheWord c1 i = slotCacheWord c2 i then slotCacheWord c1 i else slotCacheWord acc i) ∧
      (k ≤ i → slotCacheWord (slotCacheMeetLoop c1 c2 k acc) i = slotCacheWord acc i)
  | 0, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, acc, i, hi, hsz => by
    unfold slotCacheMeetLoop; dsimp only
    let acc1 := if slotCacheWord c1 k == slotCacheWord c2 k then slotCacheSet acc k (slotCacheWord c1 k) else acc
    have hsz1 : 68 ≤ acc1.size := by
      dsimp only [acc1]; split
      · rw [slotCacheSet_size]; exact hsz
      · exact hsz
    have ih := slotCacheMeetLoop_word c1 c2 k acc1 i hi hsz1
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · by_cases hik : i < k
      · rw [ih.1 hik]
        have hacc1 : slotCacheWord acc1 i = slotCacheWord acc i := by
          dsimp only [acc1]; split
          · exact slotCacheWord_set_ne acc k i _ (by omega)
          · rfl
        rw [hacc1]
      · have heq : i = k := by omega
        subst heq
        rw [ih.2 (Nat.le_refl i)]
        dsimp only [acc1]
        by_cases hweq : slotCacheWord c1 i = slotCacheWord c2 i
        · simp only [beq_iff_eq.mpr hweq, ↓reduceIte]
          rw [slotCacheWord_set_self acc i (slotCacheWord c1 i) hi hsz]; simp [hweq]
        · simp only [beq_false_of_ne hweq, Bool.false_eq_true, ↓reduceIte, hweq]
    · rw [ih.2 (by omega)]
      dsimp only [acc1]; split
      · exact slotCacheWord_set_ne acc k i _ (by omega)
      · rfl

/-- Exact semantic invariant of `SlotCache` on `(p, vm)`. -/
private def spillHolds (p : PackedIrProg) (c : SlotCache) (vm : VmState) : Prop :=
  68 ≤ c.size ∧
  ∀ i : Nat, i < 16 →
    let w := slotCacheWord c i
    slotCacheValid w = true →
      vm.mem.loadWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 (slotCacheOff w).toInt) =
        some (vm.getReg (slotCacheReg w))

private theorem spillHolds_empty (p : PackedIrProg) (vm : VmState) :
    spillHolds p emptySlotCache vm :=
  ⟨by unfold emptySlotCache; rw [zeroByteArray_size]; omega,
   fun i _ hv => by rw [slotCacheWord_empty i, slotCacheValid_zero] at hv; cases hv⟩

private theorem spillHolds_clear (p : PackedIrProg) (c : SlotCache) (vm : VmState) :
    spillHolds p (slotCacheClear c) vm :=
  ⟨slotCacheClear_size c, fun i _ hv => by rw [slotCacheWord_clear c i, slotCacheValid_zero] at hv; cases hv⟩

private theorem spillHolds_sameMemRegs (p : PackedIrProg) (c : SlotCache) (vm1 vm2 : VmState)
    (hm : vm2.mem = vm1.mem) (hr : vm2.regs = vm1.regs) (h : spillHolds p c vm1) :
    spillHolds p c vm2 := by
  refine ⟨h.1, fun i hi hv => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hr]
  rw [hm, hg, hg]; exact h.2 i hi hv

private theorem spillHolds_setReg_kill (p : PackedIrProg) (c : SlotCache) (vm : VmState)
    (dst : Reg) (v : UInt64) (h : spillHolds p c vm) :
    spillHolds p (slotCacheKillReg c dst) (vm.setReg dst v) := by
  unfold slotCacheKillReg
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; exact spillHolds_clear p c _
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases hm0 : (68 ≤ c.size && readU32LE c 64 == 0) = true
    · simp only [hm0, ↓reduceIte]
      have hz : readU32LE c 64 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
      exact ⟨h.1, fun i _ hv => by rw [slotCacheWord_mask_zero c hz i, slotCacheValid_zero] at hv; cases hv⟩
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      have hne10 : dst ≠ 10 := fun h => h10 (beq_iff_eq.mpr h)
      refine ⟨by rw [slotCacheKillRegLoop_size]; exact h.1, fun i hi hv => ?_⟩
      have hk := slotCacheKillRegLoop_word dst 16 c i hi h.1
      simp only [hi, ↓reduceIte] at hk
      by_cases hkill : slotCacheValid (slotCacheWord c i) = true ∧ slotCacheReg (slotCacheWord c i) = dst
      · simp only [hkill] at hk
        rw [hk, slotCacheValid_zero] at hv; cases hv
      · simp only [hkill, ↓reduceIte] at hk
        rw [hk] at hv ⊢
        have hneReg : slotCacheReg (slotCacheWord c i) ≠ dst := fun heq => hkill ⟨hv, heq⟩
        rw [vmState_getReg_setReg_ne vm dst 10 v hne10.symm, vmState_getReg_setReg_ne vm dst _ v hneReg]
        exact h.2 i hi hv

private theorem spillHolds_r10_store_disjoint (p : PackedIrProg) (c : SlotCache) (vm : VmState)
    (mem' : GuestMem) (w : MemWidth) (off : Int16) (val : UInt64)
    (hstore : vm.mem.storeWithCfg p.cfg w (vm.getReg 10 + sextInt64 off.toInt) val = some mem')
    (h : spillHolds p c vm) :
    spillHolds p (slotCacheKillOverlap c off w) { vm with mem := mem' } := by
  unfold slotCacheKillOverlap
  by_cases hm0 : (68 ≤ c.size && readU32LE c 64 == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hz : readU32LE c 64 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
    exact ⟨h.1, fun i _ hv => by rw [slotCacheWord_mask_zero c hz i, slotCacheValid_zero] at hv; cases hv⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [slotCacheKillOverlapLoop_size]; exact h.1, fun i hi hv => ?_⟩
    have hk := slotCacheKillOverlapLoop_word off (w.bytes.toNat : Int) 16 c i hi h.1
    simp only [hi, ↓reduceIte] at hk
    by_cases hov : slotCacheValid (slotCacheWord c i) = true ∧
        ¬ ((slotCacheOff (slotCacheWord c i)).toInt + 8 ≤ off.toInt ∨
           off.toInt + (w.bytes.toNat : Int) ≤ (slotCacheOff (slotCacheWord c i)).toInt)
    · simp only [hov] at hk
      rw [hk, slotCacheValid_zero] at hv; cases hv
    · simp only [hov, ↓reduceIte] at hk
      rw [hk] at hv ⊢
      have hdisj : (slotCacheOff (slotCacheWord c i)).toInt + 8 ≤ off.toInt ∨
          off.toInt + (w.bytes.toNat : Int) ≤ (slotCacheOff (slotCacheWord c i)).toInt :=
        Classical.byContradiction fun hnd => hov ⟨hv, hnd⟩
      exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg vm.mem mem' (vm.getReg 10)
        (slotCacheOff (slotCacheWord c i)) off w val _ (h.2 i hi hv) hstore hdisj

/-- Forward abstract transfer for `spillForwardPass` (O(1) zero-alloc clear on non-`r10` stores!). -/
private def spillTransferOp (_ : PackedIrProg) (c : SlotCache) (op : IrOpView) : SlotCache :=
  match op with
  | .fastFrameStoreReg .b8 src off =>
    let c1 := slotCacheKillOverlap c off .b8
    if src.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off src) else c1
  | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    slotCacheKillOverlap c off w
  | .stx w dst src off =>
    if dst == 10 then
      match w with
      | .b8 =>
        let c1 := slotCacheKillOverlap c off .b8
        if src.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off src) else c1
      | _ => slotCacheKillOverlap c off w
    else slotCacheClear c
  | .stImm w dst off _ =>
    if dst == 10 then slotCacheKillOverlap c off w else slotCacheClear c
  | .fastFrameLoad .b8 dst off =>
    let c1 := slotCacheKillReg c dst
    if dst != 10 && dst.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off dst) else c1
  | .ldx w dst src off =>
    if w == .b8 && src == 10 then
      let c1 := slotCacheKillReg c dst
      if dst != 10 && dst.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off dst) else c1
    else slotCacheKillReg c dst
  | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ =>
    slotCacheKillReg c dst
  | .frameBump _ => slotCacheClear c
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => c
  | _ => slotCacheClear c

/-- Single-slot stack spill reload forwarder (`[r10 + off]` `.b8` → `mov64 dst, cachedReg`). -/
private def spillRewriteOp (_ : PackedIrProg) (c : SlotCache) (op : IrOpView) : IrOpView :=
  match op with
  | .ldx w dst src off =>
    if w == .b8 && src == 10 then
      let reg := slotCacheLookup c off
      if reg.toNat < 11 then .alu64Reg .mov dst reg else op
    else op
  | .fastFrameLoad .b8 dst off =>
    let reg := slotCacheLookup c off
    if reg.toNat < 11 then .alu64Reg .mov dst reg else op
  | _ => op

private theorem spillRewriteOp_wf (p : PackedIrProg) (c : SlotCache) (op : IrOpView)
    (hne : spillRewriteOp p c op ≠ op) : (spillRewriteOp p c op).WellFormed := by
  cases op with
  | ldx w dst src off =>
    dsimp only [spillRewriteOp] at hne ⊢
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte] at hne ⊢
      by_cases hlt : (slotCacheLookup c off).toNat < 11
      · simp only [hlt, ↓reduceIte]; trivial
      · simp only [hlt, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      dsimp only [spillRewriteOp] at hne ⊢
      by_cases hlt : (slotCacheLookup c off).toNat < 11
      · simp only [hlt, ↓reduceIte]; trivial
      · simp only [hlt, ↓reduceIte] at hne; exact absurd rfl hne
    | _ => exact absurd rfl hne
  | _ => exact absurd rfl hne

private theorem spillRewriteOp_emp (p : PackedIrProg) (c : SlotCache) (op : IrOpView) :
    (spillRewriteOp p c op == .empty) = (op == .empty) := by
  cases op with
  | ldx w dst src off =>
    dsimp only [spillRewriteOp]
    split
    · split <;> rfl
    · rfl
  | fastFrameLoad w dst off =>
    cases w with
    | b8 => dsimp only [spillRewriteOp]; split <;> rfl
    | _ => rfl
  | _ => rfl

private theorem spillRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (c : SlotCache) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hholds : spillHolds p c st.vm) :
    stepOpView p' sys (spillRewriteOp p c (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hhit : ∀ (off : Int16), (slotCacheLookup c off).toNat < 11 →
      st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) =
        some (st.vm.getReg (slotCacheLookup c off)) := fun off hlt => by
    unfold slotCacheLookup at hlt ⊢; dsimp only at hlt ⊢
    split at hlt
    · rename_i hc
      simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hidx : slotCacheIdx off < 16 := Nat.mod_lt _ (by decide)
      have h2 := hholds.2 (slotCacheIdx off) hidx hc.1
      rwa [hc.2] at h2
    · exact absurd hlt (by decide)
  cases hop : p.getSlot st.vm.pc with
  | ldx w dst src off =>
    dsimp only [spillRewriteOp]
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte]
      have hw : w = .b8 := by
        have h1 := (Bool.and_eq_true _ _).mp hcond
        cases w with | b8 => rfl | _ => cases h1.1
      have h10 : src = 10 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst hw; subst h10
      by_cases hlt : (slotCacheLookup c off).toNat < 11
      · simp only [hlt, ↓reduceIte, stepOpView, evalAlu64, IrOpView.slotSpan, hgr, Bool.false_and, hhit off hlt]
      · simp only [hlt, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.ldx .b8 dst 10 off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      dsimp only [spillRewriteOp]
      by_cases hlt : (slotCacheLookup c off).toNat < 11
      · simp only [hlt, ↓reduceIte, stepOpView, evalAlu64, IrOpView.slotSpan, hgr, Bool.false_and, hhit off hlt]
      · simp only [hlt, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.fastFrameLoad .b8 dst off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      dsimp only [spillRewriteOp]
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    dsimp only [spillRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

private theorem spillTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (c : SlotCache) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : spillHolds p c st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      spillHolds p (spillTransferOp p c (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      spillHolds p (spillTransferOp p c (p.getSlot st.vm.pc)) st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hstoreB8 : ∀ (src : Reg) (off : Int16) (mem' : GuestMem),
      st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) = some mem' →
      spillHolds p (let c1 := slotCacheKillOverlap c off .b8;
        if src.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off src) else c1)
        { st.vm with mem := mem' } := by
    intro src off mem' hst
    have hdisj := spillHolds_r10_store_disjoint p c st.vm mem' .b8 off (st.vm.getReg src) hst hholds
    dsimp only; split
    · rename_i hsrcLt
      refine ⟨by rw [slotCacheSet_size]; exact hdisj.1, fun i hi hv => ?_⟩
      by_cases heq : i = slotCacheIdx off
      · subst heq
        rw [slotCacheWord_set_self _ (slotCacheIdx off) _ (by unfold slotCacheIdx; exact Nat.mod_lt _ (by decide)) hdisj.1]
        obtain ⟨_, hoff, hreg⟩ := slotCachePack_unpack off src hsrcLt
        rw [hoff, hreg]
        exact guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem mem' _ (st.vm.getReg src) hst
      · rw [slotCacheWord_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hdisj.2 i hi hv
    · exact hdisj
  have hloadB8 : ∀ (dst : Reg) (off : Int16) (v : UInt64),
      st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) = some v →
      spillHolds p (let c1 := slotCacheKillReg c dst;
        if dst != 10 && dst.toNat < 11 then slotCacheSet c1 (slotCacheIdx off) (slotCachePack off dst) else c1)
        (st.vm.setReg dst v) := by
    intro dst off v hld
    have hkill := spillHolds_setReg_kill p c st.vm dst v hholds
    dsimp only; split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      refine ⟨by rw [slotCacheSet_size]; exact hkill.1, fun i hi hv => ?_⟩
      by_cases heq : i = slotCacheIdx off
      · subst heq
        rw [slotCacheWord_set_self _ (slotCacheIdx off) _ (by unfold slotCacheIdx; exact Nat.mod_lt _ (by decide)) hkill.1]
        obtain ⟨_, hoff, hreg⟩ := slotCachePack_unpack off dst hc.2
        rw [hoff, hreg,
            vmState_getReg_setReg_ne st.vm dst 10 v hc.1.symm,
            vmState_getReg_setReg_self st.vm dst v (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega)]
        exact hld
      · rw [slotCacheWord_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hkill.2 i hi hv
    · exact hkill
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | frameBump _ | macroOp _ _ _ _ _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact ⟨fun _ => spillHolds_clear p c _, fun _ _ _ => spillHolds_clear p c _⟩
  | fastFrameStoreReg w src off =>
    cases w with
    | b8 =>
      simp only [stepOpView, spillTransferOp, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
    | _ =>
      simp only [stepOpView, spillTransferOp, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg _ (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl
          (spillHolds_r10_store_disjoint p c st.vm mem' _ off _ hst hholds)
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, spillTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact spillHolds_sameMemRegs p _ _ _ rfl rfl
        (spillHolds_r10_store_disjoint p c st.vm mem' w off _ hst hholds)
  | stx w dst src off =>
    dsimp only [spillTransferOp]
    by_cases h10 : (dst == 10) = true
    · simp only [h10, ↓reduceIte]
      have hd10 : dst = 10 := beq_iff_eq.mp h10
      subst hd10
      cases w with
      | b8 =>
        simp only [stepOpView, hgr]
        cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some mem' =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact spillHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
      | _ =>
        simp only [stepOpView, hgr]
        cases hst : st.vm.mem.storeWithCfg p.cfg _ (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some mem' =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact spillHolds_sameMemRegs p _ _ _ rfl rfl
            (spillHolds_r10_store_disjoint p c st.vm mem' _ off _ hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => spillHolds_clear p c _, fun _ _ _ => spillHolds_clear p c _⟩
  | stImm w dst off imm =>
    dsimp only [spillTransferOp]
    by_cases h10 : (dst == 10) = true
    · simp only [h10, ↓reduceIte]
      have hd10 : dst = 10 := beq_iff_eq.mp h10
      subst hd10
      simp only [stepOpView, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl
          (spillHolds_r10_store_disjoint p c st.vm mem' w off _ hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => spillHolds_clear p c _, fun _ _ _ => spillHolds_clear p c _⟩
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      simp only [stepOpView, spillTransferOp, hgr]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    | _ =>
      simp only [stepOpView, spillTransferOp, hgr]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl (spillHolds_setReg_kill p c st.vm dst _ hholds)
  | ldx w dst src off =>
    dsimp only [spillTransferOp]
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte]
      have hw : w = .b8 := by
        have h1 := (Bool.and_eq_true _ _).mp hcond
        cases w with | b8 => rfl | _ => cases h1.1
      have h10 : src = 10 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst hw; subst h10
      simp only [stepOpView, hgr]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, stepOpView, hgr]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact spillHolds_sameMemRegs p _ _ _ rfl rfl (spillHolds_setReg_kill p c st.vm dst _ hholds)
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, spillTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact spillHolds_sameMemRegs p _ _ _ rfl rfl (spillHolds_setReg_kill p c st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, spillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact spillHolds_sameMemRegs p _ _ _ rfl rfl (spillHolds_setReg_kill p c st.vm dst _ hholds)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, spillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact spillHolds_sameMemRegs p c st.vm _ rfl rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, spillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact spillHolds_sameMemRegs p c st.vm _ rfl rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, spillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact spillHolds_sameMemRegs p c st.vm _ rfl rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact spillHolds_sameMemRegs p c st.vm _ rfl rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, spillTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact spillHolds_sameMemRegs p c st.vm _ rfl rfl hholds

private def spillForwardSpec : RpoDataflowSpec where
  name           := "spillForward"
  State          := SlotCache
  empty          := emptySlotCache
  holds          := spillHolds
  holds_empty    := spillHolds_empty
  meet           := slotCacheMeet
  meet_left      := fun p c1 c2 vm h1 => by
    unfold slotCacheMeet; split
    · exact spillHolds_empty p vm
    · refine ⟨by
        have hsz : ∀ k acc, 68 ≤ acc.size → 68 ≤ (slotCacheMeetLoop c1 c2 k acc).size := fun k => by
          induction k with
          | zero => intro _ h; exact h
          | succ k ih =>
            intro acc h; unfold slotCacheMeetLoop; apply ih; split
            · rw [slotCacheSet_size]; exact h
            · exact h
        exact hsz 16 emptySlotCache (by unfold emptySlotCache; rw [zeroByteArray_size]; omega),
        fun i hi hv => ?_⟩
      have hm := (slotCacheMeetLoop_word c1 c2 16 emptySlotCache i hi
        (by unfold emptySlotCache; rw [zeroByteArray_size]; omega)).1 hi
      rw [hm] at hv ⊢
      by_cases hweq : slotCacheWord c1 i = slotCacheWord c2 i
      · simp only [hweq, ↓reduceIte] at hv ⊢
        rw [← hweq] at hv ⊢
        exact h1.2 i hi hv
      · simp only [hweq, ↓reduceIte] at hv
        rw [slotCacheWord_empty i, slotCacheValid_zero] at hv; cases hv
  meet_right     := fun p c1 c2 vm h2 => by
    unfold slotCacheMeet; split
    · exact spillHolds_empty p vm
    · refine ⟨by
        have hsz : ∀ k acc, 68 ≤ acc.size → 68 ≤ (slotCacheMeetLoop c1 c2 k acc).size := fun k => by
          induction k with
          | zero => intro _ h; exact h
          | succ k ih =>
            intro acc h; unfold slotCacheMeetLoop; apply ih; split
            · rw [slotCacheSet_size]; exact h
            · exact h
        exact hsz 16 emptySlotCache (by unfold emptySlotCache; rw [zeroByteArray_size]; omega),
        fun i hi hv => ?_⟩
      have hm := (slotCacheMeetLoop_word c1 c2 16 emptySlotCache i hi
        (by unfold emptySlotCache; rw [zeroByteArray_size]; omega)).1 hi
      rw [hm] at hv ⊢
      by_cases hweq : slotCacheWord c1 i = slotCacheWord c2 i
      · simp only [hweq, ↓reduceIte] at hv ⊢
        exact h2.2 i hi hv
      · simp only [hweq, ↓reduceIte] at hv
        rw [slotCacheWord_empty i, slotCacheValid_zero] at hv; cases hv
  rewriteOp      := spillRewriteOp
  rewrite_wf     := spillRewriteOp_wf
  rewrite_emp    := spillRewriteOp_emp
  rewrite_step   := spillRewriteOp_step
  transferOp     := spillTransferOp
  transfer_sound := spillTransferOp_sound

/-- **Pass 2 (`spillForwardPass`):** Universal zero-validator stack-disjoint RPO spill reload
    forwarding pass (64-byte unboxed 16-entry `SlotCache`, diamond meet, active with `hasCallReg`). -/
def spillForwardPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkRpoDataflowPass spillForwardSpec

theorem spillForwardPass_numSlots_eq (p : PackedIrProg) :
    (spillForwardPass.run p).numSlots = p.numSlots :=
  mkRpoDataflowPass_numSlots_eq spillForwardSpec p

/-! ## 5. Pass 3: `frameAndWindowRcePass` (`r10` Frame Lowering + Strict `O(N)` Dual-Window Coalescing) -/

/-- Exact single-slot lowering relation for `frameAndWindowRcePass`. -/
private def FrameWinSlotRel (op' op : IrOpView) : Prop :=
  op' = op ∨
  (∃ w dst off, op = .ldx w dst 10 off ∧ op' = .fastFrameLoad w dst off) ∨
  (∃ w src off, op = .stx w 10 src off ∧ op' = .fastFrameStoreReg w src off) ∨
  (∃ w off imm, op = .stImm w 10 off imm ∧ op' = .fastFrameStoreImm w off imm) ∨
  (∃ delta, op = .alu64Imm .add 10 delta ∧ op' = .frameBump delta) ∨
  (∃ ws w dst base off delta, ws.toNat < 2 ∧ op = .ldx w dst base off ∧ op' = .fastWinLoad ws w dst base off delta) ∨
  (∃ ws w base src off delta, ws.toNat < 2 ∧ op = .stx w base src off ∧ op' = .fastWinStoreReg ws w base src off delta) ∨
  (∃ ws w base off delta imm, ws.toNat < 2 ∧ op = .stImm w base off imm ∧ op' = .fastWinStoreImm ws w base off delta imm)

private theorem frameWinSlotRel_emp {op' op : IrOpView} (h : FrameWinSlotRel op' op) :
    (op' == .empty) = (op == .empty) := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

/-- Erased-`Prop` accumulator for `frameAndWindowRcePass` (runtime size = 1 `PackedIrProg`). -/
private structure FrameWinAcc (p : PackedIrProg) (mprot : BitSet) where
  prog       : PackedIrProg
  hdr        : ProgHeaderEq prog p
  emptyEq    : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRel    : ∀ q < p.numSlots, FrameWinSlotRel (prog.getSlot q) (p.getSlot q)

private def frameWinWrite {p : PackedIrProg} {mprot : BitSet}
    (acc : FrameWinAcc p mprot) (pc : Nat) (op' : IrOpView)
    (hsz : 16 * pc + 16 ≤ p.slots.size) (hunp : mprot.test pc = false)
    (hwf : op'.WellFormed) (hrel : FrameWinSlotRel op' (p.getSlot pc)) :
    FrameWinAcc p mprot :=
  have hlt' : 16 * pc + 16 ≤ acc.prog.slots.size := by rw [acc.hdr.slotsSz_eq]; exact hsz
  have hself : (acc.prog.setSlot pc op').getSlot pc = op' :=
    PackedIrProg.getSlot_setSlot_self acc.prog pc op' hlt' hwf
  { prog := acc.prog.setSlot pc op'
    hdr := acc.hdr.setSlot pc op'
    emptyEq := fun q => by
      by_cases he : q = pc
      · subst he; rw [hself]; exact frameWinSlotRel_emp hrel
      · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm he)]
        exact acc.emptyEq q
    macroTails := fun q hq => by
      by_cases he : q = pc
      · subst he; rw [hunp] at hq; cases hq
      · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm he)]
        exact acc.macroTails q hq
    slotRel := fun q hq => by
      by_cases he : q = pc
      · subst he; rw [hself]; exact hrel
      · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm he)]
        exact acc.slotRel q hq }

/-- Unboxed straight-line memory run summary for a single base register `r ∈ [0, 9]`. -/
private structure WinRunSummary where
  base    : Reg
  firstPc : UInt32
  lastPc  : UInt32
  minOff  : Int32
  maxEnd  : Int32
  count   : UInt32
  deriving Inhabited

@[inline] private def noRunId : UInt32 := 0xFFFFFFFF

/-- Bitmask of registers written by `op` (`0..10`), used to close active `regRun` intervals. -/
@[inline] private def winOpDefMask (op : IrOpView) : UInt16 :=
  match op with
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .fusedCmpBranch _ _ _ _ dst _ _ _ _ => regBit dst
  | .frameBump _ => regBit 10
  | .callImm _ | .callSyscall _ | .callReg _ => callClobberMask
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => regBit r0 ||| regBit r1
    | .winLoadPair64 => regBit r1 ||| regBit r2
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => regBit r0
  | _ => 0

/-- Clear active `regRun[0..9]` entries for every register in `defMask`. -/
@[inline] private def closeDefRuns (regRun : Array UInt32) (defMask : UInt16) : Array UInt32 :=
  Id.run do
    let mut rr := regRun
    if defMask != 0 then
      for r in [0 : 10] do
        if (defMask &&& ((1 : UInt16) <<< r.toUInt16)) != 0 then
          rr := rr.set! r noRunId
    return rr

/-- Scan one basic block `[startPc, endPc)` in strict `O(blockLen)` time, collecting
    straight-line `r0..r9` memory runs (freely crossing interleaved ALU, `MacroOp`, and `.fastFrame*` ops,
    and strictly excluding `r10`!) and assigning the 2 highest-benefit overlapping runs to `win0` / `win1`. -/
private def scanBlockWinRuns (p : PackedIrProg) (startPc endPc : Nat) :
    Array UInt32 × Array UInt32 × Array WinRunSummary × ByteArray := Id.run do
  let mut regRun : Array UInt32 := Array.replicate 10 noRunId
  let mut runs : Array WinRunSummary := #[]
  let mut pcs : Array UInt32 := #[]
  let mut opRunId : Array UInt32 := #[]
  let mut cur := startPc
  let mut rem := endPc - startPc
  while rem > 0 && cur < endPc do
    let op := p.getSlot cur
    pcs := pcs.push cur.toUInt32
    -- Extract `(isMem, base, off, widthBytes)` for `r0..r9` ONLY (`r10` excluded from `WindowedRce`!)
    let (isWinCand, base, off, wBytes) : Bool × Reg × Int16 × Nat :=
      match op with
      | .ldx w _ src off => (src.toNat < 10, src, off, w.bytes.toNat)
      | .stx w dst _ off => (dst.toNat < 10, dst, off, w.bytes.toNat)
      | .stImm w dst off _ => (dst.toNat < 10, dst, off, w.bytes.toNat)
      | _ => (false, 0, 0, 0)
    if isWinCand then
      let bIdx := base.toNat
      let curRid := regRun[bIdx]!
      let offI := off.toInt
      let endI := offI + (wBytes : Int)
      let mut assignedRid := noRunId
      if curRid != noRunId && curRid.toNat < runs.size then
        let r := runs[curRid.toNat]!
        let newMin := if offI < r.minOff.toInt then offI else r.minOff.toInt
        let newMax := if endI > r.maxEnd.toInt then endI else r.maxEnd.toInt
        if newMax - newMin ≤ 65535 then
          runs := runs.set! curRid.toNat
            { r with lastPc := cur.toUInt32, minOff := Int32.ofInt newMin,
                     maxEnd := Int32.ofInt newMax, count := r.count + 1 }
          assignedRid := curRid
      if assignedRid == noRunId then
        let rid := runs.size.toUInt32
        runs := runs.push {
          base, firstPc := cur.toUInt32, lastPc := cur.toUInt32,
          minOff := Int32.ofInt offI, maxEnd := Int32.ofInt endI, count := 1
        }
        regRun := regRun.set! bIdx rid
        assignedRid := rid
      opRunId := opRunId.push assignedRid
    else
      opRunId := opRunId.push noRunId
    -- Close runs for any base register overwritten by `op` (and close all at calls/terminators)
    let defM := winOpDefMask op
    if cfgOpIsTerminator op || (match op with | .callImm _ | .callSyscall _ | .callReg _ => true | _ => false) then
      regRun := Array.replicate 10 noRunId
    else if defM != 0 then
      regRun := closeDefRuns regRun defM
    let stride := cfgOpStride op
    cur := cur + stride
    rem := rem - 1
  -- Strict `O(runs.size)` greedy 2-slot (`win0`, `win1`) interval assignment promoting all `count ≥ 1`
  -- runs (with multi-access `count ≥ 2` runs evicting `count == 1` runs on contention)
  -- (`0` = none, `1` = `win0`, `2` = `win1`, initialized via `zeroByteArray`)
  let mut runWin := zeroByteArray runs.size
  let mut w0End : UInt32 := 0
  let mut w0Cnt : UInt32 := 0
  let mut w0Rid : UInt32 := noRunId
  let mut w1End : UInt32 := 0
  let mut w1Cnt : UInt32 := 0
  let mut w1Rid : UInt32 := noRunId
  for rid in [0 : runs.size] do
    let r := runs[rid]!
    if r.count ≥ 1 then
      if w0Rid == noRunId || w0End < r.firstPc then
        runWin := runWin.set! rid 1
        w0End := r.lastPc; w0Cnt := r.count; w0Rid := rid.toUInt32
      else if w1Rid == noRunId || w1End < r.firstPc then
        runWin := runWin.set! rid 2
        w1End := r.lastPc; w1Cnt := r.count; w1Rid := rid.toUInt32
      else if r.count > w0Cnt && w0Cnt ≤ w1Cnt then
        runWin := runWin.set! w0Rid.toNat 0
        runWin := runWin.set! rid 1
        w0End := r.lastPc; w0Cnt := r.count; w0Rid := rid.toUInt32
      else if r.count > w1Cnt then
        runWin := runWin.set! w1Rid.toNat 0
        runWin := runWin.set! rid 2
        w1End := r.lastPc; w1Cnt := r.count; w1Rid := rid.toUInt32
  return (pcs, opRunId, runs, runWin)

/-- Check if `[r10 + off, r10 + off + w)` is in-frame (v0/v3 fixed frames or tracked v1/v2 dynamic frames). -/
@[inline] private def isFastFrameEligible (p : PackedIrProg) (frameDepth : Int)
    (off : Int16) (w : MemWidth) : Bool :=
  if !p.version.manualStackFrameBump then
    -(p.cfg.stackFrameSize : Int) ≤ off.toInt && off.toInt + (w.bytes.toNat : Int) ≤ 0
  else
    frameDepth < 0 && -(p.cfg.stackFrameSize : Int) ≤ frameDepth &&
    0 ≤ off.toInt && off.toInt + (w.bytes.toNat : Int) ≤ -frameDepth

/-- Apply verified `r10` frame lowering + dual-window (`win0`/`win1`) rewriting over one block's `pcs`. -/
private def rewriteFrameWinBlockLoop (p : PackedIrProg) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots)
    (pcs opRunId : Array UInt32) (runs : Array WinRunSummary) (runWin : ByteArray) :
    Nat → Nat → Int → FrameWinAcc p mprot → FrameWinAcc p mprot
  | 0, _, _, acc => acc
  | rem + 1, idx, frameDepth, acc =>
    if idx < pcs.size then
      let pc := pcs[idx]!.toNat
      let op := p.getSlot pc
      let nextDepth : Int :=
        match op with
        | .alu64Imm .add 10 delta | .frameBump delta => frameDepth + delta.toInt
        | .callImm _ | .callSyscall _ | .callReg _ => 0
        | _ => frameDepth
      let acc' :=
        if hpc : pc < p.numSlots then
          if hunp : mprot.test pc = false then
            have hslot : 16 * pc + 16 ≤ p.slots.size := by rw [hsz]; omega
            match hop : op with
            | .alu64Imm .add 10 delta =>
              if p.version.manualStackFrameBump then
                frameWinWrite acc pc (.frameBump delta) hslot hunp trivial
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨delta, hop, rfl⟩)))))
              else acc
            | .ldx w dst src off =>
              if h10 : src = 10 then
                if isFastFrameEligible p frameDepth off w then
                  frameWinWrite acc pc (.fastFrameLoad w dst off) hslot hunp trivial
                    (Or.inr (Or.inl ⟨w, dst, off, h10 ▸ hop, rfl⟩))
                else acc
              else
                let rid := if idx < opRunId.size then opRunId[idx]!.toNat else runs.size
                let tag := if rid < runs.size && rid < runWin.size then runWin.get! rid else 0
                if htag : tag = 1 ∨ tag = 2 then
                  let ws : UInt8 := if tag == 1 then 0 else 1
                  have hws : ws.toNat < 2 := by dsimp only [ws]; split <;> decide
                  let minOff := runs[rid]!.minOff.toInt
                  let dInt := off.toInt - minOff
                  if 0 ≤ dInt && dInt < 65536 then
                    frameWinWrite acc pc (.fastWinLoad ws w dst src off dInt.toNat.toUInt16) hslot hunp hws
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ws, w, dst, src, off, dInt.toNat.toUInt16, hws, hop, rfl⟩))))))
                  else acc
                else acc
            | .stx w dst src off =>
              if h10 : dst = 10 then
                if isFastFrameEligible p frameDepth off w then
                  frameWinWrite acc pc (.fastFrameStoreReg w src off) hslot hunp trivial
                    (Or.inr (Or.inr (Or.inl ⟨w, src, off, h10 ▸ hop, rfl⟩)))
                else acc
              else
                let rid := if idx < opRunId.size then opRunId[idx]!.toNat else runs.size
                let tag := if rid < runs.size && rid < runWin.size then runWin.get! rid else 0
                if htag : tag = 1 ∨ tag = 2 then
                  let ws : UInt8 := if tag == 1 then 0 else 1
                  have hws : ws.toNat < 2 := by dsimp only [ws]; split <;> decide
                  let minOff := runs[rid]!.minOff.toInt
                  let dInt := off.toInt - minOff
                  if 0 ≤ dInt && dInt < 65536 then
                    frameWinWrite acc pc (.fastWinStoreReg ws w dst src off dInt.toNat.toUInt16) hslot hunp hws
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ws, w, dst, src, off, dInt.toNat.toUInt16, hws, hop, rfl⟩)))))))
                  else acc
                else acc
            | .stImm w dst off imm =>
              if h10 : dst = 10 then
                if isFastFrameEligible p frameDepth off w then
                  frameWinWrite acc pc (.fastFrameStoreImm w off imm) hslot hunp trivial
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, off, imm, h10 ▸ hop, rfl⟩))))
                else acc
              else
                let rid := if idx < opRunId.size then opRunId[idx]!.toNat else runs.size
                let tag := if rid < runs.size && rid < runWin.size then runWin.get! rid else 0
                if htag : tag = 1 ∨ tag = 2 then
                  let ws : UInt8 := if tag == 1 then 0 else 1
                  have hws : ws.toNat < 2 := by dsimp only [ws]; split <;> decide
                  let minOff := runs[rid]!.minOff.toInt
                  let dInt := off.toInt - minOff
                  if 0 ≤ dInt && dInt < 65536 then
                    frameWinWrite acc pc (.fastWinStoreImm ws w dst off dInt.toNat.toUInt16 imm) hslot hunp hws
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ws, w, dst, off, dInt.toNat.toUInt16, imm, hws, hop, rfl⟩)))))))
                  else acc
                else acc
            | _ => acc
          else acc
        else acc
      rewriteFrameWinBlockLoop p mprot hsz pcs opRunId runs runWin rem (idx + 1) nextDepth acc'
    else acc

private def frameWinBlocksLoop (p : PackedIrProg) (cfg : CfgSummary) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) :
    Nat → Nat → FrameWinAcc p mprot → FrameWinAcc p mprot
  | 0, _, acc => acc
  | rem + 1, b, acc =>
    if b < cfg.blockStart.size && b < cfg.blockEnd.size then
      let s := cfg.blockStart[b]!.toNat
      let e := cfg.blockEnd[b]!.toNat
      let (pcs, opRunId, runs, runWin) := scanBlockWinRuns p s e
      let acc' := rewriteFrameWinBlockLoop p mprot hsz pcs opRunId runs runWin pcs.size 0 0 acc
      frameWinBlocksLoop p cfg mprot hsz rem (b + 1) acc'
    else acc

private def runFrameWinAccWith (p : PackedIrProg) (cfg : CfgSummary) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) : FrameWinAcc p mprot :=
  let initAcc : FrameWinAcc p mprot := {
    prog := p
    hdr := ProgHeaderEq.refl p
    emptyEq := fun _ => rfl
    macroTails := fun _ _ => rfl
    slotRel := fun _ _ => Or.inl rfl
  }
  frameWinBlocksLoop p cfg mprot hsz cfg.numBlocks 0 initAcc

private def runFrameWinAcc (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots) :
    FrameWinAcc p (buildMacroProtected p) :=
  runFrameWinAccWith p (buildBlockBoundsOnly p) (buildMacroProtected p) hsz

/-- Run `frameAndWindowRcePass` on `p : PackedIrProg`. -/
def runFrameAndWindowRcePass (p : PackedIrProg) : PackedIrProg :=
  if hsz : p.slots.size = 16 * p.numSlots then
    (runFrameWinAcc p hsz).prog
  else p

private theorem runFrameAndWindowRcePass_hdr (p : PackedIrProg) :
    ProgHeaderEq (runFrameAndWindowRcePass p) p := by
  unfold runFrameAndWindowRcePass; split
  · exact (runFrameWinAcc p _).hdr
  · exact ProgHeaderEq.refl p

private theorem stepOpView_frameWinRel (p' p : PackedIrProg) (sys : SyscallHandler)
    (op' op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (hvalid : PackedIrStateValid st) (hrel : FrameWinSlotRel op' op) :
    stepOpView p' sys op' st false = stepOpView p sys op st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hwinValid : ∀ ws lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
    intro ws lw hw
    unfold PackedIrState.getWin at hw
    have hv0 : WinValid st.vm lw := by
      split at hw
      · exact hvalid.1 lw hw
      · exact hvalid.2 lw hw
    exact winValid_of_memLayoutEq hv0 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hrel with rfl | ⟨w, dst, off, rfl, rfl⟩ | ⟨w, src, off, rfl, rfl⟩ |
    ⟨w, off, imm, rfl, rfl⟩ | ⟨delta, rfl, rfl⟩ |
    ⟨ws, w, dst, base, off, delta, _, rfl, rfl⟩ |
    ⟨ws, w, base, src, off, delta, _, rfl, rfl⟩ |
    ⟨ws, w, base, off, delta, imm, _, rfl, rfl⟩
  · exact stepOpView_congr_prog p' p sys op' st false hhdr hemp hmprot
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hld : execFastWinLoad { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta =
          st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) := by
        rw [execFastWinLoad_eq_load _ _ (hwinValid ws)]
        unfold GuestMem.loadWithCfg; simp [hgap, hgr]
      rw [hld]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta (st.vm.getReg src) =
          st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) := by
        rw [execFastWinStore_eq_store _ _ (hwinValid ws)]
        unfold GuestMem.storeWithCfg; simp [hgap, hgr]
      rw [hst]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta (sext32To64 imm) =
          st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
        rw [execFastWinStore_eq_store _ _ (hwinValid ws)]
        unfold GuestMem.storeWithCfg; simp [hgap, hgr]
      rw [hst]

private theorem frameWinAcc_sound (p : PackedIrProg) (mprot : BitSet)
    (hmprot : MacroProtectedSpec p mprot) (hsz : p.slots.size = 16 * p.numSlots)
    (acc : FrameWinAcc p mprot) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel acc.prog sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
      let p' := acc.prog
      let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
        st1 = st2 ∧ PackedIrStateValid st2
      apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
      · intro st st2 ⟨hstEq, hval⟩
        subst hstEq
        have hstepEq : stepPackedIr p' sys st = stepPackedIr p sys st := by
          unfold stepPackedIr
          rw [acc.hdr.numSlots_eq, acc.hdr.isLeader_eq, acc.emptyEq,
              acc.hdr.version_eq, acc.hdr.rawText_eq]
          split; · rfl
          split; · rfl
          rename_i hcu hpcGe
          have hpcLt : st.vm.pc < p.numSlots := by omega
          split
          · split; · rfl
            cases decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => rfl
            | ok insn =>
              exact stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true acc.hdr acc.emptyEq
                (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases insn <;> cases h)
          · have hval0 : PackedIrStateValid { st with coldMidBlock := false } := hval
            exact stepOpView_frameWinRel p' p sys (p'.getSlot st.vm.pc) (p.getSlot st.vm.pc)
              { st with coldMidBlock := false } acc.hdr acc.emptyEq
              (fun hm => by
                have hmp := hmprot st.vm.pc hpcLt hm
                have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
                  by_cases hltq : q < p.numSlots
                  · exact acc.macroTails q (hq hltq)
                  · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                    rw [acc.hdr.slotsSz_eq]
                    have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                    simp [hge]
                exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩)
              hval0 (acc.slotRel st.vm.pc hpcLt)
        rw [hstepEq]
        cases hres : stepPackedIr p sys st with
        | halt c v => exact ⟨rfl, rfl⟩
        | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
        | cont st' =>
          exact ⟨rfl, (stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).1 hres⟩
        | contSpan e st' sv =>
          exact ⟨rfl, ⟨rfl, ((stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).2.1 e sv hres).1⟩, fun _ => rfl⟩
      · exact ⟨rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

/-- **Pass 3 (`frameAndWindowRcePass`):** Universal zero-validator `r10` frame lowering +
    strict `O(N)` per-block dual-window (`win0`, `win1`) coalescing pass. -/
def frameAndWindowRcePass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "frameAndWindowRce"
  run        := runFrameAndWindowRcePass
  entryPc_eq := fun p => (runFrameAndWindowRcePass_hdr p).entryPc_eq
  wf         := fun p hwf => (runFrameAndWindowRcePass_hdr p).wf hwf
  sound      := fun p sys _ fuel vm _ => by
    unfold runFrameAndWindowRcePass
    split
    · rename_i hsz
      exact frameWinAcc_sound p (buildMacroProtected p) (buildMacroProtected_spec p) hsz
        (runFrameWinAcc p hsz) sys fuel vm
    · exact OutcomeObsEq.refl _

theorem frameAndWindowRcePass_numSlots_eq (p : PackedIrProg) :
    (frameAndWindowRcePass.run p).numSlots = p.numSlots :=
  (runFrameAndWindowRcePass_hdr p).numSlots_eq

/-! ## 6. Fused Core Pipeline Composition (1× Shared CFG / `ExactFlow` / `MacroProtected`) & Axiom Gates -/

private theorem originRewriteOp_preserves_nonMem (p : PackedIrProg) (t : OriginTable) (op : IrOpView) :
    (∀ tgt, originRewriteOp p t op = .callImm tgt → op = .callImm tgt) ∧
    (∀ h, originRewriteOp p t op = .callSyscall h → op = .callSyscall h) ∧
    (∀ r, originRewriteOp p t op = .callReg r → op = .callReg r) ∧
    (∀ kind sp ct ca r0 r1 r2 r3 a0 a1,
      originRewriteOp p t op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 →
      op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) := by
  cases op <;> simp only [originRewriteOp]
  all_goals try exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
  all_goals (
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
    (repeat split at h) <;> cases h)

private theorem originRewriteOp_hasFlowEdge (p p1 : PackedIrProg) (q tgt : Nat)
    (t : OriginTable) (hslot : p1.getSlot q = p.getSlot q ∨ p1.getSlot q = originRewriteOp p t (p.getSlot q))
    (hedge : HasFlowEdge p1 q tgt) : HasFlowEdge p q tgt := by
  rcases hslot with heq | hrew
  · unfold HasFlowEdge at hedge ⊢; rwa [heq] at hedge
  · unfold HasFlowEdge at hedge ⊢
    rw [hrew] at hedge
    cases hop : p.getSlot q with
    | ldx w dst src off =>
      rw [hop] at hedge; dsimp only [originRewriteOp] at hedge
      by_cases hv : originValid (originWord t src.toNat) = true
      · simp only [hv, ↓reduceIte] at hedge
        by_cases hr : (-32768 ≤ (originDelta (originWord t src.toNat)).toInt + off.toInt &&
            (originDelta (originWord t src.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hr, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
    | stx w dst src off =>
      rw [hop] at hedge; dsimp only [originRewriteOp] at hedge
      by_cases hv : originValid (originWord t dst.toNat) = true
      · simp only [hv, ↓reduceIte] at hedge
        by_cases hr : (-32768 ≤ (originDelta (originWord t dst.toNat)).toInt + off.toInt &&
            (originDelta (originWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hr, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
    | stImm w dst off imm =>
      rw [hop] at hedge; dsimp only [originRewriteOp] at hedge
      by_cases hv : originValid (originWord t dst.toNat) = true
      · simp only [hv, ↓reduceIte] at hedge
        by_cases hr : (-32768 ≤ (originDelta (originWord t dst.toNat)).toInt + off.toInt &&
            (originDelta (originWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hr, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hedge ⊢; exact hedge
    | _ =>
      rw [hop] at hedge; exact hedge

private theorem exactFlowSound_of_affineRewrite (p p1 : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow)
    (hhdr : ProgHeaderEq p1 p) (st : Nat → OriginTable)
    (hrew : ∀ q < p.numSlots, p1.getSlot q = p.getSlot q ∨ p1.getSlot q = originRewriteOp p (st q) (p.getSlot q))
    (hflow : ExactFlowSound p cfg flow) : ExactFlowSound p1 cfg flow :=
  have hcallImm : ∀ q < p.numSlots, ∀ tgt, p1.getSlot q = .callImm tgt → p.getSlot q = .callImm tgt := fun q hq tgt h => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans h
    · exact (originRewriteOp_preserves_nonMem p (st q) (p.getSlot q)).1 tgt (hr.symm.trans h)
  have hcallSys : ∀ q < p.numSlots, ∀ h, p1.getSlot q = .callSyscall h → p.getSlot q = .callSyscall h := fun q hq h he => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans he
    · exact (originRewriteOp_preserves_nonMem p (st q) (p.getSlot q)).2.1 h (hr.symm.trans he)
  have hcallReg : ∀ q < p.numSlots, ∀ r, p1.getSlot q = .callReg r → p.getSlot q = .callReg r := fun q hq r he => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans he
    · exact (originRewriteOp_preserves_nonMem p (st q) (p.getSlot q)).2.2.1 r (hr.symm.trans he)
  have hedge : ∀ q < p.numSlots, ∀ tgt, HasFlowEdge p1 q tgt → HasFlowEdge p q tgt := fun q hq tgt he =>
    originRewriteOp_hasFlowEdge p p1 q tgt (st q) (hrew q hq) he
  { inDegSz     := by rw [hhdr.numSlots_eq]; exact hflow.inDegSz
    p0Sz        := hflow.p0Sz
    p1Sz        := hflow.p1Sz
    entryBarr   := fun h => by rw [hhdr.entryPc_eq, hhdr.numSlots_eq] at h; rw [hhdr.entryPc_eq]; exact hflow.entryBarr h
    noCallReg   := fun hcr q hq r hop =>
      hflow.noCallReg hcr q (hhdr.numSlots_eq ▸ hq) r (hcallReg q (hhdr.numSlots_eq ▸ hq) r hop)
    callImmBarr := fun q hq tgt hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hci := hflow.callImmBarr q hq0 tgt (hcallImm q hq0 tgt hop)
      rw [hhdr.numSlots_eq]; exact hci
    callSysBarr := fun q hq h hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hcs := hflow.callSysBarr q hq0 h (hcallSys q hq0 h hop)
      rw [hhdr.numSlots_eq]; exact hcs
    callRegBarr := fun q hq r hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hcr := hflow.callRegBarr q hq0 r (hcallReg q hq0 r hop)
      rw [hhdr.numSlots_eq]; exact hcr
    rawCallBarr := fun q hq hraw h1 => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hraw0 : rawTextIsCallOpcode p q = true := by
        unfold rawTextIsCallOpcode at hraw ⊢; rwa [hhdr.rawText_eq] at hraw
      exact hflow.rawCallBarr q hq0 hraw0 (hhdr.numSlots_eq ▸ h1)
    edgePos     := fun q hq tgt ht he =>
      hflow.edgePos q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht) (hedge q (hhdr.numSlots_eq ▸ hq) tgt he)
    edgeUnique  := fun q1 h1 q2 h2 tgt ht e1 e2 hd =>
      hflow.edgeUnique q1 (hhdr.numSlots_eq ▸ h1) q2 (hhdr.numSlots_eq ▸ h2) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q1 (hhdr.numSlots_eq ▸ h1) tgt e1) (hedge q2 (hhdr.numSlots_eq ▸ h2) tgt e2) hd
    edgeBlk1    := fun hsm q hq tgt ht he hd =>
      hflow.edgeBlk1 (hhdr.numSlots_eq ▸ hsm) q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q (hhdr.numSlots_eq ▸ hq) tgt he) hd
    edgeBlk2    := fun hsm q hq tgt ht he hd =>
      hflow.edgeBlk2 (hhdr.numSlots_eq ▸ hsm) q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q (hhdr.numSlots_eq ▸ hq) tgt he) hd }

private theorem macroProtected_of_affineRewrite (p p1 : PackedIrProg) (mprot : BitSet)
    (hhdr : ProgHeaderEq p1 p) (st : Nat → OriginTable)
    (hrew : ∀ q < p.numSlots, p1.getSlot q = p.getSlot q ∨ p1.getSlot q = originRewriteOp p (st q) (p.getSlot q))
    (hmprot : MacroProtectedSpec p mprot) : MacroProtectedSpec p1 mprot := fun q hq hm => by
  have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
  rcases hm with ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
  have hop0 : p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
    rcases hrew q hq0 with heq | hr
    · exact heq.symm.trans hop
    · exact (originRewriteOp_preserves_nonMem p (st q) (p.getSlot q)).2.2.2 _ _ _ _ _ _ _ _ _ _ (hr.symm.trans hop)
  have hmp := hmprot q hq0 ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop0⟩
  rw [hhdr.numSlots_eq]; exact hmp

private theorem macroProtected_of_spillRewrite (p1 p2 : PackedIrProg) (mprot : BitSet)
    (hhdr : ProgHeaderEq p2 p1) (st : Nat → SlotCache)
    (hrew : ∀ q < p1.numSlots, p2.getSlot q = p1.getSlot q ∨ p2.getSlot q = spillRewriteOp p1 (st q) (p1.getSlot q))
    (hmprot : MacroProtectedSpec p1 mprot) : MacroProtectedSpec p2 mprot := fun q hq hm => by
  have hq0 : q < p1.numSlots := hhdr.numSlots_eq ▸ hq
  rcases hm with ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
  have hop0 : p1.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
    rcases hrew q hq0 with heq | hr
    · exact heq.symm.trans hop
    · have hsr := hr.symm.trans hop
      cases hp1 : p1.getSlot q with
      | ldx w dst src off =>
        rw [hp1] at hsr; dsimp only [spillRewriteOp] at hsr
        repeat split at hsr
        all_goals cases hsr
      | fastFrameLoad w dst off =>
        rw [hp1] at hsr; cases w with
        | b8 => dsimp only [spillRewriteOp] at hsr; split at hsr <;> cases hsr
        | _ => dsimp only [spillRewriteOp] at hsr; cases hsr
      | _ => rw [hp1] at hsr; dsimp only [spillRewriteOp] at hsr; exact hsr
  have hmp := hmprot q hq0 ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop0⟩
  rw [hhdr.numSlots_eq]; exact hmp

/-- Execute the fused 3-pass core pipeline (`affineOrigins >>> spillForward >>> frameAndWindowRce`)
    computing `(cfg, flow, mprot)` ONCE (zero liveness fixpoint, zero redundant whole-program rebuilds). -/
private def runOptimizePackedCore (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32 then
    let cfg := buildFastCfgNoLiveness p
    let flow := buildExactFlow p cfg
    let mprot := buildMacroProtected p
    have hbw := buildFastCfgNoLiveness_blocks_wf p h.2
    have hdisj := buildFastCfgNoLiveness_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runRpoAccWith affineOriginsSpec p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    let p1 := acc1.prog
    have hhdr1 := acc1.inv.hdr
    have hsz1 : p1.slots.size = 16 * p1.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    have hsmall1 : p1.numSlots < 2 ^ 32 := by rw [hhdr1.numSlots_eq]; exact h.2
    have hbw1 : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
        ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
          cfg.blockEnd[b]!.toNat ≤ p1.numSlots ∧ p1.isLeader cfg.blockStart[b]!.toNat = true :=
      ⟨hbw.1, hbw.2.1, fun b hb => by
        obtain ⟨h1, h2, h3⟩ := hbw.2.2.2 b hb
        exact ⟨h1, by rw [hhdr1.numSlots_eq]; exact h2, by rw [hhdr1.isLeader_eq]; exact h3⟩⟩
    have hflow1 : ExactFlowSound p1 cfg flow :=
      exactFlowSound_of_affineRewrite p p1 cfg flow hhdr1 acc1.specState.val acc1.inv.slotRewritten hflow
    let acc2 := runRpoAccWith spillForwardSpec p1 cfg flow hflow1 mprot hsz1 hsmall1 hbw1 hdisj
    let p2 := acc2.prog
    have hhdr2 := acc2.inv.hdr
    have hsz2 : p2.slots.size = 16 * p2.numSlots := by rw [hhdr2.slotsSz_eq, hhdr2.numSlots_eq]; exact hsz1
    (runFrameWinAccWith p2 cfg mprot hsz2).prog
  else
    runFrameAndWindowRcePass p

private theorem runOptimizePackedCore_hdr (p : PackedIrProg) :
    ProgHeaderEq (runOptimizePackedCore p) p := by
  unfold runOptimizePackedCore
  split
  · rename_i h
    dsimp only
    let cfg := buildFastCfgNoLiveness p
    let flow := buildExactFlow p cfg
    let mprot := buildMacroProtected p
    have hbw := buildFastCfgNoLiveness_blocks_wf p h.2
    have hdisj := buildFastCfgNoLiveness_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runRpoAccWith affineOriginsSpec p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    have hhdr1 := acc1.inv.hdr
    have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    have hsmall1 : acc1.prog.numSlots < 2 ^ 32 := by rw [hhdr1.numSlots_eq]; exact h.2
    have hbw1 : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
        ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
          cfg.blockEnd[b]!.toNat ≤ acc1.prog.numSlots ∧ acc1.prog.isLeader cfg.blockStart[b]!.toNat = true :=
      ⟨hbw.1, hbw.2.1, fun b hb => by
        obtain ⟨h1, h2, h3⟩ := hbw.2.2.2 b hb
        exact ⟨h1, by rw [hhdr1.numSlots_eq]; exact h2, by rw [hhdr1.isLeader_eq]; exact h3⟩⟩
    have hflow1 : ExactFlowSound acc1.prog cfg flow :=
      exactFlowSound_of_affineRewrite p acc1.prog cfg flow hhdr1 acc1.specState.val acc1.inv.slotRewritten hflow
    let acc2 := runRpoAccWith spillForwardSpec acc1.prog cfg flow hflow1 mprot hsz1 hsmall1 hbw1 hdisj
    have hhdr2 := acc2.inv.hdr
    have hsz2 : acc2.prog.slots.size = 16 * acc2.prog.numSlots := by rw [hhdr2.slotsSz_eq, hhdr2.numSlots_eq]; exact hsz1
    let acc3 := runFrameWinAccWith acc2.prog cfg mprot hsz2
    have hhdr3 := acc3.hdr
    exact {
      version_eq  := hhdr3.version_eq.trans (hhdr2.version_eq.trans hhdr1.version_eq)
      cfg_eq      := hhdr3.cfg_eq.trans (hhdr2.cfg_eq.trans hhdr1.cfg_eq)
      entryPc_eq  := hhdr3.entryPc_eq.trans (hhdr2.entryPc_eq.trans hhdr1.entryPc_eq)
      numSlots_eq := hhdr3.numSlots_eq.trans (hhdr2.numSlots_eq.trans hhdr1.numSlots_eq)
      leaders_eq  := hhdr3.leaders_eq.trans (hhdr2.leaders_eq.trans hhdr1.leaders_eq)
      rawText_eq  := hhdr3.rawText_eq.trans (hhdr2.rawText_eq.trans hhdr1.rawText_eq)
      slotsSz_eq  := hhdr3.slotsSz_eq.trans (hhdr2.slotsSz_eq.trans hhdr1.slotsSz_eq)
    }
  · exact runFrameAndWindowRcePass_hdr p

/-- Composed universal zero-validator IR optimization pipeline (`affineOrigins >>> spillForward >>> frameAndWindowRce`),
    fused to compute `(cfg, flow, mprot)` once with zero redundant liveness or CFG rebuilds. -/
def optimizePackedCore : VerifiedPackedPass packedSemantics.runFuel where
  name       := "optimizePackedCore"
  run        := runOptimizePackedCore
  entryPc_eq := fun p => (runOptimizePackedCore_hdr p).entryPc_eq
  wf         := fun p hwf => (runOptimizePackedCore_hdr p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runOptimizePackedCore
    split
    · rename_i h
      dsimp only
      let cfg := buildFastCfgNoLiveness p
      let flow := buildExactFlow p cfg
      let mprot := buildMacroProtected p
      have hbw := buildFastCfgNoLiveness_blocks_wf p h.2
      have hdisj := buildFastCfgNoLiveness_blocks_disjoint p h.2
      have hflow := buildExactFlow_sound p cfg
      have hmprot := buildMacroProtected_spec p
      let acc1 := runRpoAccWith affineOriginsSpec p cfg flow hflow mprot h.1 h.2
        ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
      have hhdr1 := acc1.inv.hdr
      have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      have hsmall1 : acc1.prog.numSlots < 2 ^ 32 := by rw [hhdr1.numSlots_eq]; exact h.2
      have hbw1 : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
          ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
            cfg.blockEnd[b]!.toNat ≤ acc1.prog.numSlots ∧ acc1.prog.isLeader cfg.blockStart[b]!.toNat = true :=
        ⟨hbw.1, hbw.2.1, fun b hb => by
          obtain ⟨h1, h2, h3⟩ := hbw.2.2.2 b hb
          exact ⟨h1, by rw [hhdr1.numSlots_eq]; exact h2, by rw [hhdr1.isLeader_eq]; exact h3⟩⟩
      have hflow1 : ExactFlowSound acc1.prog cfg flow :=
        exactFlowSound_of_affineRewrite p acc1.prog cfg flow hhdr1 acc1.specState.val acc1.inv.slotRewritten hflow
      have hmprot1 : MacroProtectedSpec acc1.prog mprot :=
        macroProtected_of_affineRewrite p acc1.prog mprot hhdr1 acc1.specState.val acc1.inv.slotRewritten hmprot
      let acc2 := runRpoAccWith spillForwardSpec acc1.prog cfg flow hflow1 mprot hsz1 hsmall1 hbw1 hdisj
      have hhdr2 := acc2.inv.hdr
      have hsz2 : acc2.prog.slots.size = 16 * acc2.prog.numSlots := by rw [hhdr2.slotsSz_eq, hhdr2.numSlots_eq]; exact hsz1
      have hmprot2 : MacroProtectedSpec acc2.prog mprot :=
        macroProtected_of_spillRewrite acc1.prog acc2.prog mprot hhdr2 acc2.specState.val acc2.inv.slotRewritten hmprot1
      let acc3 := runFrameWinAccWith acc2.prog cfg mprot hsz2
      have h1 := rpoAcc_sound affineOriginsSpec p cfg flow hflow mprot hmprot h.1 acc1 sys hsys fuel vm hentry
      have h2 := rpoAcc_sound spillForwardSpec acc1.prog cfg flow hflow1 mprot hmprot1 hsz1 acc2 sys hsys fuel vm
        (EntryState.transport hhdr1.entryPc_eq hentry)
      have h3 := frameWinAcc_sound acc2.prog mprot hmprot2 hsz2 acc3 sys fuel vm
      exact h3.trans (h2.trans h1)
    · exact frameAndWindowRcePass.sound p sys hsys fuel vm hentry

theorem optimizePackedCore_numSlots_eq (p : PackedIrProg) :
    (optimizePackedCore.run p).numSlots = p.numSlots :=
  (runOptimizePackedCore_hdr p).numSlots_eq

#trjitt_verify_axioms mkRpoDataflowPass
#trjitt_verify_axioms mkRpoDataflowPass_numSlots_eq
#trjitt_verify_axioms affineOriginsPass
#trjitt_verify_axioms affineOriginsPass_numSlots_eq
#trjitt_verify_axioms spillForwardPass
#trjitt_verify_axioms spillForwardPass_numSlots_eq
#trjitt_verify_axioms frameAndWindowRcePass
#trjitt_verify_axioms frameAndWindowRcePass_numSlots_eq
#trjitt_verify_axioms optimizePackedCore
#trjitt_verify_axioms optimizePackedCore_numSlots_eq

end Trjitt.Ir
