import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Ir.MacroLiveness

/-!
# Zero-Rebuild `@[csimp]` Briggs–Torczon Sparse-Worklist Liveness (`Trjitt.Ir.FastLiveness`)

Replaces the `k * numSlots` whole-program linear sweeps inside `Trjitt.Ir.livenessFixpoint`
(and therefore `Trjitt.Ir.computeVerifiedLiveness`) at C codegen time via `@[csimp]` with
`Trjitt.ArenaSlabs.solveLVarWorklist` over the flat CSR predecessor graph `CsrPreds.build2`
and unboxed `LVarU16Slab` (`O(changed edges)`, `1` linear pass on acyclic CFGs, `0` heap
`Array (Array Nat)` allocations, `0` `.olean` invalidation on upstream `MacroLiveness` /
`MacroRules` / `Passes`).

Equivalence is proved via least-fixpoint antisymmetry (`ArenaSlabs.solveLVarWorklist_eq_buf`):
both `MacroLiveness.livenessFixpoint` and `ArenaSlabs.solveLVarWorklist` perform exact monotone
`LVarU16Slab.join` updates starting from the same initial `ByteArray`, preserve `RawCleanFrom`,
and converge to the unique least post-fixpoint above `live`, yielding bit-for-bit identical
`ByteArray` outputs on every `PackedIrProg` and initial table.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO runtime validators.
-/

namespace Trjitt.Ir.FastLiveness

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.Ir

/-! ## 1. Exact Outgoing-Successor Extractors & Fast `LVarU16Slab` Transfer -/

/-- Primary backward-liveness dependency successor of slot `pc` (`p.numSlots` sentinel if none). -/
@[inline] def slotSucc0 (p : PackedIrProg) (pc : Nat) : Nat :=
  let op := p.getSlot pc
  match op with
  | .empty | .exit => p.numSlots
  | .ja off => jumpTargetPc pc off
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    jumpTargetPc pc off
  | .callImm tgt => tgt.toNat
  | .callSyscall _ | .callReg _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    p.numSlots
  | _ => pc + op.slotSpan

/-- Secondary backward-liveness dependency successor of slot `pc` (`pc + 1` on `jcc*`, sentinel otherwise). -/
@[inline] def slotSucc1 (p : PackedIrProg) (pc : Nat) : Nat :=
  match p.getSlot pc with
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => pc + 1
  | _ => p.numSlots

/-- Both dependencies from a single packed tag. No instruction view is needed.
    In particular a call target is the only payload in the high word we use. -/
@[inline] private def rawSuccs (p : PackedIrProg) (pc : Nat) : Nat × Nat :=
  let (lo, hi) := p.getSlotRaw pc
  let n := p.numSlots
  match IrOpView.byte0 lo with
  | 6 => (pc + 2, n)
  | 10 => (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)), n)
  | 11 | 12 | 13 | 14 => (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)), pc + 1)
  | 15 => ((IrOpView.word0 hi).toNat, n)
  | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => (pc + 1, n)
  | _ => (n, n)

private theorem rawSuccs_eq (p : PackedIrProg) (pc : Nat) :
    rawSuccs p pc = (slotSucc0 p pc, slotSucc1 p pc) := by
  unfold rawSuccs slotSucc0 slotSucc1 PackedIrProg.getSlot
  cases p.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    generalize he : IrOpView.decodeSlot lo hi = op
    unfold IrOpView.decodeSlot at he
    generalize IrOpView.byte0 lo = t at *
    split at he <;> subst op <;> try rfl
    split <;> first | rfl | contradiction

def dependencies (p : PackedIrProg) :=
  CsrPreds.build2 p.numSlots (slotSucc0 p) (slotSucc1 p)

private def rawDependencies (p : PackedIrProg) :=
  CsrPreds.buildPairs p.numSlots (rawSuccs p)

@[csimp] theorem dependencies_eq_raw : dependencies = rawDependencies := by
  funext p
  simp only [dependencies, rawDependencies, CsrPreds.buildPairs_eq, rawSuccs_eq]

#trjitt_verify_axioms rawSuccs_eq
#trjitt_verify_axioms dependencies_eq_raw

/-- One-slot backward liveness requirement evaluated directly against `LVarU16Slab.get`
    (1-instruction C `baReadU16LE` per dependency). -/
@[inline] def fastSlotLiveReq (p : PackedIrProg) (exitMask : UInt16) (s : LVarU16Slab) (pc : Nat) : UInt16 :=
  let op := p.getSlot pc
  let (u, d) := liveSlotUseDef exitMask op
  let outM : UInt16 := match op with
    | .empty | .exit => 0
    | .ja off => s.get (jumpTargetPc pc off)
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      s.get (jumpTargetPc pc off) ||| s.get (pc + 1)
    | .callImm tgt =>
      s.get tgt.toNat
    | .callSyscall _ | .callReg _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
      allRegsMask
    | _ =>
      s.get (pc + op.slotSpan)
  (u ||| (outM &&& ~~~d)) &&& allRegsMask

/-- **Accelerated Briggs–Torczon Sparse-Worklist Backward Liveness (`fastSparseLivenessFixpoint`):**
    Builds the flat CSR predecessor graph `CsrPreds.build2` in one linear counting pass and drains
    `ArenaSlabs.solveLVarWorklist` over the in-place `LVarU16Slab`. -/
def fastSparseLivenessFixpoint (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) : ByteArray :=
  if hlt : p.numSlots < 2 ^ 31 then
    let g := CsrPreds.build2 p.numSlots (slotSucc0 p) (slotSucc1 p)
    have hEqN : g.numNodes = p.numSlots := rfl
    let s0 : LVarU16Slab := ⟨p.numSlots, live, hsz⟩
    (solveLVarWorklist g (by omega) (fastSlotLiveReq p exitMask) s0 hEqN.symm).buf
  else
    livenessFixpoint p exitMask live hsz

/-! ## 2. Exact Bitwise Equivalence, Locality, & Monotonicity of `fastSlotLiveReq` -/

private theorem baReadU16LE_eq_readU16LE (b : ByteArray) (off : Nat) (h : off + 2 ≤ b.size) :
    baReadU16LE b off = readU16LE b off := by
  unfold baReadU16LE readU16LE
  simp only [h, ↓reduceIte]

private theorem lvarGet_eq_getSlotLive (s : LVarU16Slab) (numSlots pc : Nat)
    (hcap : s.cap = numSlots) :
    s.get pc = getSlotLive s.buf numSlots pc := by
  unfold LVarU16Slab.get getSlotLive
  rw [hcap]
  by_cases hpc : pc < numSlots
  · have hsz : 2 * pc + 2 ≤ s.buf.size := by rw [s.hsz, hcap]; omega
    simp only [hpc, hsz, decide_true, Bool.and_self, ↓reduceIte]
    rw [baReadU16LE_eq_readU16LE s.buf (2 * pc) hsz]
  · simp only [hpc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem and_allRegsMask_idem (x : UInt16) :
    ((x &&& allRegsMask) &&& lvarMask11) = (x &&& allRegsMask) := by
  have hm : allRegsMask = lvarMask11 := rfl
  rw [hm]
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
  cases lvarMask11.toBitVec.getLsbD i <;> simp

private theorem fastSlotLiveReq_mask11 (p : PackedIrProg) (exitMask : UInt16)
    (s : LVarU16Slab) (pc : Nat) :
    (fastSlotLiveReq p exitMask s pc &&& lvarMask11) = fastSlotLiveReq p exitMask s pc := by
  unfold fastSlotLiveReq
  exact and_allRegsMask_idem _

/-- `fastSlotLiveReq` agrees bit-for-bit with `MacroLiveness.slotLiveReq`. -/
theorem fastSlotLiveReq_eq_slotLiveReq (p : PackedIrProg) (exitMask : UInt16)
    (s : LVarU16Slab) (hcap : s.cap = p.numSlots) (pc : Nat) :
    fastSlotLiveReq p exitMask s pc = slotLiveReq p exitMask s.buf pc := by
  unfold fastSlotLiveReq slotLiveReq
  cases h : p.getSlot pc <;>
    simp only [lvarGet_eq_getSlotLive s p.numSlots _ hcap]

private theorem lvarGet_eq_of_succ {g : CsrPreds} {s₁ s₂ : LVarU16Slab} {p : PackedIrProg}
    {pc u : Nat}
    (hbuild : ∀ q < p.numSlots, ∀ v < p.numSlots, (slotSucc0 p q = v ∨ slotSucc1 p q = v) → g.ContainsEdge q v)
    (hgn : g.numNodes = p.numSlots)
    (hpc : pc < p.numSlots)
    (hs1 : s₁.cap = p.numSlots) (hs2 : s₂.cap = p.numSlots)
    (hagree : ∀ v < g.numNodes, g.ContainsEdge pc v → s₁.get v = s₂.get v)
    (hsu : slotSucc0 p pc = u ∨ slotSucc1 p pc = u) :
    s₁.get u = s₂.get u := by
  by_cases hu : u < p.numSlots
  · exact hagree u (by omega) (hbuild pc hpc u hu hsu)
  · unfold LVarU16Slab.get
    rw [hs1, hs2]
    simp only [hu, ↓reduceIte]

/-- `fastSlotLiveReq` is strictly local to the CSR predecessor graph `CsrPreds.build2`. -/
theorem fastSlotLiveReq_local (p : PackedIrProg) (hn : p.numSlots < 2 ^ 31) (exitMask : UInt16) :
    ReqLocal (CsrPreds.build2 p.numSlots (slotSucc0 p) (slotSucc1 p)) (fastSlotLiveReq p exitMask) := by
  have hb := CsrPreds.build2_sound p.numSlots hn (slotSucc0 p) (slotSucc1 p)
  intro s₁ s₂ pc hpc hs1 hs2 hagree
  rw [fastSlotLiveReq_mask11, fastSlotLiveReq_mask11]
  have hgn : (CsrPreds.build2 p.numSlots (slotSucc0 p) (slotSucc1 p)).numNodes = p.numSlots := hb.1
  have hpc' : pc < p.numSlots := hgn ▸ hpc
  have hs1' : s₁.cap = p.numSlots := hs1.trans hgn
  have hs2' : s₂.cap = p.numSlots := hs2.trans hgn
  have hS0 : ∀ u, slotSucc0 p pc = u → s₁.get u = s₂.get u := fun u hu =>
    lvarGet_eq_of_succ hb.2 hgn hpc' hs1' hs2' hagree (Or.inl hu)
  have hS1 : ∀ u, slotSucc1 p pc = u → s₁.get u = s₂.get u := fun u hu =>
    lvarGet_eq_of_succ hb.2 hgn hpc' hs1' hs2' hagree (Or.inr hu)
  unfold fastSlotLiveReq
  cases hop : p.getSlot pc with
  | empty | exit | callSyscall _ | callReg _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ =>
    rfl
  | ja off =>
    dsimp only
    have h0 : slotSucc0 p pc = jumpTargetPc pc off := by unfold slotSucc0; rw [hop]
    rw [hS0 _ h0]
  | jcc64Imm _ _ off _ =>
    dsimp only
    have h0 : slotSucc0 p pc = jumpTargetPc pc off := by unfold slotSucc0; rw [hop]
    have h1 : slotSucc1 p pc = pc + 1 := by unfold slotSucc1; rw [hop]
    rw [hS0 _ h0, hS1 _ h1]
  | jcc64Reg _ _ _ off =>
    dsimp only
    have h0 : slotSucc0 p pc = jumpTargetPc pc off := by unfold slotSucc0; rw [hop]
    have h1 : slotSucc1 p pc = pc + 1 := by unfold slotSucc1; rw [hop]
    rw [hS0 _ h0, hS1 _ h1]
  | jcc32Imm _ _ off _ =>
    dsimp only
    have h0 : slotSucc0 p pc = jumpTargetPc pc off := by unfold slotSucc0; rw [hop]
    have h1 : slotSucc1 p pc = pc + 1 := by unfold slotSucc1; rw [hop]
    rw [hS0 _ h0, hS1 _ h1]
  | jcc32Reg _ _ _ off =>
    dsimp only
    have h0 : slotSucc0 p pc = jumpTargetPc pc off := by unfold slotSucc0; rw [hop]
    have h1 : slotSucc1 p pc = pc + 1 := by unfold slotSucc1; rw [hop]
    rw [hS0 _ h0, hS1 _ h1]
  | callImm tgt =>
    dsimp only
    have h0 : slotSucc0 p pc = tgt.toNat := by unfold slotSucc0; rw [hop]
    rw [hS0 _ h0]
  | _ =>
    dsimp only
    have h0 : slotSucc0 p pc = pc + (p.getSlot pc).slotSpan := by unfold slotSucc0; rw [hop]
    rw [hop] at h0
    rw [hS0 _ h0]

private theorem maskSub16_or_mono {a₁ a₂ b₁ b₂ : UInt16}
    (ha : maskSub16 a₁ a₂) (hb : maskSub16 b₁ b₂) :
    maskSub16 (a₁ ||| b₁) (a₂ ||| b₂) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have hai := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) ha
  have hbi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) hb
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
  cases ha1 : a₁.toBitVec.getLsbD i <;> cases ha2 : a₂.toBitVec.getLsbD i <;>
    cases hb1 : b₁.toBitVec.getLsbD i <;> cases hb2 : b₂.toBitVec.getLsbD i <;>
    simp [ha1, ha2, hb1, hb2] at hai hbi ⊢

private theorem maskSub16_and_right_mono {a b c : UInt16} (h : maskSub16 a b) :
    maskSub16 (a &&& c) (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    cases hc : c.toBitVec.getLsbD i <;> simp [ha, hb] at hi ⊢

private theorem lvarGet_mono {s₁ s₂ : LVarU16Slab} (hle : LVarU16Slab.Le s₁ s₂) (v : Nat) :
    maskSub16 (s₁.get v) (s₂.get v) := by
  by_cases hv : v < s₁.cap
  · exact hle.2 v hv
  · have hv2 : ¬ v < s₂.cap := by rw [← hle.1]; exact hv
    unfold LVarU16Slab.get
    simp only [hv, hv2, ↓reduceIte]
    exact maskSub16_refl 0

/-- `fastSlotLiveReq` is monotone with respect to `LVarU16Slab.Le`. -/
theorem fastSlotLiveReq_mono (p : PackedIrProg) (exitMask : UInt16) :
    ReqMono p.numSlots (fastSlotLiveReq p exitMask) := by
  intro s₁ s₂ pc _ _ _ hle
  rw [fastSlotLiveReq_mask11, fastSlotLiveReq_mask11]
  unfold fastSlotLiveReq
  apply maskSub16_and_right_mono
  apply maskSub16_or_mono (maskSub16_refl _)
  apply maskSub16_and_right_mono
  cases p.getSlot pc with
  | empty | exit | callSyscall _ | callReg _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact maskSub16_refl _
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    exact maskSub16_or_mono (lvarGet_mono hle _) (lvarGet_mono hle _)
  | _ =>
    exact lvarGet_mono hle _

/-! ## 3. Exact Least-Fixpoint Properties of `MacroLiveness.sweepLiveBack` & `livenessFixpoint` -/

private theorem lvar_mk_eq {n : Nat} {b1 b2 : ByteArray}
    {h1 : b1.size = 2 * n} {h2 : b2.size = 2 * n} (heq : b1 = b2) :
    (⟨n, b1, h1⟩ : LVarU16Slab) = ⟨n, b2, h2⟩ := by
  subst heq; rfl

private theorem lvar_eta (s : LVarU16Slab) (n : Nat) (hc : s.cap = n) (hs : s.buf.size = 2 * n) :
    (⟨n, s.buf, hs⟩ : LVarU16Slab) = s := by
  cases s; subst hc; rfl

private theorem sweepLiveBack_step_eq_join (p : PackedIrProg) (exitMask : UInt16)
    (s : LVarU16Slab) (hcap : s.cap = p.numSlots) (i : Nat) (hi : i < p.numSlots) :
    let old := readU16LE s.buf (2 * i) &&& allRegsMask
    let req := slotLiveReq p exitMask s.buf i
    let nxt := old ||| req
    let j := s.join i (fastSlotLiveReq p exitMask s i)
    (nxt != old) = j.2 ∧
    (if nxt != old then writeU16LE s.buf (2 * i) nxt else s.buf) = j.1.buf := by
  dsimp only
  have hsz : 2 * i + 2 ≤ s.buf.size := by rw [s.hsz, hcap]; omega
  have hiCap : i < s.cap := by omega
  have hread : baReadU16LE s.buf (2 * i) = readU16LE s.buf (2 * i) :=
    baReadU16LE_eq_readU16LE s.buf (2 * i) hsz
  have hreq : (fastSlotLiveReq p exitMask s i &&& lvarMask11) = slotLiveReq p exitMask s.buf i := by
    rw [fastSlotLiveReq_mask11, fastSlotLiveReq_eq_slotLiveReq p exitMask s hcap i]
  have hwrite : ∀ v : UInt16, writeU16LE s.buf (2 * i) v = baWriteU16LE s.buf (2 * i) v := fun v => by
    rw [writeU16LE_eq_fast]
    unfold writeU16LEFast
    simp only [hsz, ↓reduceIte]
  unfold LVarU16Slab.join
  simp only [hiCap, ↓reduceIte, hread, hreq]
  have hmask : lvarMask11 = allRegsMask := rfl
  simp only [hmask]
  by_cases hne : (((readU16LE s.buf (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask s.buf i) !=
                  (readU16LE s.buf (2 * i) &&& allRegsMask)) = true
  · simp only [hne, ↓reduceIte]
    exact ⟨trivial, hwrite _⟩
  · have hf : (((readU16LE s.buf (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask s.buf i) !=
               (readU16LE s.buf (2 * i) &&& allRegsMask)) = false := by
      cases hb : (((readU16LE s.buf (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask s.buf i) !=
                  (readU16LE s.buf (2 * i) &&& allRegsMask))
      · rfl
      · exact absurd hb hne
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩

private theorem sweepLiveBack_lvar_props (p : PackedIrProg) (exitMask : UInt16)
    (s0 : LVarU16Slab) (hcap0 : s0.cap = p.numSlots) :
    ∀ k (live : ByteArray) (hsz : live.size = 2 * p.numSlots) (changed : Bool),
      k ≤ p.numSlots →
      LVarU16Slab.Le s0 ⟨p.numSlots, live, hsz⟩ →
      LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, live, hsz⟩ →
      let res := sweepLiveBack p exitMask k live changed
      ∃ hsz' : res.1.size = 2 * p.numSlots,
        LVarU16Slab.Le s0 ⟨p.numSlots, res.1, hsz'⟩ ∧
        LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, res.1, hsz'⟩ ∧
        (∀ sStar, IsPostFixpoint p.numSlots (fastSlotLiveReq p exitMask) sStar →
          LVarU16Slab.Le ⟨p.numSlots, live, hsz⟩ sStar →
          LVarU16Slab.Le ⟨p.numSlots, res.1, hsz'⟩ sStar)
  | 0, live, hsz, _, _, hle, hrc =>
    ⟨hsz, hle, hrc, fun _ _ hleS => hleS⟩
  | i + 1, live, hsz, changed, hleK, hle, hrc => by
    let s : LVarU16Slab := ⟨p.numSlots, live, hsz⟩
    have hstep := sweepLiveBack_step_eq_join p exitMask s rfl i (by omega)
    let j := s.join i (fastSlotLiveReq p exitMask s i)
    have hcapJ : j.1.cap = p.numSlots := LVarU16Slab.join_cap s i _
    have hszJ : j.1.buf.size = 2 * p.numSlots := by rw [j.1.hsz, hcapJ]
    have hle1 : LVarU16Slab.Le s0 j.1 := hle.trans (LVarU16Slab.le_join s i _)
    have hrc1 : LVarU16Slab.RawCleanFrom s0 j.1 := LVarU16Slab.rawCleanFrom_join hrc hle i _
    have hsJeq : (⟨p.numSlots, j.1.buf, hszJ⟩ : LVarU16Slab) = j.1 := lvar_eta j.1 p.numSlots hcapJ hszJ
    have hle1' : LVarU16Slab.Le s0 ⟨p.numSlots, j.1.buf, hszJ⟩ := hsJeq.symm ▸ hle1
    have hrc1' : LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, j.1.buf, hszJ⟩ := hsJeq.symm ▸ hrc1
    have hmonStep : ∀ sStar, IsPostFixpoint p.numSlots (fastSlotLiveReq p exitMask) sStar →
        LVarU16Slab.Le s sStar → LVarU16Slab.Le ⟨p.numSlots, j.1.buf, hszJ⟩ sStar := by
      intro sStar hpost hleS
      rw [hsJeq]
      apply LVarU16Slab.join_le_of_le hleS
      intro _
      have hm := fastSlotLiveReq_mono p exitMask s sStar i (by omega) rfl hpost.1 hleS
      exact maskSub16_trans hm (hpost.2 i (by omega))
    unfold sweepLiveBack
    dsimp only
    by_cases hne : (((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i) !=
                    (readU16LE live (2 * i) &&& allRegsMask)) = true
    · simp only [hne, ↓reduceIte]
      have hbufEq : writeU16LE live (2 * i) ((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i) = j.1.buf := by
        have h2 := hstep.2
        simp only [s, hne, ↓reduceIte] at h2
        exact h2
      have hszW : (writeU16LE live (2 * i) ((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i)).size = 2 * p.numSlots := by
        rw [hbufEq]; exact hszJ
      have hmkEq : (⟨p.numSlots, writeU16LE live (2 * i) ((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i), hszW⟩ : LVarU16Slab) =
          ⟨p.numSlots, j.1.buf, hszJ⟩ := lvar_mk_eq hbufEq
      have hleW : LVarU16Slab.Le s0 ⟨p.numSlots, writeU16LE live (2 * i) ((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i), hszW⟩ := by
        rw [hmkEq]; exact hle1'
      have hrcW : LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, writeU16LE live (2 * i) ((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i), hszW⟩ := by
        rw [hmkEq]; exact hrc1'
      obtain ⟨hszOut, hleOut, hrcOut, hleastOut⟩ :=
        sweepLiveBack_lvar_props p exitMask s0 hcap0 i _ hszW true (by omega) hleW hrcW
      refine ⟨hszOut, hleOut, hrcOut, fun sStar hpost hleS => hleastOut sStar hpost ?_⟩
      rw [hmkEq]; exact hmonStep sStar hpost hleS
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hszOut, hleOut, hrcOut, hleastOut⟩ :=
        sweepLiveBack_lvar_props p exitMask s0 hcap0 i live hsz changed (by omega) hle hrc
      exact ⟨hszOut, hleOut, hrcOut, fun sStar hpost hleS => hleastOut sStar hpost hleS⟩

private theorem sweepLiveBack_size_and_pop (p : PackedIrProg) (exitMask : UInt16)
    (live : ByteArray) (hsz : live.size = 2 * p.numSlots) :
    let res := sweepLiveBack p exitMask p.numSlots live false
    res.1.size = 2 * p.numSlots ∧
    (res.2 = true → totalPop11 live p.numSlots < totalPop11 res.1 p.numSlots) := by
  -- Use `sweepLiveBack_lvar_props` for size, and for strict popcount drop derive via `LVarU16Slab.totalPop11`
  have haux : ∀ k (b : ByteArray) (hb : b.size = 2 * p.numSlots) (ch : Bool), k ≤ p.numSlots →
      let r := sweepLiveBack p exitMask k b ch
      r.1.size = 2 * p.numSlots ∧
      (ch = true → r.2 = true) ∧
      totalPop11 b p.numSlots ≤ totalPop11 r.1 p.numSlots ∧
      (ch = false → r.2 = true → totalPop11 b p.numSlots < totalPop11 r.1 p.numSlots) := by
    intro k
    induction k with
    | zero =>
      intro b hb ch _
      exact ⟨hb, id, Nat.le_refl _, fun h1 h2 => by rw [h1] at h2; cases h2⟩
    | succ i ih =>
      intro b hb ch hle
      unfold sweepLiveBack; dsimp only
      by_cases hne : (((readU16LE b (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask b i) !=
                      (readU16LE b (2 * i) &&& allRegsMask)) = true
      · simp only [hne, ↓reduceIte]
        let old := readU16LE b (2 * i) &&& allRegsMask
        let req := slotLiveReq p exitMask b i
        let nxt := old ||| req
        have hbW : (writeU16LE b (2 * i) nxt).size = 2 * p.numSlots := by rw [writeU16LE_size, hb]
        have hih := ih (writeU16LE b (2 * i) nxt) hbW true (by omega)
        have hpopEq := (totalPop11_writeU16LE b i nxt (by omega) p.numSlots).2 (by omega)
        have holdM : (old &&& allRegsMask) = old := by
          dsimp only [old]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j _
          simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases allRegsMask.toBitVec.getLsbD j <;> simp
        have hreqM : (req &&& allRegsMask) = req := by
          dsimp only [req, slotLiveReq]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j _
          simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases allRegsMask.toBitVec.getLsbD j <;> simp
        have hltPop : pop11 (readU16LE b (2 * i)) < pop11 nxt := by
          rw [← pop11_and_allRegs (readU16LE b (2 * i))]
          exact pop11_strict_of_or_ne old req holdM hreqM (bne_iff_ne.mp hne)
        have hlePop : totalPop11 b p.numSlots ≤ totalPop11 (sweepLiveBack p exitMask i (writeU16LE b (2 * i) nxt) true).1 p.numSlots := by
          have := hih.2.2.1; omega
        have hltPopAll : totalPop11 b p.numSlots < totalPop11 (sweepLiveBack p exitMask i (writeU16LE b (2 * i) nxt) true).1 p.numSlots := by
          have := hih.2.2.1; omega
        exact ⟨hih.1, fun _ => hih.2.1 rfl, hlePop, fun _ _ => hltPopAll⟩
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih b hb ch (by omega)
  have h := haux p.numSlots live hsz false (Nat.le_refl _)
  exact ⟨h.1, h.2.2.2 rfl⟩

private theorem livenessFixpoint_lvar_props_aux (p : PackedIrProg) (exitMask : UInt16)
    (s0 : LVarU16Slab) (hcap0 : s0.cap = p.numSlots) :
    ∀ k (live : ByteArray) (hsz : live.size = 2 * p.numSlots),
      11 * p.numSlots - totalPop11 live p.numSlots ≤ k →
      LVarU16Slab.Le s0 ⟨p.numSlots, live, hsz⟩ →
      LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, live, hsz⟩ →
      let out := livenessFixpoint p exitMask live hsz
      let hszOut : out.size = 2 * p.numSlots := livenessFixpoint_size p exitMask live hsz
      LVarU16Slab.Le s0 ⟨p.numSlots, out, hszOut⟩ ∧
      LVarU16Slab.RawCleanFrom s0 ⟨p.numSlots, out, hszOut⟩ ∧
      (∀ sStar, IsPostFixpoint p.numSlots (fastSlotLiveReq p exitMask) sStar →
        LVarU16Slab.Le ⟨p.numSlots, live, hsz⟩ sStar →
        LVarU16Slab.Le ⟨p.numSlots, out, hszOut⟩ sStar) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro live hsz hleK hle hrc
    obtain ⟨hsz1, hle1, hrc1, hleast1⟩ :=
      sweepLiveBack_lvar_props p exitMask s0 hcap0 p.numSlots live hsz false (Nat.le_refl _) hle hrc
    have hsp := sweepLiveBack_size_and_pop p exitMask live hsz
    by_cases hch : (sweepLiveBack p exitMask p.numSlots live false).2 = true
    · have hlt : totalPop11 live p.numSlots <
          totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots := hsp.2 hch
      have hlePop : totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots ≤ 11 * p.numSlots :=
        totalPop11_le _ p.numSlots
      have hdec : 11 * p.numSlots -
          totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots < k := by omega
      have hrec := ih _ hdec (sweepLiveBack p exitMask p.numSlots live false).1 hsz1 (Nat.le_refl _) hle1 hrc1
      have houtEq : livenessFixpoint p exitMask live hsz =
          livenessFixpoint p exitMask (sweepLiveBack p exitMask p.numSlots live false).1 hsz1 := by
        rw [livenessFixpoint]
        dsimp only
        simp only [hch, ↓reduceDIte]
      have hmkOut : (⟨p.numSlots, livenessFixpoint p exitMask live hsz, livenessFixpoint_size p exitMask live hsz⟩ : LVarU16Slab) =
          ⟨p.numSlots, livenessFixpoint p exitMask (sweepLiveBack p exitMask p.numSlots live false).1 hsz1,
            livenessFixpoint_size p exitMask (sweepLiveBack p exitMask p.numSlots live false).1 hsz1⟩ :=
        lvar_mk_eq houtEq
      dsimp only
      rw [hmkOut]
      exact ⟨hrec.1, hrec.2.1, fun sStar hpost hleS => hrec.2.2 sStar hpost (hleast1 sStar hpost hleS)⟩
    · have houtEq : livenessFixpoint p exitMask live hsz =
          (sweepLiveBack p exitMask p.numSlots live false).1 := by
        rw [livenessFixpoint]
        dsimp only
        simp only [hch, Bool.false_eq_true, ↓reduceDIte]
      have hmkOut : (⟨p.numSlots, livenessFixpoint p exitMask live hsz, livenessFixpoint_size p exitMask live hsz⟩ : LVarU16Slab) =
          ⟨p.numSlots, (sweepLiveBack p exitMask p.numSlots live false).1, hsz1⟩ :=
        lvar_mk_eq houtEq
      dsimp only
      rw [hmkOut]
      exact ⟨hle1, hrc1, fun sStar hpost hleS => hleast1 sStar hpost hleS⟩

/-! ## 4. Main `@[csimp]` Theorem: Bit-For-Bit Equality of `livenessFixpoint` & `fastSparseLivenessFixpoint` -/

/-- **Bit-For-Bit Least-Fixpoint Equivalence (`@[csimp]`):**
    Rewrites `Trjitt.Ir.livenessFixpoint` (and `computeVerifiedLiveness`) at C codegen time into
    the `O(changed edges)` Briggs–Torczon CSR `LVarU16Slab` worklist solver
    `fastSparseLivenessFixpoint` (`0` runtime validators, `0` behavioral delta). -/
@[csimp] theorem livenessFixpoint_eq_sparseWorklist :
    @Trjitt.Ir.livenessFixpoint = @fastSparseLivenessFixpoint := by
  funext p exitMask live hsz
  unfold fastSparseLivenessFixpoint
  by_cases hlt : p.numSlots < 2 ^ 31
  · simp only [hlt, ↓reduceDIte]
    let g := CsrPreds.build2 p.numSlots (slotSucc0 p) (slotSucc1 p)
    have hEqN : g.numNodes = p.numSlots := rfl
    let s0 : LVarU16Slab := ⟨p.numSlots, live, hsz⟩
    let out := livenessFixpoint p exitMask live hsz
    have hszOut : out.size = 2 * p.numSlots := livenessFixpoint_size p exitMask live hsz
    let sOther : LVarU16Slab := ⟨p.numSlots, out, hszOut⟩
    have hprops := livenessFixpoint_lvar_props_aux p exitMask s0 rfl _ live hsz (Nat.le_refl _)
      (LVarU16Slab.Le.refl s0) (LVarU16Slab.rawCleanFrom_refl s0)
    have hpost : IsPostFixpoint g.numNodes (fastSlotLiveReq p exitMask) sOther := by
      refine ⟨rfl, fun pc hpc => ?_⟩
      rw [fastSlotLiveReq_mask11, fastSlotLiveReq_eq_slotLiveReq p exitMask sOther rfl pc,
          lvarGet_eq_getSlotLive sOther p.numSlots pc rfl]
      exact livenessFixpoint_sound p exitMask live hsz pc hpc
    have heq := solveLVarWorklist_eq_buf g (by omega) (fastSlotLiveReq p exitMask)
      (fastSlotLiveReq_local p hlt exitMask)
      (fastSlotLiveReq_mono p exitMask)
      s0 sOther hEqN.symm hprops.1 hprops.2.1 hpost
      (fun sStar hle0 hpostStar => hprops.2.2 sStar hpostStar hle0)
    exact heq.symm
  · simp only [hlt, ↓reduceDIte]

/-- Size invariant of `fastSparseLivenessFixpoint`. -/
theorem fastSparseLivenessFixpoint_size (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) :
    (fastSparseLivenessFixpoint p exitMask live hsz).size = 2 * p.numSlots := by
  rw [← livenessFixpoint_eq_sparseWorklist]
  exact livenessFixpoint_size p exitMask live hsz

/-- Global backward-liveness soundness of `fastSparseLivenessFixpoint`. -/
theorem fastSparseLivenessFixpoint_sound (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) :
    let out := fastSparseLivenessFixpoint p exitMask live hsz
    ∀ pc, pc < p.numSlots → maskSub (slotLiveReq p exitMask out pc) (getSlotLive out p.numSlots pc) := by
  rw [← livenessFixpoint_eq_sparseWorklist]
  exact livenessFixpoint_sound p exitMask live hsz

/-- The original wrapper is compiled before the worklist rewrite is registered.
    Rewrite the wrapper too, so its downstream callers actually use the worklist. -/
def computeSparseLiveness (p : PackedIrProg) (fl : ProgFlags) : UInt16 × ByteArray :=
  let exitMask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
  let init := zeroByteArray (2 * p.numSlots)
  (exitMask, fastSparseLivenessFixpoint p exitMask init (zeroByteArray_size _))

@[csimp] theorem computeVerifiedLiveness_eq_sparse :
    @computeVerifiedLiveness = @computeSparseLiveness := by
  funext p fl
  unfold computeVerifiedLiveness computeSparseLiveness
  rw [livenessFixpoint_eq_sparseWorklist]

/-- The graph depends on control flow alone. Always seed a fresh solution
    because eliminating a definition can remove uses of other registers. -/
def solveWithGraph (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds)
    (hg : g = dependencies p) : UInt16 × ByteArray :=
  if h : p.numSlots < 2 ^ 31 then
    have hn : g.numNodes = p.numSlots := by rw [hg]; rfl
    let mask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
    (mask, (solveLVarWorklist g (by omega) (fastSlotLiveReq p mask)
      (LVarU16Slab.empty p.numSlots) hn.symm).buf)
  else computeVerifiedLiveness p fl

theorem solveWithGraph_eq (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds)
    (hg : g = dependencies p) :
    solveWithGraph p fl g hg = computeVerifiedLiveness p fl := by
  subst g
  unfold solveWithGraph
  split
  · rename_i h
    rw [computeVerifiedLiveness_eq_sparse]
    simp only [computeSparseLiveness, fastSparseLivenessFixpoint, h, ↓reduceDIte]
    rfl
  · rfl

#trjitt_verify_axioms solveWithGraph_eq

/-- Only the low byte participates in classification. Unknown tags decode as macros. -/
private def scanTags (p : PackedIrProg) : Nat → Nat → ProgFlags → ProgFlags
  | 0, _, fl => fl
  | rem + 1, i, fl =>
    let tag := IrOpView.byte0 (p.getSlotRaw i).1
    let fl' :=
      if tag == 15 then { fl with hasCallImm := true }
      else if tag == 17 then { fl with hasCallReg := true }
      else if 28 ≤ tag then { fl with hasMacroOp := true }
      else fl
    scanTags p rem (i + 1) fl'

private theorem scanTags_eq (p : PackedIrProg) (n i : Nat) (fl : ProgFlags) :
    scanProgFlagsLoop p n i fl = scanTags p n i fl := by
  induction n generalizing i fl with
  | zero => rfl
  | succ n ih =>
    rw [scanProgFlagsLoop, scanTags, ih]
    congr 1
    let update : IrOpView → ProgFlags
      | .callImm _ => { fl with hasCallImm := true }
      | .callReg _ => { fl with hasCallReg := true }
      | .macroOp .. | .fusedCmpBranch .. => { fl with hasMacroOp := true }
      | _ => fl
    change update (p.getSlot i) = _
    unfold PackedIrProg.getSlot IrOpView.decodeSlot
    cases p.getSlotRaw i with
    | mk lo hi =>
      dsimp only
      generalize IrOpView.byte0 lo = t
      split
      all_goals try rfl
      have h : 28 ≤ t := by
        have neg (a b : UInt8) : (a = b → False) ↔ a.toNat ≠ b.toNat := by
          simp [UInt8.toNat_inj]
        simp only [neg, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
        omega
      have h15 : t ≠ 15 := by assumption
      have h17 : t ≠ 17 := by assumption
      simp only [beq_iff_eq, h15, h17, h, ↓reduceIte]
      rfl

def scanProgTags (p : PackedIrProg) : ProgFlags := scanTags p p.numSlots 0 {}

@[csimp] theorem scanProgFlags_eq_tags : @scanProgFlags = @scanProgTags := by
  funext p
  exact scanTags_eq p _ _ _

#trjitt_verify_axioms computeVerifiedLiveness_eq_sparse
#trjitt_verify_axioms scanProgFlags_eq_tags
#trjitt_verify_axioms fastSlotLiveReq_eq_slotLiveReq
#trjitt_verify_axioms fastSlotLiveReq_local
#trjitt_verify_axioms fastSlotLiveReq_mono
#trjitt_verify_axioms livenessFixpoint_eq_sparseWorklist
#trjitt_verify_axioms fastSparseLivenessFixpoint_size
#trjitt_verify_axioms fastSparseLivenessFixpoint_sound

end Trjitt.Ir.FastLiveness
