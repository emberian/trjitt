import Trjitt.Backend.Arm64SpillKit
import Trjitt.Backend.Arm64StoreWalk
import Trjitt.Backend.X64RefreshProofs

/-!
# One entry of the ARM64 region tables

The prologue, the syscall helper and the store callback fill two five-entry tables of
`(host_ptr - tag * 2^32, length)` pairs from the context. `tableSlot` runs the words that fill one
entry and gives the pair it stores, in terms of the same `slotAdj` and `slotEff` as the x86-64
refresh helper: both backends store the same table.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (add_toNat read_congr)
open Trjitt.Backend.X64Adequacy (slotAdj slotEff effLenWord)
open Trjitt.Backend.X64EmitOps (canonicalTagVaddr)

/-- The words of one entry, `imm` being its scaled offset from `x29`. -/
def slotWords (tag : Nat) (pair7 : BitVec 7) (check : Bool) (imm : BitVec 7) : List (BitVec 32) :=
  [encodeLdp64Signed xTmp1 xTmp2 xCtx pair7, encodeMovz64 xTmp3 1#16 2#2, encodeCmpReg64 xTmp2 xTmp3,
   encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls] ++
  ((if check then [encodeLdr64 xTmp3 xCtx 21#12, encodeMovz64 xWin0 (BitVec.ofNat 16 tag) 2#2,
      encodeCmpReg64 xTmp3 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq] else []) ++
  ((if tag == 0 then [] else [encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2, encodeSubReg64 xTmp1 xTmp1 xTmp3]) ++
  [encodeStp64Signed xTmp1 xTmp2 29#5 imm]))

/-- Registers one entry may write. -/
def slotMask : UInt32 := probeMask ||| regBit 16

/-- After the entry's words: one pair stored, only scratch registers changed. -/
structure SlotDone (base : BitVec 64) (j : Nat) (s : ArmState) (a : BitVec 64) (val : BitVec (16 * 8))
    (t : ArmState) : Prop where
  run  : ∃ k, StepN arm64HostMachine k s t
  pc   : r .PC t = wordAddr base j
  err  : r .ERR t = .None
  prog : t.program = s.program
  gpr  : ∀ rn : BitVec 5, ((slotMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) t = r (.GPR rn) s
  sp   : r (.GPR 31#5) t = r (.GPR 31#5) s
  mem  : t.mem = (write_mem_bytes 16 a val s).mem

theorem tag_movz (tag : Nat) (ht : tag ≤ 4) :
    BitVec.partInstall 32 16 (BitVec.ofNat 16 tag) 0#64 = (canonicalTagVaddr tag).toBitVec := by
  have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Progress inside an entry: the pair so far in `xTmp1` and `xTmp2`. -/
structure SlotAt (base : BitVec 64) (j : Nat) (s : ArmState) (p e : BitVec 64) (t : ArmState) : Prop where
  cur : Cur base slotMask s j t
  ptr : r (.GPR xTmp1) t = p
  len : r (.GPR xTmp2) t = e

/-- Words 0 to 3: load the pair and clamp a length above `2^32` to 0. -/
theorem slotClamp (base : BitVec 64) (i : Nat) (pair7 : BitVec 7) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s [encodeLdp64Signed xTmp1 xTmp2 xCtx pair7, encodeMovz64 xTmp3 1#16 2#2,
      encodeCmpReg64 xTmp2 xTmp3, encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls]) {ptr len : BitVec 64}
    (hp : read_mem_bytes 16 (r (.GPR xCtx) s + (BitVec.signExtend 64 pair7 <<< 3)) s = (len ++ ptr).cast (by decide)) :
    ∃ t, SlotAt base (i + 4) s ptr (effLenWord len) t := by
  obtain ⟨s1, c1, g1, _, p1, l1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xTmp1 xTmp2 xCtx pair7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by simp), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [hp] at p1 l1
  have p1 : r (.GPR xTmp1) s1 = ptr := p1.trans (pair_lo len ptr)
  have l1 : r (.GPR xTmp2) s1 = len := l1.trans (pair_hi len ptr)
  obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movz64 _ (wordAddr base (i + 1)) xTmp3 1#16 2#2 (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e2 : r (.GPR xTmp3) s2 = 0x100000000#64 := e2.trans (by decide)
  obtain ⟨s3, c3, g3, _, q3⟩ := c2.step (j := i + 3)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 2)) xTmp2 xTmp3 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 := q3 .le (by decide)
  rw [g2.gpr _ (by decide), l1, e2] at z3
  obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := i + 4)
    (stepSpec_csel64_zr _ (wordAddr base (i + 3)) xTmp2 xTmp2 Cond.ls (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  refine ⟨s4, c4.widen (by decide), ((g2.trans (g3.trans g4)).gpr _ (by decide)).trans p1, ?_⟩
  rw [e4, g3.gpr _ (by decide), g2.gpr _ (by decide), l1]
  have z : ConditionHolds Cond.ls s3 = decide (len.toNat ≤ 2 ^ 32) := z3
  rw [z]
  unfold effLenWord
  by_cases h : len.toNat ≤ 2 ^ 32
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]; rfl

/-- The rodata check: drop the length unless `ctx.rodata_vaddr` is the tag's base. -/
theorem slotCheck {base : BitVec 64} {j tag : Nat} {s t : ArmState} {p e rv : BitVec 64} (ht : tag ≤ 4)
    (h : SlotAt base j s p e t)
    (hw : HasWords base j s [encodeLdr64 xTmp3 xCtx 21#12, encodeMovz64 xWin0 (BitVec.ofNat 16 tag) 2#2,
      encodeCmpReg64 xTmp3 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq])
    (hrv : read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rv) :
    ∃ u, SlotAt base (j + 4) s p (if (canonicalTagVaddr tag).toBitVec ^^^ rv = 0 then e else 0) u := by
  obtain ⟨s1, c1, g1, _, e1⟩ := h.cur.step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp3 xCtx 21#12 (by decide) (by decide))
    ⟨h.cur.pc, h.cur.fetch (hw 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [h.cur.frame.gpr xCtx (by decide), show (BitVec.zeroExtend 64 21#12 <<< 3 : BitVec 64) = 0xA8#64 by decide,
    read_congr (s := s) (by decide) (fun _ _ => congrFun h.cur.frame.mem_eq_of_pure _), hrv] at e1
  obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := j + 2)
    (stepSpec_movz64 _ (wordAddr base (j + 1)) xWin0 (BitVec.ofNat 16 tag) 2#2 (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e2 : r (.GPR xWin0) s2 = (canonicalTagVaddr tag).toBitVec := e2.trans (tag_movz tag ht)
  obtain ⟨s3, c3, g3, _, q3⟩ := c2.step (j := j + 3)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 2)) xTmp3 xWin0 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 := q3 .eq (by decide)
  rw [g2.gpr _ (by decide), e1, e2] at z3
  obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := j + 4)
    (stepSpec_csel64_zr _ (wordAddr base (j + 3)) xTmp2 xTmp2 Cond.eq (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have g := g1.trans (g2.trans (g3.trans g4))
  refine ⟨s4, c4.widen (by decide), (g.gpr _ (by decide)).trans h.ptr, ?_⟩
  rw [e4, (g1.trans (g2.trans g3)).gpr _ (by decide), h.len]
  have z : ConditionHolds Cond.eq s3 = decide (rv = (canonicalTagVaddr tag).toBitVec) := by
    refine z3.trans ?_
    by_cases h : rv = (canonicalTagVaddr tag).toBitVec
    · rw [decide_eq_true h, h]; simp [evalJcc64]
    · rw [decide_eq_false h]
      simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq]
      exact fun hc => h (congrArg UInt64.toBitVec hc)
  rw [z]
  by_cases h : rv = (canonicalTagVaddr tag).toBitVec
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left (by rw [h, BitVec.xor_self]; rfl)]
  · have hx : ¬ ((canonicalTagVaddr tag).toBitVec ^^^ rv = 0) := fun hx => h (BitVec.xor_eq_zero_iff.mp hx).symm
    rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right hx]
    rfl

/-- Adjust the pointer and store the pair. -/
theorem slotStore {base : BitVec 64} {j tag : Nat} {s t : ArmState} {p e : BitVec 64} {imm : BitVec 7} (ht : tag ≤ 4)
    (h : SlotAt base j s p e t)
    (hw : HasWords base j s ((if tag == 0 then [] else [encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2,
      encodeSubReg64 xTmp1 xTmp1 xTmp3]) ++ [encodeStp64Signed xTmp1 xTmp2 29#5 imm])) :
    ∃ u, SlotDone base (j + (if tag == 0 then 1 else 3)) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
      ((e ++ slotAdj tag p).cast (by decide)) u := by
  have fin : ∀ {k : Nat} {t : ArmState} {q : BitVec 64}, SlotAt base k s q e t →
      fetch_inst (wordAddr base k) s = some (encodeStp64Signed xTmp1 xTmp2 29#5 imm) →
      ∃ u, SlotDone base (k + 1) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
        ((e ++ q).cast (by decide)) u := by
    intro k t q h hf
    have hs : stepi_arm64_ext t = w .PC (wordAddr base k + 4#64)
        (write_mem_bytes 16 (r (.GPR 29#5) t + (BitVec.signExtend 64 imm <<< 3))
          ((r (.GPR xTmp2) t ++ r (.GPR xTmp1) t).cast (by decide)) t) := by
      rw [stepi_ext_eq_stepi_of_decode h.cur.frame.err h.cur.pc (h.cur.fetch hf) (decode_encodeStp64Signed xTmp1 xTmp2 29#5 imm)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      exact Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Signed t _ xTmp1 xTmp2 29#5 imm (by decide) (by decide)
        (fun h => absurd h (by decide)) h.cur.frame.err h.cur.pc (h.cur.fetch hf)
    obtain ⟨u, wu⟩ := Wrote.of_eq h.cur.frame.err hs
    obtain ⟨n, hn⟩ := h.cur.run
    refine ⟨u, ⟨n + 1, hn.trans (.succ wu.step (.zero _))⟩, wu.pc, wu.err, wu.program.trans h.cur.frame.prog,
      fun rn hr => (wu.gpr rn).trans (h.cur.frame.gpr rn hr), (wu.gpr _).trans h.cur.frame.sp, ?_⟩
    rw [wu.mem, h.ptr, h.len, h.cur.frame.gpr 29#5 (by decide), Memory.write_mem_bytes_eq_mem_write_bytes,
      Memory.write_mem_bytes_eq_mem_write_bytes, h.cur.frame.mem_eq_of_pure]
  unfold slotAdj
  by_cases h0 : tag = 0
  · subst h0
    obtain ⟨_, w1⟩ := hw.append
    exact fin h (w1 0 (by simp))
  · have hb : (tag == 0) = false := by simpa using h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [ite_eq_right h0]
    obtain ⟨w0, w1⟩ := hw.append
    obtain ⟨s1, c1, g1, _, e1⟩ := h.cur.step (j := j + 1)
      (stepSpec_movz64 _ (wordAddr base j) xTmp3 (BitVec.ofNat 16 tag) 2#2 (by decide))
      ⟨h.cur.pc, h.cur.fetch (w0 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have e1 : r (.GPR xTmp3) s1 = (canonicalTagVaddr tag).toBitVec := e1.trans (tag_movz tag ht)
    obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := j + 2)
      (stepSpec_subReg64 _ (wordAddr base (j + 1)) xTmp1 xTmp1 xTmp3 (by decide) (by decide) (by decide))
      ⟨c1.pc, c1.fetch (w0 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [g1.gpr _ (by decide), h.ptr, e1] at e2
    exact fin ⟨c2.widen (by decide), e2, (g2.gpr _ (by decide)).trans ((g1.gpr _ (by decide)).trans h.len)⟩ (w1 0 (by simp))

/-- **One table entry.** With the region's pointer and length at `ctx + pair7`, the entry
    `(slotAdj tag ptr, slotEff tag check len rv)` is stored at `x29 + imm`. -/
theorem tableSlot (base : BitVec 64) (i tag : Nat) (pair7 imm : BitVec 7) (check : Bool) (ht : tag ≤ 4)
    (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s (slotWords tag pair7 check imm)) {ptr len rv : BitVec 64}
    (hp : read_mem_bytes 16 (r (.GPR xCtx) s + (BitVec.signExtend 64 pair7 <<< 3)) s = (len ++ ptr).cast (by decide))
    (hrv : check = true → read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rv) :
    ∃ t, SlotDone base (i + (slotWords tag pair7 check imm).length) s
      (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
      ((slotEff tag check len rv ++ slotAdj tag ptr).cast (by decide)) t := by
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, w2⟩ := hw.append
  obtain ⟨t1, h1⟩ := slotClamp base i pair7 s hpc herr w0 hp
  cases check with
  | false =>
    obtain ⟨t2, h2⟩ := slotStore (j := i + 4) ht h1 w2
    refine ⟨t2, ?_⟩
    have e : slotEff tag false len rv = effLenWord len := by simp [slotEff]
    have hl : i + (slotWords tag pair7 false imm).length = i + 4 + (if tag == 0 then 1 else 3) := by
      unfold slotWords; by_cases h0 : tag = 0 <;> simp [h0] <;> omega
    rw [e, hl]; exact h2
  | true =>
    obtain ⟨t2, h2⟩ := slotCheck ht h1 w1 (hrv rfl)
    obtain ⟨t3, h3⟩ := slotStore (j := i + 4 + 4) ht h2 w2
    refine ⟨t3, ?_⟩
    have e : slotEff tag true len rv = if (canonicalTagVaddr tag).toBitVec ^^^ rv = 0 then effLenWord len else 0 := by
      unfold slotEff
      by_cases h : (canonicalTagVaddr tag).toBitVec ^^^ rv = 0 <;> simp [h]
    have hl : i + (slotWords tag pair7 true imm).length = i + 4 + 4 + (if tag == 0 then 1 else 3) := by
      unfold slotWords; by_cases h0 : tag = 0 <;> simp [h0] <;> omega
    rw [e, hl]; exact h3

#trjitt_verify_axioms slotClamp
#trjitt_verify_axioms slotCheck
#trjitt_verify_axioms slotStore
#trjitt_verify_axioms tableSlot
#trjitt_verify_axioms tag_movz

/-! ## Entries in a table rebuild

A rebuild can keep the limit in x16 for all ten rows. Only the tag-one row
checks the rodata address. These words also preserve x16 across each store. -/
namespace Hoisted

/-- The words of one entry, `imm` being its scaled offset from `x29`. -/
def slotWords (tag : Nat) (pair7 : BitVec 7) (check : Bool) (imm : BitVec 7) : List (BitVec 32) :=
  [encodeLdp64Signed xTmp1 xTmp2 xCtx pair7, encodeCmpReg64 xTmp2 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls] ++
  ((if check then [encodeLdr64 xTmp3 xCtx 21#12, encodeCmpReg64 xTmp3 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq] else []) ++
  ((if tag == 0 then [] else if tag == 1 then [encodeSubReg64 xTmp1 xTmp1 xWin0]
    else [encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2, encodeSubReg64 xTmp1 xTmp1 xTmp3]) ++
  [encodeStp64Signed xTmp1 xTmp2 29#5 imm]))

theorem limit_movz : BitVec.partInstall 32 16 (1#16) 0#64 = 0x100000000#64 := by decide

/-- After the entry's words: one pair stored, only scratch registers changed. -/
structure SlotDone (base : BitVec 64) (j : Nat) (s : ArmState) (a : BitVec 64) (val : BitVec (16 * 8))
    (t : ArmState) : Prop where
  run  : ∃ k, StepN arm64HostMachine k s t
  pc   : r .PC t = wordAddr base j
  err  : r .ERR t = .None
  prog : t.program = s.program
  gpr  : ∀ rn : BitVec 5, ((probeMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) t = r (.GPR rn) s
  sp   : r (.GPR 31#5) t = r (.GPR 31#5) s
  mem  : t.mem = (write_mem_bytes 16 a val s).mem

/-- Progress inside an entry: the pair so far in `xTmp1` and `xTmp2`. -/
structure SlotAt (base : BitVec 64) (j : Nat) (s : ArmState) (p e : BitVec 64) (t : ArmState) : Prop where
  cur : Cur base probeMask s j t
  ptr : r (.GPR xTmp1) t = p
  len : r (.GPR xTmp2) t = e

/-- Words 0 to 2: load the pair and clamp a length above `2^32` to 0. -/
theorem slotClamp (base : BitVec 64) (i : Nat) (pair7 : BitVec 7) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (lim : r (.GPR xWin0) s = 0x100000000#64)
    (hw : HasWords base i s [encodeLdp64Signed xTmp1 xTmp2 xCtx pair7,
      encodeCmpReg64 xTmp2 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls]) {ptr len : BitVec 64}
    (hp : read_mem_bytes 16 (r (.GPR xCtx) s + (BitVec.signExtend 64 pair7 <<< 3)) s = (len ++ ptr).cast (by decide)) :
    ∃ t, SlotAt base (i + 3) s ptr (effLenWord len) t := by
  obtain ⟨s1, c1, g1, _, p1, l1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xTmp1 xTmp2 xCtx pair7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by simp), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [hp] at p1 l1
  have p1 : r (.GPR xTmp1) s1 = ptr := p1.trans (pair_lo len ptr)
  have l1 : r (.GPR xTmp2) s1 = len := l1.trans (pair_hi len ptr)
  obtain ⟨s3, c3, g3, _, q3⟩ := c1.step (j := i + 2)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 1)) xTmp2 xWin0 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 := q3 .le (by decide)
  rw [l1, g1.gpr xWin0 (by decide), lim] at z3
  obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := i + 3)
    (stepSpec_csel64_zr _ (wordAddr base (i + 2)) xTmp2 xTmp2 Cond.ls (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 2 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  refine ⟨s4, c4.widen (by decide), ((g3.trans g4).gpr _ (by decide)).trans p1, ?_⟩
  rw [e4, g3.gpr _ (by decide), l1]
  have z : ConditionHolds Cond.ls s3 = decide (len.toNat ≤ 2 ^ 32) := z3
  rw [z]
  unfold effLenWord
  by_cases h : len.toNat ≤ 2 ^ 32
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]; rfl

/-- The rodata check: drop the length unless `ctx.rodata_vaddr` is the base of tag 1. -/
theorem slotCheck {base : BitVec 64} {j : Nat} {s t : ArmState} {p e rv : BitVec 64} (lim : r (.GPR xWin0) s = 0x100000000#64)
    (h : SlotAt base j s p e t)
    (hw : HasWords base j s [encodeLdr64 xTmp3 xCtx 21#12, encodeCmpReg64 xTmp3 xWin0, encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq])
    (hrv : read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rv) :
    ∃ u, SlotAt base (j + 3) s p (if (canonicalTagVaddr 1).toBitVec ^^^ rv = 0 then e else 0) u := by
  obtain ⟨s1, c1, g1, _, e1⟩ := h.cur.step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp3 xCtx 21#12 (by decide) (by decide))
    ⟨h.cur.pc, h.cur.fetch (hw 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [h.cur.frame.gpr xCtx (by decide), show (BitVec.zeroExtend 64 21#12 <<< 3 : BitVec 64) = 0xA8#64 by decide,
    read_congr (s := s) (by decide) (fun _ _ => congrFun h.cur.frame.mem_eq_of_pure _), hrv] at e1
  have e2 : r (.GPR xWin0) s1 = (canonicalTagVaddr 1).toBitVec :=
    (g1.gpr xWin0 (by decide)).trans ((h.cur.frame.gpr xWin0 (by decide)).trans (lim.trans (by decide)))
  obtain ⟨s3, c3, g3, _, q3⟩ := c1.step (j := j + 2)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 1)) xTmp3 xWin0 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 := q3 .eq (by decide)
  rw [e1, e2] at z3
  obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := j + 3)
    (stepSpec_csel64_zr _ (wordAddr base (j + 2)) xTmp2 xTmp2 Cond.eq (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 2 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have g := g1.trans (g3.trans g4)
  refine ⟨s4, c4.widen (by decide), (g.gpr _ (by decide)).trans h.ptr, ?_⟩
  rw [e4, (g1.trans g3).gpr _ (by decide), h.len]
  have z : ConditionHolds Cond.eq s3 = decide (rv = (canonicalTagVaddr 1).toBitVec) := by
    refine z3.trans ?_
    by_cases h : rv = (canonicalTagVaddr 1).toBitVec
    · rw [decide_eq_true h, h]; simp [evalJcc64]
    · rw [decide_eq_false h]
      simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq]
      exact fun hc => h (congrArg UInt64.toBitVec hc)
  rw [z]
  by_cases h : rv = (canonicalTagVaddr 1).toBitVec
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left (by rw [h, BitVec.xor_self]; rfl)]
  · have hx : ¬ ((canonicalTagVaddr 1).toBitVec ^^^ rv = 0) := fun hx => h (BitVec.xor_eq_zero_iff.mp hx).symm
    rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right hx]
    rfl

/-- Adjust the pointer and store the pair. -/
theorem slotStore {base : BitVec 64} {j tag : Nat} {s t : ArmState} {p e : BitVec 64} {imm : BitVec 7} (ht : tag ≤ 4)
    (lim : r (.GPR xWin0) s = 0x100000000#64) (h : SlotAt base j s p e t)
    (hw : HasWords base j s ((if tag == 0 then [] else if tag == 1 then [encodeSubReg64 xTmp1 xTmp1 xWin0]
      else [encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2, encodeSubReg64 xTmp1 xTmp1 xTmp3]) ++ [encodeStp64Signed xTmp1 xTmp2 29#5 imm])) :
    ∃ u, SlotDone base (j + (if tag == 0 then 1 else if tag == 1 then 2 else 3)) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
      ((e ++ slotAdj tag p).cast (by decide)) u := by
  have fin : ∀ {k : Nat} {t : ArmState} {q : BitVec 64}, SlotAt base k s q e t →
      fetch_inst (wordAddr base k) s = some (encodeStp64Signed xTmp1 xTmp2 29#5 imm) →
      ∃ u, SlotDone base (k + 1) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
        ((e ++ q).cast (by decide)) u := by
    intro k t q h hf
    have hs : stepi_arm64_ext t = w .PC (wordAddr base k + 4#64)
        (write_mem_bytes 16 (r (.GPR 29#5) t + (BitVec.signExtend 64 imm <<< 3))
          ((r (.GPR xTmp2) t ++ r (.GPR xTmp1) t).cast (by decide)) t) := by
      rw [stepi_ext_eq_stepi_of_decode h.cur.frame.err h.cur.pc (h.cur.fetch hf) (decode_encodeStp64Signed xTmp1 xTmp2 29#5 imm)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      exact Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Signed t _ xTmp1 xTmp2 29#5 imm (by decide) (by decide)
        (fun h => absurd h (by decide)) h.cur.frame.err h.cur.pc (h.cur.fetch hf)
    obtain ⟨u, wu⟩ := Wrote.of_eq h.cur.frame.err hs
    obtain ⟨n, hn⟩ := h.cur.run
    refine ⟨u, ⟨n + 1, hn.trans (.succ wu.step (.zero _))⟩, wu.pc, wu.err, wu.program.trans h.cur.frame.prog,
      fun rn hr => (wu.gpr rn).trans (h.cur.frame.gpr rn hr), (wu.gpr _).trans h.cur.frame.sp, ?_⟩
    rw [wu.mem, h.ptr, h.len, h.cur.frame.gpr 29#5 (by decide), Memory.write_mem_bytes_eq_mem_write_bytes,
      Memory.write_mem_bytes_eq_mem_write_bytes, h.cur.frame.mem_eq_of_pure]
  unfold slotAdj
  by_cases h0 : tag = 0
  · subst h0
    obtain ⟨_, w1⟩ := hw.append
    exact fin h (w1 0 (by simp))
  · have hb : (tag == 0) = false := by simpa using h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [ite_eq_right h0]
    by_cases h1 : tag = 1
    · subst h1
      obtain ⟨w0, w1⟩ := hw.append
      obtain ⟨s2, c2, g2, _, e2⟩ := h.cur.step (j := j + 1)
        (stepSpec_subReg64 _ (wordAddr base j) xTmp1 xTmp1 xWin0 (by decide) (by decide) (by decide))
        ⟨h.cur.pc, h.cur.fetch (w0 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      rw [h.ptr, h.cur.frame.gpr xWin0 (by decide), lim.trans (show 0x100000000#64 = (canonicalTagVaddr 1).toBitVec by decide)] at e2
      exact fin ⟨c2.widen (by decide), e2, (g2.gpr _ (by decide)).trans h.len⟩ (w1 0 (by simp))
    have hb1 : (tag == 1) = false := by simpa using h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    obtain ⟨w0, w1⟩ := hw.append
    obtain ⟨s1, c1, g1, _, e1⟩ := h.cur.step (j := j + 1)
      (stepSpec_movz64 _ (wordAddr base j) xTmp3 (BitVec.ofNat 16 tag) 2#2 (by decide))
      ⟨h.cur.pc, h.cur.fetch (w0 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have e1 : r (.GPR xTmp3) s1 = (canonicalTagVaddr tag).toBitVec := e1.trans (tag_movz tag ht)
    obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := j + 2)
      (stepSpec_subReg64 _ (wordAddr base (j + 1)) xTmp1 xTmp1 xTmp3 (by decide) (by decide) (by decide))
      ⟨c1.pc, c1.fetch (w0 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [g1.gpr _ (by decide), h.ptr, e1] at e2
    exact fin ⟨c2.widen (by decide), e2, (g2.gpr _ (by decide)).trans ((g1.gpr _ (by decide)).trans h.len)⟩ (w1 0 (by simp))

/-- **One table entry.** With `2^32` in `xWin0` and the region's pointer and length at `ctx + pair7`, the entry
    `(slotAdj tag ptr, slotEff tag check len rv)` is stored at `x29 + imm`. -/
theorem tableSlot (base : BitVec 64) (i tag : Nat) (pair7 imm : BitVec 7) (check : Bool) (ht : tag ≤ 4) (hc : check = true → tag = 1)
    (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (lim : r (.GPR xWin0) s = 0x100000000#64)
    (hw : HasWords base i s (slotWords tag pair7 check imm)) {ptr len rv : BitVec 64}
    (hp : read_mem_bytes 16 (r (.GPR xCtx) s + (BitVec.signExtend 64 pair7 <<< 3)) s = (len ++ ptr).cast (by decide))
    (hrv : check = true → read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rv) :
    ∃ t, SlotDone base (i + (slotWords tag pair7 check imm).length) s
      (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3))
      ((slotEff tag check len rv ++ slotAdj tag ptr).cast (by decide)) t := by
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, w2⟩ := hw.append
  obtain ⟨t1, h1⟩ := slotClamp base i pair7 s hpc herr lim w0 hp
  cases check with
  | false =>
    obtain ⟨t2, h2⟩ := slotStore (j := i + 3) ht lim h1 w2
    refine ⟨t2, ?_⟩
    have e : slotEff tag false len rv = effLenWord len := by simp [slotEff]
    have hl : i + (slotWords tag pair7 false imm).length = i + 3 + (if tag == 0 then 1 else if tag == 1 then 2 else 3) := by
      unfold slotWords; by_cases h0 : tag = 0 <;> by_cases h1 : tag = 1 <;> simp [h0, h1] <;> omega
    rw [e, hl]; exact h2
  | true =>
    obtain rfl := hc rfl
    obtain ⟨t2, h2⟩ := slotCheck lim h1 w1 (hrv rfl)
    obtain ⟨t3, h3⟩ := slotStore (j := i + 3 + 3) ht lim h2 w2
    refine ⟨t3, ?_⟩
    have e : slotEff 1 true len rv = if (canonicalTagVaddr 1).toBitVec ^^^ rv = 0 then effLenWord len else 0 := by
      unfold slotEff
      by_cases h : (canonicalTagVaddr 1).toBitVec ^^^ rv = 0 <;> simp [h]
    rw [e]; exact h3

#trjitt_verify_axioms slotClamp
#trjitt_verify_axioms slotCheck
#trjitt_verify_axioms slotStore
#trjitt_verify_axioms tableSlot

end Hoisted

end Trjitt.Backend.Arm64SlowMem
