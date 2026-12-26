-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Summary
import Trjitt.Backend.Arm64ColdSym
import Trjitt.Backend.Arm64IsaAuditSound

/-!
# Local control flow for funded A64 calls

The ordinary call follows the prefix. Each failed test jumps to its first word.
Each successful leaf jumps past the link reload. Distances include any sibling
subtrees laid out between the leaf and the ordinary call. Instructions use the
same symbolic state, stepper and image predicate as the ARM64 driver.
-/

set_option autoImplicit false
namespace Trjitt.Backend.Arm64Funded
open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Arm64Cold Arm64IsaLemmas Arm64Emit Arm64ExtStepper Arm64ProofBase Arm64OpSimAlu

abbrev X := BitVec 5
abbrev V := BitVec 64
abbrev Word := BitVec 32

/-- Straight-line code and local forward edges. A fork's taken child is second. -/
inductive Block where
  | done
  | seq (ops : List I) (k : Block)
  | reject (cc : BitVec 4) (k : Block)
  | fork (cc : BitVec 4) (left right : Block)

def Block.size : Block → Nat
  | .done => 1
  | .seq xs k => xs.length + k.size
  | .reject _ k => 1 + k.size
  | .fork _ l r => 1 + l.size + r.size

def Block.words (rest slow : Nat) : Block → List Word
  | .done => [encodeB (BitVec.ofInt 26 (Int.ofNat (1 + rest + slow)))]
  | .seq xs k => xs.map I.op ++ k.words rest slow
  | .reject c k => encodeBcond c (BitVec.ofNat 19 (1 + k.size + rest)) :: k.words rest slow
  | .fork c l r => encodeBcond c (BitVec.ofNat 19 (1 + l.size)) ::
      (l.words (r.size + rest) slow ++ r.words rest slow)

theorem Block.length (p : Block) (rest slow : Nat) : (p.words rest slow).length = p.size := by
  induction p generalizing rest <;> simp only [words, size, List.length_append, List.length_cons,
    List.length_nil, List.length_map, *] <;> omega

def Block.eval : Block → Sy → Bool × Sy
  | .done, z => (true,z)
  | .seq xs k, z => k.eval (exec xs z)
  | .reject c k, z => if z.F c = some true then (false,z) else k.eval z
  | .fork c l r, z => if z.F c = some true then r.eval z else l.eval z

def Block.valid : Block → Sy → Prop
  | .done, _ => True
  | .seq xs k, z => pre xs z ∧ k.valid (exec xs z)
  | .reject c k, z => (z.F c).isSome = true ∧ (z.F c = some false → k.valid z)
  | .fork c l r, z => (z.F c).isSome = true ∧ (if z.F c = some true then r.valid z else l.valid z)

def Placed (base : V) (img : ByteArray) (i : Nat) (xs : List Word) : Prop :=
  LAt base img (fun _ => 0) 0 i (xs.map L.w)

variable {base : V} {img : ByteArray} {i : Nat} {z : Sy} {t : ArmState}

theorem split_at {a b : List Word} (h : Placed base img i (a ++ b)) :
    Placed base img i a ∧ Placed base img (i + a.length) b := by
  have e : len (a.map L.w) = a.length := by
    clear h
    induction a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, len, L.len, List.length_cons] at *
      rw [ih, Nat.add_comm]
  unfold Placed at *
  rw [List.map_append, lat_append, e] at h
  exact h

theorem Block.run (p : Block) {rest slow : Nat} (range : p.size + rest + slow < 2^18)
    (code : Placed base img i (p.words rest slow)) (o : On base img i z t) (v : p.valid z) :
    Go t (On base img (i + p.size + rest + if (p.eval z).1 then slow else 0) (p.eval z).2) := by
  induction p generalizing i z t rest with
  | done =>
    simp only [size, eval, ↓reduceIte] at range ⊢
    rw [show i + 1 + rest + slow = i + (1 + rest + slow) by omega]
    exact o.jump (f := fun _ => i + (1 + rest + slow))
      ((stepSpec_b defaultZoneMap (wordAddr base i) (BitVec.ofInt 26 (Int.ofNat (1+rest+slow)))).conseq
        (fun _ h => h) (fun _ _ _ _ _ h => h.trans (Arm64SlowMem.branch26 base i (1+rest+slow) (by omega))))
      rfl ⟨o.at'.2, code.1 t o.at'.1⟩ rfl
  | seq xs k ih =>
    have h := split_at (a := xs.map I.op) (b := k.words rest slow) code
    rw [List.length_map] at h
    have hw := h.1
    unfold Placed at hw
    rw [List.map_map] at hw
    simp only [size, eval, ← Nat.add_assoc] at range ⊢
    exact (o.run xs hw v.1).trans fun _ u => ih (by omega) h.2 u v.2
  | reject c k ih =>
    simp only [size] at range
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp v.1
    have step := o.skip (c := c) (n := 1 + k.size + rest) (by omega) code.1 hb
    cases b <;> simp only [eval, hb, size, Bool.false_eq_true, Option.some.injEq, ↓reduceIte] at step ⊢
    · rw [← Nat.add_assoc i 1]
      exact step.trans fun _ u => ih (by omega) code.2 u (v.2 hb)
    · rw [Nat.add_zero, ← Nat.add_assoc, ← Nat.add_assoc] at *
      exact step
  | fork c l r il ir =>
    simp only [size] at range
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp v.1
    have step := o.skip (c := c) (n := 1 + l.size) (by omega) code.1 hb
    have h := split_at (i := i+1) (a := l.words (r.size + rest) slow) (b := r.words rest slow) code.2
    rw [Block.length] at h
    have hv := v.2
    cases b <;> simp only [eval, hb, size, Bool.false_eq_true, Option.some.injEq, ↓reduceIte] at step hv ⊢
    · rw [show i + (1 + l.size + r.size) + rest = i + 1 + l.size + (r.size + rest) by omega]
      exact step.trans fun _ u => il (by omega) h.1 u hv
    · rw [← Nat.add_assoc] at step
      rw [show i + (1 + l.size + r.size) = i + 1 + l.size + r.size by omega]
      exact step.trans fun _ u => ir (by omega) h.2 u hv

/-- Offset in eight-byte words from the biased frame base X20. -/
def distance (off : Nat) : V := BitVec.ofNat 64 (4096 - 8 * off)

def pointer (off : Nat) (k : Block) : Block :=
  .seq [subR 13 11 2, movz 14 (BitVec.ofNat 16 (4096 - 8 * off)) 0, cmpR 13 14]
    (.reject Cond.ne k)

def guarded (need depth : Nat) (ptr : Bool) (off : Nat) (k : Block) : Block :=
  .seq [cmpI xCu (BitVec.ofNat 12 need)] (.reject Cond.lt
    (.seq [cmpI xCallDepth (BitVec.ofNat 12 (63 - depth))] (.reject Cond.cs
      (if ptr then pointer off k else k))))

/-- The guard also reserves space for any nested calls that the guest makes. -/
def funded (need depth : Nat) (ptr : Bool) (off : Nat) (G : Regs) : Prop :=
  (need : Int) ≤ (G xCu).toInt ∧ (G xCallDepth).toNat < 63 - depth ∧
  (ptr = true → G 11 - G 2 = distance off)

def frameOK (ver : Version) (cfg : AgaveConfig) : Bool :=
  fixedFrame4K ver cfg && !cfg.enableStackFrameGaps && cfg.maxCallDepth == 64

def ordinary (ver : Version) (cfg : AgaveConfig) (stub dst : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitCallPushToBuf b ver cfg stub
  (emitBlToTarget b dst).emitArm64Word (encodeLdp64Post 30 31 31 2)

def slowSize (ver : Version) (cfg : AgaveConfig) := measureCallPushWords ver cfg + 2

def emit (ver : Version) (cfg : AgaveConfig) (stub dst : UInt32) (p : Option Block) (b : CodeBuf) : CodeBuf :=
  let b := match p with
    | some k => if k.size + slowSize ver cfg < 2^18 then
        (k.words 0 (slowSize ver cfg)).foldl CodeBuf.emitArm64Word b else b
    | none => b
  ordinary ver cfg stub dst b

#trjitt_verify_axioms Block.length
#trjitt_verify_axioms split_at
#trjitt_verify_axioms Block.run

/-- Which symbolic inputs matter after comparing the meter, depth and optional hint. -/
def Preserves (z u : Sy) : Prop :=
  Same [13,14] z.G u.G ∧ u.M = z.M

def Meets (k : Block) (z : Sy) (Q : Bool → Sy → Prop) : Prop :=
  k.valid z ∧ Q (k.eval z).1 (k.eval z).2

theorem Meets.run {k : Block} {Q : Bool → Sy → Prop} {slow : Nat} (h : Meets k z Q)
    (range : k.size + slow < 2^18) (code : Placed base img i (k.words 0 slow)) (o : On base img i z t) :
    Go t (fun t' => ∃ ok u, On base img (i + k.size + if ok then slow else 0) u t' ∧ Q ok u) :=
  (k.run range code o h.1).mono fun _ ht => ⟨_,_,ht,h.2⟩

theorem Meets.seq {k : Block} {xs : List I} {Q : Bool → Sy → Prop}
    (hx : pre xs z) (h : Meets k (exec xs z) Q) : Meets (.seq xs k) z Q :=
  ⟨⟨hx,h.1⟩,h.2⟩

theorem Meets.reject {k : Block} {c : BitVec 4} {Q : Bool → Sy → Prop} {b : Bool}
    (hf : z.F c = some b) (miss : b = true → Q false z)
    (pass : b = false → Meets k z Q) : Meets (.reject c k) z Q := by
  cases b
  · have h := pass rfl
    exact ⟨⟨by rw [hf]; rfl, fun _ => h.1⟩, by rw [Block.eval, hf, ite_eq_right (by decide)]; exact h.2⟩
  · exact ⟨⟨by rw [hf]; rfl, fun he => by rw [hf] at he; cases he⟩,
      by rw [Block.eval, ite_eq_left hf]; exact miss rfl⟩

theorem Meets.fork {l r : Block} {c : BitVec 4} {Q : Bool → Sy → Prop} {b : Bool}
    (hf : z.F c = some b) (left : b = false → Meets l z Q)
    (right : b = true → Meets r z Q) : Meets (.fork c l r) z Q := by
  cases b
  · have h := left rfl
    exact ⟨⟨by rw [hf]; rfl, by rw [hf, ite_eq_right (by decide)]; exact h.1⟩,
      by rw [Block.eval, hf, ite_eq_right (by decide)]; exact h.2⟩
  · have h := right rfl
    exact ⟨⟨by rw [hf]; rfl, by rw [ite_eq_left hf]; exact h.1⟩,
      by rw [Block.eval, ite_eq_left hf]; exact h.2⟩

theorem paidCmp (need : Nat) (hn : need < 4096) (z : Sy) :
    ((cmpI xCu (BitVec.ofNat 12 need)).f z).F Cond.lt =
      some (decide ((z.G xCu).toInt < (need : Int))) := by
  let v := (BitVec.ofNat 12 need).zeroExtend 64
  have h : v.toInt = (need : Int) := by
    simp only [v, BitVec.zeroExtend_eq_setWidth, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    split <;> omega
  rw [← h] -- keep the comparison immediate on the left
  rfl

theorem depthCmp (d : Nat) (z : Sy) :
    ((cmpI xCallDepth (BitVec.ofNat 12 (63-d))).f z).F Cond.cs =
      some (decide (63-d ≤ (z.G xCallDepth).toNat)) := by
  change some (decide (((BitVec.ofNat 12 (63-d)).zeroExtend 64).toNat ≤ (z.G xCallDepth).toNat)) = _
  have he : ((BitVec.ofNat 12 (63-d)).zeroExtend 64).toNat = 63-d := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [he]

theorem ptrCmp (off : Nat) (z : Sy) :
    (exec [subR 13 11 2, movz 14 (BitVec.ofNat 16 (4096 - 8 * off)) 0, cmpR 13 14] z).F Cond.ne =
      some (decide (z.G 11 - z.G 2 ≠ distance off)) := by
  let x := BitVec.ofNat 16 (4096 - 8 * off)
  have e : BitVec.partInstall (0#2 ++ 0#4).toNat 16 x 0#64 = distance off := by
    change BitVec.partInstall 0 16 x 0#64 = _
    have ez : BitVec.partInstall 0 16 x 0#64 = x.zeroExtend 64 := by
      simp [BitVec.partInstall]
    rw [ez]
    apply BitVec.eq_of_toNat_eq
    simp only [x, distance, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change some (UInt64.ofBitVec (z.G 11 - z.G 2) != UInt64.ofBitVec
    (BitVec.partInstall (0#2 ++ 0#4).toNat 16 x 0#64)) = _
  rw [e]
  congr 1

theorem guards {need depth off : Nat} {ptr : Bool} {k : Block} {Q : Bool → Sy → Prop}
    (hn : need < 4096)
    (miss : ∀ u, Preserves z u → ¬funded need depth ptr off z.G → Q false u)
    (hit : ∀ u, Preserves z u → funded need depth ptr off z.G → Meets k u Q) :
    Meets (guarded need depth ptr off k) z Q := by
  refine Meets.seq ⟨trivial,trivial⟩ (Meets.reject (paidCmp _ hn z) ?_ ?_)
  · intro h
    exact miss _ ⟨.refl _ _,rfl⟩ fun a => (Int.not_lt_of_ge a.1) (of_decide_eq_true h)
  intro h
  have pay := Int.le_of_not_gt (of_decide_eq_false h)
  refine Meets.seq ⟨trivial,trivial⟩ (Meets.reject (depthCmp _ _) ?_ ?_)
  · intro hd
    exact miss _ ⟨.refl _ _,rfl⟩ fun a => (Nat.not_le_of_gt a.2.1) (of_decide_eq_true hd)
  intro hd
  have room : (z.G xCallDepth).toNat < 63-depth := Nat.lt_of_not_ge (of_decide_eq_false hd)
  cases ptr
  · exact hit _ ⟨.refl _ _,rfl⟩ ⟨pay,room,by simp⟩
  · refine Meets.seq ⟨trivial,trivial,trivial,trivial⟩ (Meets.reject (ptrCmp off _) ?_ ?_)
    · intro hp
      exact miss _ ⟨.up (.up (.refl _ _) (by decide) _) (by decide) _,rfl⟩
        fun a => (of_decide_eq_true hp) (a.2.2 rfl)
    · intro hp
      exact hit _ ⟨.up (.up (.refl _ _) (by decide) _) (by decide) _,rfl⟩
        ⟨pay,room, fun _ => Classical.byContradiction (of_decide_eq_false hp)⟩

#trjitt_verify_axioms Meets.run
#trjitt_verify_axioms Meets.seq
#trjitt_verify_axioms Meets.reject
#trjitt_verify_axioms Meets.fork
#trjitt_verify_axioms paidCmp
#trjitt_verify_axioms depthCmp
#trjitt_verify_axioms ptrCmp
#trjitt_verify_axioms guards

/-- Frame offsets are scaled exactly as in STR. -/
def at8 (base : V) (n : Nat) := base + (zeroExtend 64 (BitVec.ofNat 12 n) <<< 3)

def store (base : V) (m : Memory) (n : Nat) (v : V) := Memory.write_bytes 8 (at8 base n) v m

def pin (z : Sy) (r : Trjitt.Decompile.Summary.Regs) : Sy :=
  ⟨up (up (up (up (up z.G 2 r.r1.toBitVec) 3 r.r2.toBitVec) 4 r.r3.toBitVec)
    5 r.r4.toBitVec) 6 r.r5.toBitVec,z.F,z.M⟩

structure View where
  v0 : V
  v1 : V
  v2 : V
  v3 : V
  v4 : V
  v5 : V
  meter : V
  mem : Memory

def view (z : Sy) : View := ⟨z.G 1,z.G 2,z.G 3,z.G 4,z.G 5,z.G 6,z.G 12,z.M⟩

def tuple (r : Trjitt.Decompile.Summary.Regs) (cu : V) (m : Memory) : View :=
  ⟨r.r0.toBitVec,r.r1.toBitVec,r.r2.toBitVec,r.r3.toBitVec,r.r4.toBitVec,r.r5.toBitVec,cu,m⟩

def matchesArgs (z : Sy) (r : Trjitt.Decompile.Summary.Regs) : Prop :=
  z.G 2 = r.r1.toBitVec ∧ z.G 3 = r.r2.toBitVec ∧ z.G 4 = r.r3.toBitVec ∧
  z.G 5 = r.r4.toBitVec ∧ z.G 6 = r.r5.toBitVec

theorem pin_eq {z : Sy} {r : Trjitt.Decompile.Summary.Regs} (h : matchesArgs z r) : pin z r = z := by
  have e (g : Arm64Cold.Regs) (n : X) : up g n (g n) = g := by
    funext k
    by_cases hk : k = n
    · subst k; exact up_self _ _ _
    exact up_ne _ _ hk
  unfold pin
  rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2.1,← h.2.2.2.2,e,e,e,e,e]

#trjitt_verify_axioms pin_eq

/-! ## From the emitted buffer to the relocated program -/

open Arm64Driver TargetCfgSim Arm64MemCallProofs Arm64OpSim

theorem words_extend (ws : List Word) (b : CodeBuf) :
    CodeBufExtends b (ws.foldl CodeBuf.emitArm64Word b) := by
  induction ws generalizing b with
  | nil => exact .refl _
  | cons w ws ih => exact (CodeBufExtends.emitArm64Word b w).trans (ih _)

theorem words_size (ws : List Word) (b : CodeBuf) :
    (ws.foldl CodeBuf.emitArm64Word b).bytes.size = b.bytes.size + 4 * ws.length := by
  induction ws generalizing b with
  | nil => simp
  | cons w ws ih => rw [List.foldl_cons,ih,emitArm64Word_size,List.length_cons]; omega

theorem words_placed {b cb : CodeBuf} {offs : Array UInt32} {ws : List Word}
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4*i)
    (he : CodeBufExtends (ws.foldl CodeBuf.emitArm64Word b) cb) :
    Placed base (applyArm64Fixups cb offs) i ws := by
  induction ws generalizing b i with
  | nil => trivial
  | cons w ws ih =>
    rw [List.foldl_cons] at he
    have e := (words_extend ws (b.emitArm64Word w)).trans he
    exact ⟨fun _ h => fetch_emitted_word hw hz e h,
      ih (hw.emitArm64Word _) (by rw [emitArm64Word_size,hz]; omega) he⟩

theorem ordinary_size (ver : Version) (cfg : AgaveConfig) (stub dst : UInt32) (b : CodeBuf) :
    (ordinary ver cfg stub dst b).bytes.size = b.bytes.size + 4 * slowSize ver cfg := by
  rw [ordinary,emitArm64Word_size,emitBlToTarget_size,emitCallPushToBuf_size,slowSize]
  omega

theorem emit_size {ver : Version} {cfg : AgaveConfig} {k : Block}
    (hr : k.size + slowSize ver cfg < 2^18) (stub dst : UInt32) (b : CodeBuf) :
    (emit ver cfg stub dst (some k) b).bytes.size = b.bytes.size + 4 * (k.size + slowSize ver cfg) := by
  simp only [emit,hr,↓reduceIte,ordinary_size,words_size,Block.length]
  omega

theorem emit_placed {ver : Version} {cfg : AgaveConfig} {k : Block} {stub dst : UInt32}
    {b cb : CodeBuf} {offs : Array UInt32} (hr : k.size + slowSize ver cfg < 2^18)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4*i) (small : cb.bytes.size < 2^32)
    (he : CodeBufExtends (emit ver cfg stub dst (some k) b) cb) :
    Placed base (applyArm64Fixups cb offs) i (k.words 0 (slowSize ver cfg)) := by
  simp only [emit,hr,↓reduceIte] at he
  have grow (a : CodeBuf) : Grew a (ordinary ver cfg stub dst a) := by
    unfold ordinary
    infer_instance
  exact words_placed hw hz (((grow _).ext (Nat.lt_of_le_of_lt he.bytesPrefix.1 small)).trans he)

#trjitt_verify_axioms words_extend
#trjitt_verify_axioms words_size
#trjitt_verify_axioms words_placed
#trjitt_verify_axioms ordinary_size
#trjitt_verify_axioms emit_size
#trjitt_verify_axioms emit_placed
end Trjitt.Backend.Arm64Funded
