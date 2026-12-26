-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Cert
import Trjitt.Decompile.FissionTapeCall

/-!
# A tape's re-run of a division

What a tape means by a call is `replay`: the callee run by itself, on what it is given (`FissionTape.lean`). It is stricter than the
program's own run: a byte nobody stored, or a store that was not recorded, ends it. **`replay_divmod`**: for a
function with a certificate it does end, and gives quotient, remainder and the certificate's count of instructions.

A re-run also leaves a value for `r0`, which the tape keeps as the call's own value, and for a function that returns through memory the
certificate does not say what it is. So the three alone do not replace the call. **`replay_divmod_tape`** says when they do: in a tape where
no operation after the call reads that value (`Unread`, a test of the tape), the tape means the same with quotient and remainder in the four
cells, the certificate's count, and any value whatever for `r0`. That is what a host that computes the division itself relies on.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary FissionCert

/-- What a re-run has written: bytes in its frames, and cells of its caller. -/
abbrev Written := Std.HashMap Nat UInt8 × Array (Option UInt64)

def noRegs : Regs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def rst (fs : Array CallFrame) (pc : Nat) (R : Regs) (m : Written) : RSt := { pc, regs := R.arr, frames := fs, own := m.1, out := m.2 }

theorem rst_reg (fs : Array CallFrame) (pc : Nat) (R : Regs) (m : Written) (r : Reg) : (rst fs pc R m).reg r = R.get r.toNat := Regs.arr_get _ _
theorem rst_set (fs : Array CallFrame) (pc pc' : Nat) (R : Regs) (m : Written) (r : Reg) (v : UInt64) :
    ((rst fs pc R m).set r v).go pc' = rst fs pc' (R.set r.toNat v) m := by
  unfold rst RSt.set RSt.go
  simp only [Regs.arr_set]

section
variable (P : Prog) (c : CallSpec) (iv : Array UInt64)

def rl (m : Written) (w : MemWidth) (a : UInt64) : Option UInt64 := rload P c iv (rst #[] 0 noRegs m) a w
def rs (m : Written) (a v : UInt64) : Option Written := (rstore P c (rst #[] 0 noRegs m) a .b8 v).map fun s => (s.own, s.out)

/-- A word in the callee's frames. -/
def InOwn (a : UInt64) : Prop := ownPlace P c a .b8 = some true
/-- A cell of the caller's that the callee stores. -/
def InOut (m : Written) (a : UInt64) : Prop :=
  ownPlace P c a .b8 = some false ∧ 0x200000000 ≤ a ∧ m.2.size = c.outs.size ∧ ∃ i, cellIdx c.outs a .b8 = some i
end

variable {P : Prog} {c : CallSpec} {iv : Array UInt64} {m m' : Written} {a v b : UInt64}

theorem rs_own (h : InOwn P c a) : rs P c m a v = some (ownWrite m.1 a.toNat v 8, m.2) := by
  unfold rs rstore; rw [show ownPlace P c a .b8 = some true from h]; rfl

theorem rs_out (h : ownPlace P c a .b8 = some false) {i : Nat} (hi : cellIdx c.outs a .b8 = some i) :
    rs P c m a v = some (m.1, m.2.set! i (some (readM (fun j => byteOf v j) 0 .b8))) := by
  unfold rs rstore; rw [h]; simp only [hi]; rfl

theorem rstore_rst (fs : Array CallFrame) (pc : Nat) (R : Regs) : rstore P c (rst fs pc R m) a .b8 v = (rs P c m a v).map (rst fs pc R) := by
  unfold rs rstore
  generalize ownPlace P c a .b8 = q
  match q with
  | none => rfl
  | some true => rfl
  | some false => dsimp only; cases cellIdx c.outs a .b8 <;> rfl

theorem ownRead_congr {o o' : Std.HashMap Nat UInt8} : ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → o'[k]? = o[k]?) → ownRead o' a n = ownRead o a n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro a h
    simp only [ownRead, h a (Nat.le_refl _) (by omega), ih (a + 1) fun k h1 h2 => h k (by omega) (by omega)]

theorem word_self (v : UInt64) : readM (fun j => byteOf v j) 0 .b8 = v := by
  refine (readM_is _ 0 .b8).eq (b := fun i => byteOf v (0 + i)) (n := 8) fun i hi => ?_
  rw [ite_eq_left hi]
  show _ = byteOf v (0 + i)
  rw [Nat.zero_add]

attribute [local irreducible] ownWrite ownRead readM

theorem rl_self_own (h : InOwn P c a) : rl P c iv (ownWrite m.1 a.toNat v 8, m.2) .b8 a = some v := by
  unfold rl rload; rw [show ownPlace P c a .b8 = some true from h]
  obtain ⟨l, h1, h2, h3⟩ := ownRead_of (own := ownWrite m.1 a.toNat v 8) 8 a.toNat (fun i => byteOf v i) fun i hi => by
    rw [ownWrite_get, ite_eq_left (by omega)]; congr 2; omega
  show (ownRead (ownWrite m.1 a.toNat v 8) a.toNat 8).map leWord = _
  rw [h1]
  refine congrArg some ((leWord_is (Nat.le_refl 8) h2).eq fun i hi => ?_)
  rw [ite_eq_left hi]; exact (h3 i hi).symm

theorem rl_far (h : InOwn P c a ∨ InOut P c m a) (hs : rs P c m a v = some m') {w : MemWidth} (hf : Apart a 8 b w.bytes.toNat) :
    rl P c iv m' w b = rl P c iv m w b := by
  have hw : 0 < w.bytes.toNat := by cases w <;> decide
  rcases h with h | ⟨h, -, -, i, hi⟩
  · rw [rs_own h] at hs; rw [← Option.some.inj hs]
    unfold rl rload
    cases ho : ownPlace P c b w with
    | none => rfl
    | some t =>
      cases t
      · rfl
      · show (ownRead (ownWrite m.1 a.toNat v 8) b.toNat _).map leWord = (ownRead m.1 b.toNat _).map leWord
        rw [ownRead_congr (o := m.1)]
        intro k h1 h2
        rw [ownWrite_get, ite_eq_right (by unfold Apart at hf; omega)]
  · rw [rs_out h hi] at hs; rw [← Option.some.inj hs]
    unfold rl rload
    cases ho : ownPlace P c b w with
    | none => rfl
    | some t =>
      cases t
      · dsimp only
        split
        · cases hj : cellIdx c.outs b w with
          | none => rfl
          | some j =>
            have hne : i ≠ j := by
              rintro rfl
              have := (cellIdx_spec hi).2.symm.trans (cellIdx_spec hj).2
              cases this
              unfold Apart at hf; omega
            have : (m.2.set! i (some (readM (fun j => byteOf v j) 0 .b8))).getD j none = m.2.getD j none := by
              simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hne]
            simp only [rst, this]
        · rfl
      · rfl

theorem rstep_of {s : RSt} {i : Insn} (hf : Fetch P.p s.pc i) : rstep P c iv s = rexec P c iv s i := by
  unfold rstep; rw [ite_eq_right (Nat.not_le.mpr hf.1), hf.2]

/-- `n` steps of a re-run. -/
def RGo (P : Prog) (c : CallSpec) (iv : Array UInt64) (s : RSt) (n : Nat) (t : RSt) : Prop :=
  ∀ fuel k, rrun P c iv (fuel + n) k s = rrun P c iv fuel (k + n) t

theorem RGo.one {s t : RSt} (h : rstep P c iv s = some (.inl t)) : RGo P c iv s 1 t := by
  intro fuel k; rw [rrun, h]

theorem RGo.trans {s t u : RSt} {n n' : Nat} (h1 : RGo P c iv s n t) (h2 : RGo P c iv t n' u) : RGo P c iv s (n + n') u := by
  intro fuel k
  rw [show fuel + (n + n') = (fuel + n') + n by omega, h1, h2, Nat.add_assoc]

/-- **The re-run of a call as a machine.** -/
def rerun (P : Prog) (c : CallSpec) (iv : Array UInt64) : World P.p where
  S := Array CallFrame
  Mem := Written
  load m w a := rl P c iv m w a
  store m a v := rs P c m a v
  ok m a := InOwn P c a ∨ InOut P c m a
  own _ a := InOwn P c a
  room s d := s.size + d ≤ 23
  push s R pc := s.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩
  Go s pc R m n pc' R' m' := RGo P c iv (rst s pc R m) n (rst s pc' R' m')
  Trap s pc R m := rstep P c iv (rst s pc R m) = none
  own_ok h := .inl h
  store_some v h := by
    rcases h with h | ⟨h, -, -, i, hi⟩
    · exact ⟨_, rs_own h⟩
    · exact ⟨_, rs_out h hi⟩
  keep_ok {m a v m' b} hw hs h := by
    rcases h with h | ⟨h1, h2, hlt, hi⟩
    · exact .inl h
    · refine .inr ⟨h1, h2, ?_, hi⟩
      rcases hw with hw | ⟨hw, -, -, j, hj⟩
      · rw [rs_own hw] at hs; rw [← Option.some.inj hs]; exact hlt
      · rw [rs_out hw hj] at hs; rw [← Option.some.inj hs]; simpa using hlt
  keep_own _ _ h := h
  self {m a v m'} h hs := by
    rcases h with h | ⟨h, h2, hsz, i, hi⟩
    · rw [rs_own h] at hs; rw [← Option.some.inj hs]; exact rl_self_own h
    · rw [rs_out h hi] at hs; rw [← Option.some.inj hs]
      unfold rl rload
      rw [h]
      dsimp only
      rw [ite_eq_left h2, hi]
      have hlt : i < m.2.size := by rw [hsz]; exact (cellIdx_spec hi).1
      have : (m.2.set! i (some (readM (fun j => byteOf v j) 0 .b8))).getD i none = some v := by
        simp [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, hlt, word_self]
      simp only [rst, this]
  far h hs hf := rl_far h hs hf
  low {m a v} h hv := by
    unfold rl rload at hv ⊢
    have h8 : ownPlace P c a .b8 = some true := h
    have h4 : ownPlace P c a .b4 = some true := by
      unfold ownPlace at h8 ⊢
      simp only [show MemWidth.b8.bytes.toNat = 8 from rfl, show MemWidth.b4.bytes.toNat = 4 from rfl] at h8 ⊢
      split at h8
      · rename_i h1
        split at h8
        · rename_i h2
          rw [ite_eq_left h1, ite_eq_left ⟨by omega, h2.2.imp id fun h => ⟨h.1, by omega⟩⟩]
        · cases h8
      · cases h8
    rw [h8] at hv
    rw [h4]
    replace hv : (ownRead m.1 a.toNat 8).map leWord = some v := hv
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨l1, l2⟩ := ownRead_spec 8 _ _ hl
    obtain ⟨l', h1, h2, h3⟩ := ownRead_of 4 a.toNat (fun i => l.getD i 0) fun i hi => l2 i (by omega)
    show (ownRead m.1 a.toNat 4).map leWord = _
    rw [h1, Option.map_some]
    refine congrArg some ((leWord_is (by decide) h2).eq fun i hi => ?_)
    rw [byteOf_and _ _ hi, leWord_is (Nat.le_refl 8) l1 i hi, ite_eq_left hi]
    have hm : byteOf 0xFFFFFFFF i = if i < 4 then 0xFF else 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm]
    split
    · rename_i hi4
      show l.getD i 0 &&& 255 = l'.getD i 0
      rw [h3 i hi4]
      apply UInt8.toBitVec_inj.mp
      rw [UInt8.toBitVec_and]
      exact BitVec.and_allOnes
    · simp
  room_le h hd := by omega
  room_push h := by simp only [Array.size_push]; omega
  refl := fun _ _ => rfl
  trans h1 h2 := h1.trans h2
  aluI hf hv := .one (by rw [rstep_of hf]; simp only [rexec, rst_reg, hv, Option.map_some, rst_set]; rfl)
  aluR hf hv := .one (by rw [rstep_of hf]; simp only [rexec, rst_reg, hv, Option.map_some, rst_set]; rfl)
  trap hf ho hz := by
    rw [rstep_of hf]
    simp only [rexec, rst_reg, hz]
    rcases ho with rfl | rfl <;> simp [evalAlu64]
  lddw hf := .one (by rw [rstep_of hf]; simp only [rexec, rst_set]; rfl)
  ldx {s pc R m w d r off v} hf hv := .one (by
    rw [rstep_of hf]
    have : rload P c iv (rst s pc R m) (R.get r.toNat + offU off) w = some v := hv
    simp only [rexec, rst_reg, this, Option.map_some, rst_set]; rfl)
  stx {s pc R m d r off m'} hf hv := .one (by
    rw [rstep_of hf]
    have hv : rs P c m (R.get d.toNat + offU off) (R.get r.toNat) = some m' := hv
    simp only [rexec, rst_reg]
    rw [rstore_rst, hv]
    rfl)
  ja hf := .one (by rw [rstep_of hf]; rfl)
  jccI {s pc R m k d off imm} hf hs := .one (by
    rw [rstep_of hf]
    have hs' : evalJcc64 k (R.get d.toNat) (sext32To64 imm) = true → skipsDivision P.p pc k d off imm = false := by
      intro h; have := hs h; unfold skips at this; rw [hf.2] at this; exact this
    simp only [rexec, rst_reg]
    rw [ite_eq_right (by rintro ⟨h1, h2⟩; have := hs' h1; exact absurd (h2.symm.trans this) (by decide))]
    rfl)
  jccR hf := .one (by rw [rstep_of hf]; simp only [rexec, rst_reg]; rfl)
  call {s pc R m f n pc1 R1 m1} hf h1 h2 hr hx hgo := by
    have e1 : rstep P c iv (rst s pc R m) = some (.inl (rst (s.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩) f (R.set 10 (R.get 10 + bump P.p)) m)) := by
      rw [rstep_of hf]
      have h2 : P.p.insns[f]!.isNone = false := by cases h : P.p.insns[f]! <;> simp_all
      simp only [rexec]
      rw [ite_eq_right (by simp only [h2, Bool.false_eq_true, false_or, not_or]; exact ⟨by omega, by show ¬ s.size ≥ 23; omega⟩)]
      unfold rst
      simp only [← Regs.arr_set]
      rfl
    have e2 : rstep P c iv (rst (s.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩) pc1 R1 m1) = some (.inl (rst s (pc + 1) (back R1 R) m1)) := by
      rw [rstep_of hx]
      simp only [rexec]
      rw [ite_eq_left (by show 0 < (s.push _).size; simp)]
      unfold rst
      simp only [Array.back!_push, Array.pop_push]
      rfl
    have := (RGo.one e1).trans (hgo.trans (.one e2))
    rwa [show 1 + (n + 1) = n + 2 by omega] at this

/-! ## The whole re-run -/

/-- Where a call of `u128_div_rem` stands: its frame of 4,096 bytes and `d` more above it are its own, and it is given `ret`, below them, to store the four
words of its result, which are the call's recorded outputs. -/
structure Site (P : Prog) (c : CallSpec) (d : Nat) (ret : UInt64) : Prop where
  top : c.r10.toNat = c.ownLo.toNat + 4096
  span : 4096 + d * (bump P.p).toNat ≤ 65536
  high : c.r10.toNat + d * (bump P.p).toNat ≤ 0x300000000
  low : 0x200000000 ≤ ret.toNat
  below : ret.toNat + 32 ≤ c.ownLo.toNat
  gaps : P.p.cfg.enableStackFrameGaps = false ∨
    P.p.cfg.stackFrameSize = 4096 ∧ (bump P.p).toNat = 8192 ∧ (c.ownLo.toNat - 0x200000000) % 8192 = 0
  size : c.outs.size = 4
  rets : c.rets = []
  cells : ∀ i, i < 4 → ∃ j, cellIdx c.outs (ret + UInt64.ofNat (8 * i)) .b8 = some j
  each : ∀ j, j < 4 → ∃ i, i < 4 ∧ cellIdx c.outs (ret + UInt64.ofNat (8 * i)) .b8 = some j

/-- What the callee is entered with. -/
def callRegs (c : CallSpec) (rv : Array UInt64) : Regs := ⟨0, rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0, 0, 0, 0, 0, c.r10⟩

theorem below_own {ret : UInt64} {d : Nat} (h : Site P c d ret) {o : Nat} (ho : o + 8 ≤ 32) : (ret + UInt64.ofNat o).toNat = ret.toNat + o ∧
    ownPlace P c (ret + UInt64.ofNat o) .b8 = some false := by
  have h1 := h.below
  have h2 := c.ownLo.toNat_lt
  have e : (ret + UInt64.ofNat o).toNat = ret.toNat + o := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega)]; omega
  refine ⟨e, ?_⟩
  unfold ownPlace
  rw [ite_eq_right]
  rintro ⟨h3, -⟩
  have := UInt64.le_iff_toNat_le.mp h3
  omega

theorem site_pre {ret : UInt64} {d : Nat} (h : Site P c d ret) (hd : d ≤ 23) {R : Regs} (h10 : R.get 10 = c.r10) (h1 : R.get 1 = ret) :
    Pre (rerun P c iv) d 32 #[] (R.get 10) (R.get 1) ({}, Array.replicate c.outs.size none) := by
  rw [h10, h1]
  have a1 := h.top
  have a2 := h.span
  have a3 := h.high
  have a4 := h.low
  have a5 := h.below
  refine ⟨by omega, by omega, fun i hi o ho => ?_, by show 0 + d ≤ 23; omega, .inl (by omega), fun o ho h8 => .inr ?_, .inr (.inl (by omega))⟩
  · have hm : i * (bump P.p).toNat ≤ d * (bump P.p).toNat := Nat.mul_le_mul_right _ hi
    have e1 : (c.r10 + UInt64.ofNat (i * (bump P.p).toNat)).toNat = c.r10.toNat + i * (bump P.p).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]; omega
    have e : (c.r10 + UInt64.ofNat (i * (bump P.p).toNat) - 4096 + UInt64.ofNat o).toNat = c.ownLo.toNat + i * (bump P.p).toNat + o := by
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; show 4096 ≤ _; omega), e1,
        UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega), show (4096 : UInt64).toNat = 4096 from rfl]
      omega
    show ownPlace P c _ .b8 = some true
    generalize c.r10 + UInt64.ofNat (i * (bump P.p).toNat) - 4096 + UInt64.ofNat o = x at e
    have hge : c.ownLo ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold ownPlace
    rw [ite_eq_left ⟨hge, UInt64.lt_iff_toNat_lt.mpr (by show x.toNat < 0x300000000; omega)⟩, ite_eq_left]
    rw [show MemWidth.b8.bytes.toNat = 8 from rfl, UInt64.toNat_sub_of_le _ _ hge]
    refine ⟨by omega, h.gaps.imp id fun ⟨g1, g2, g3⟩ => ?_⟩
    rw [g1, e]
    rw [g2] at hm ⊢
    omega
  · obtain ⟨e, hp⟩ := below_own h ho
    obtain ⟨j, hj⟩ := h.cells (o / 8) (by omega)
    rw [show 8 * (o / 8) = o by omega] at hj
    exact ⟨hp, UInt64.le_iff_toNat_le.mpr (by rw [e]; show 0x200000000 ≤ _; omega), by simp, j, hj⟩

/-- **The re-run of a division with a certificate ends**, with quotient and remainder, after exactly the instructions the certificate says.
Its `r0` is whatever the callee leaves there: the certificate of a function that returns through memory does not name it (`Post.inRegs` is
for the other kind). A tape keeps that value, so see `replay_divmod_tape` for what a host may put in its place. -/
theorem replay_divmod {s : Spec} (hc : CertIn (rerun P c iv) c.entry s) (hk : s.kind = .divmod) (hr : s.regs = false) (hb : s.bound ≤ replayLimit)
    (hd : s.depth ≤ 23) {rv : Array UInt64} (h : Site P c s.depth (rv.getD 0 0)) (hin : c.ins = #[]) (hz : nat2 (rv.getD 3 0) (rv.getD 4 0) ≠ 0) :
    ∃ r0 outs, replay P c rv iv = some (s.cost.steps (operands (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0)), r0, outs) ∧ outs.size = 4 ∧
      ∀ i j, i < 4 → cellIdx c.outs (rv.getD 0 0 + UInt64.ofNat (8 * i)) .b8 = some j →
        some (outs.getD j 0) = (Kind.divmod.words (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0))[i]? := by
  have hlen : s.len = 32 := by unfold Spec.len; rw [hr, hk]; rfl
  have harg : ∀ i, i < 4 → s.arg (callRegs c rv) i = rv.getD (i + 1) 0 := by
    intro i hi
    unfold Spec.arg
    rw [hr]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hw : s.words (callRegs c rv) = Kind.divmod.words (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0) := by
    unfold Spec.words; rw [hk, harg 0 (by decide), harg 1 (by decide), harg 2 (by decide), harg 3 (by decide)]
  have hs : s.steps (callRegs c rv) = s.cost.steps (operands (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0)) := by
    unfold Spec.steps; rw [harg 0 (by decide), harg 1 (by decide), harg 2 (by decide), harg 3 (by decide)]
  obtain ⟨n, pc, R, m, h1, h2, h3, h4, h5⟩ := hc #[] (callRegs c rv) ({}, Array.replicate c.outs.size none)
    (by rw [hlen]; exact site_pre h hd rfl rfl) (by intro _; rw [harg 2 (by decide), harg 3 (by decide)]; exact hz)
  rw [hs] at h1
  rw [hw] at h5
  have hcell : ∀ i j, i < 4 → cellIdx c.outs (rv.getD 0 0 + UInt64.ofNat (8 * i)) .b8 = some j →
      m.2.getD j none = (Kind.divmod.words (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0))[i]? := by
    intro i j hi hj
    obtain ⟨x, hx⟩ : ∃ x, (Kind.divmod.words (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0))[i]? = some x := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hl : rl P c iv m .b8 (rv.getD 0 0 + UInt64.ofNat (8 * i)) = some x := h5.inMem hr i x hx
    obtain ⟨e, hp⟩ := below_own h (o := 8 * i) (by omega)
    unfold rl rload at hl
    rw [hp] at hl
    have hlo := h.low
    simp only [hj, hin] at hl
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (by rw [e]; show 0x200000000 ≤ _; omega))] at hl
    rw [hx]
    cases hm : m.2.getD j none with
    | none => simp [rst, hm, cellIdx] at hl
    | some y => simp only [rst, hm] at hl; exact hl
  have hsome : ∀ j, j < 4 → ∃ x, m.2.getD j none = some x := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := h.each j hj
    rw [hcell i j hi hij]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hsz : m.2.size = 4 := by
    obtain ⟨e, hp⟩ := below_own h (o := 0) (by omega)
    have h0 := (site_pre (iv := iv) (R := callRegs c rv) h hd rfl rfl).out 0 (by decide) (by decide)
    have hin' : InOwn P c (rv.getD 0 0 + UInt64.ofNat 0) ∨ InOut P c m (rv.getD 0 0 + UInt64.ofNat 0) := h5.frame.ok _ h0
    rcases hin' with hin' | ⟨-, -, hsz, -⟩
    · rw [show ownPlace P c _ .b8 = some true from hin'] at hp; cases hp
    · rw [hsz, h.size]
  have hall : m.2.all Option.isSome = true := by
    rw [Array.all_eq_true]
    intro j hj
    obtain ⟨x, hx⟩ := hsome j (by omega)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj] at hx
    simp only [Option.getD_some] at hx
    rw [hx]; rfl
  have hend : rstep P c iv (rst #[] pc R m) = some (.inr (rst #[] pc R m)) := by
    rw [rstep_of h4]
    simp only [rexec]
    rw [ite_eq_right (by simp [rst])]
    exact ite_eq_left hall
  refine ⟨R.r0, m.2.map fun v => v.getD 0, ?_, by simp [hsz], fun i j hi hj => ?_⟩
  · unfold replay
    have hgo := h3 (replayLimit - n) 0
    rw [show replayLimit - n + n = replayLimit by omega] at hgo
    have e0 : RSt.mk c.entry #[0, rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0, 0, 0, 0, 0, c.r10] #[] {} (Array.replicate c.outs.size none) =
        rst #[] c.entry (callRegs c rv) ({}, Array.replicate c.outs.size none) := rfl
    rw [e0, hgo, show replayLimit - n = (replayLimit - n - 1) + 1 by omega, rrun, hend]
    simp only [Option.map_some, Nat.zero_add, h1, h.rets, List.map_nil]
    simp only [Array.append_empty]
    rfl
  · rw [← hcell i j hi hj]
    obtain ⟨x, hx⟩ := hsome j (by have := (cellIdx_spec hj).1; rw [h.size] at this; exact this)
    rw [hx]
    have hj4 : j < m.2.size := by have := (cellIdx_spec hj).1; rw [h.size] at this; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj4] at hx
    simp only [Option.getD_some] at hx
    simp [Array.getD_eq_getD_getElem?, hj4, hx]

/-! ## The call in its tape: `r0` that nobody reads -/

/-- The values an operation of the tape `t` reads. A call reads its registers and the words it is given. -/
def reads (t : FissionTape) : FissionOp → List Nat
  | .bin _ a b => [a, b]
  | .storex _ a b _ => [a, b]
  | .range a b c => [a, b, c]
  | .un _ a => [a]
  | .acca a => [a]
  | .accb a => [a]
  | .guard a _ => [a]
  | .store _ a _ => [a]
  | .out a _ => [a]
  | .roload _ a _ => [a]
  | .loadx _ _ a => [a]
  | .call i => match t.calls[i]? with
    | some c => c.regs.toList ++ c.ins.toList.map (·.2.2)
    | none => []
  | .nop => []
  | .load .. => []
  | .callout .. => []
  | .accz => []
  | .acceq => []

/-- No operation of `l` reads value `j`. -/
def Unread (t : FissionTape) (j : Nat) (l : List FissionOp) : Bool := l.all fun o => (reads t o).all (· != j)

theorem reads_call {t : FissionTape} {i : Nat} {c : CallSpec} (h : t.calls[i]? = some c) :
    reads t (.call i) = c.regs.toList ++ c.ins.toList.map (·.2.2) := by
  simp only [reads, h]

/-- Two states of a tape that differ at most in value `j`. -/
structure Alike (j : Nat) (s s' : TSt) : Prop where
  size : s.vals.size = s'.vals.size
  v : ∀ a, a ≠ j → s.v a = s'.v a
  acca : s.acca = s'.acca
  accb : s.accb = s'.accb
  outs : s.outs = s'.outs
  steps : s.steps = s'.steps
  stores : s.stores = s'.stores
  units : s.units = s'.units

theorem Alike.push {j : Nat} {s s' : TSt} (h : Alike j s s') (x : UInt64) : Alike j (s.push x) (s'.push x) where
  size := by show (s.vals.push x).size = (s'.vals.push x).size; rw [Array.size_push, Array.size_push, h.size]
  v := fun a ha => by
    have e := h.v a ha
    unfold TSt.v at e
    show (s.vals.push x).getD a 0 = (s'.vals.push x).getD a 0
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at e
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_push, h.size]
    split
    · rfl
    · exact e
  acca := h.acca
  accb := h.accb
  outs := h.outs
  steps := h.steps
  stores := h.stores
  units := h.units

/-- Both end, alike, or neither does. -/
def AlikeO (j : Nat) : Option TSt → Option TSt → Prop
  | some u, some u' => Alike j u u'
  | none, none => True
  | _, _ => False

theorem alikeO_ite {j : Nat} {p : Prop} [Decidable p] {u u' : TSt} (h : Alike j u u') :
    AlikeO j (if p then some u else none) (if p then some u' else none) := by
  split
  · exact h
  · exact True.intro

/-- **One operation that does not read value `j` keeps two states alike.** -/
theorem tstep_alike {Ps : Array Prog} {t : FissionTape} {M : Mem} {j : Nat} {s s' : TSt} (h : Alike j s s') (o : FissionOp)
    (hr : ∀ a ∈ reads t o, a ≠ j) : AlikeO j (tstep Ps t M s o) (tstep Ps t M s' o) := by
  have hv : ∀ a ∈ reads t o, s.v a = s'.v a := fun a ha => h.v a (hr a ha)
  cases o with
  | nop => exact h.push 0
  | load w a => exact h.push _
  | bin op a b =>
    show Alike j (s.push (op.eval (s.v a) (s.v b))) (s'.push (op.eval (s'.v a) (s'.v b)))
    rw [hv a (.head _), hv b (.tail _ (.head _))]
    exact h.push _
  | un op a =>
    show Alike j (s.push (op.eval (s.v a))) (s'.push (op.eval (s'.v a)))
    rw [hv a (.head _)]
    exact h.push _
  | call i =>
    simp only [tstep]
    cases hc : t.calls[i]? with
    | none => exact True.intro
    | some c =>
      have hrd := reads_call hc
      have e1 : c.regs.map s.v = c.regs.map s'.v :=
        Array.ext' (by
          rw [Array.toList_map, Array.toList_map]
          exact List.map_congr_left fun a ha => hv a (by rw [hrd]; exact List.mem_append_left _ ha))
      have e2 : (c.ins.map fun q => s.v q.2.2) = (c.ins.map fun q => s'.v q.2.2) :=
        Array.ext' (by
          rw [Array.toList_map, Array.toList_map]
          exact List.map_congr_left fun q hq => hv q.2.2 (by
            rw [hrd]; exact List.mem_append_right _ (List.mem_map_of_mem hq)))
      dsimp only
      rw [e1, e2]
      cases c.eval Ps (c.regs.map s'.v) (c.ins.map fun q => s'.v q.2.2) with
      | none => exact True.intro
      | some r =>
        exact ⟨(h.push r.2.1).size, (h.push r.2.1).v, h.acca, h.accb, rfl, rfl, h.stores, h.units⟩
  | callout k i =>
    show Alike j (s.push (if k < (t.calls.getD i default).nres then s.outs.getD k 0 else s.steps.toUInt64))
      (s'.push (if k < (t.calls.getD i default).nres then s'.outs.getD k 0 else s'.steps.toUInt64))
    rw [h.outs, h.steps]
    exact h.push _
  | accz => exact ⟨(h.push 0).size, (h.push 0).v, rfl, rfl, h.outs, h.steps, h.stores, h.units⟩
  | acca a =>
    exact ⟨(h.push 0).size, (h.push 0).v,
      by show (s.acca + (s.v a).toNat) % 2 ^ 128 = (s'.acca + (s'.v a).toNat) % 2 ^ 128; rw [h.acca, hv a (.head _)],
      h.accb, h.outs, h.steps, h.stores, h.units⟩
  | accb a =>
    exact ⟨(h.push 0).size, (h.push 0).v, h.acca,
      by show (s.accb + (s.v a).toNat) % 2 ^ 128 = (s'.accb + (s'.v a).toNat) % 2 ^ 128; rw [h.accb, hv a (.head _)],
      h.outs, h.steps, h.stores, h.units⟩
  | acceq =>
    show Alike j (s.push (bit (s.acca == s.accb))) (s'.push (bit (s'.acca == s'.accb)))
    rw [h.acca, h.accb]
    exact h.push _
  | guard a pol =>
    simp only [tstep]
    rw [hv a (.head _)]
    exact alikeO_ite (h.push 0)
  | store w a at' =>
    exact ⟨(h.push 0).size, (h.push 0).v, h.acca, h.accb, h.outs, h.steps,
      by show (at', w, s.v a) :: s.stores = (at', w, s'.v a) :: s'.stores; rw [h.stores, hv a (.head _)], h.units⟩
  | out a slot =>
    exact ⟨(h.push 0).size, (h.push 0).v, h.acca, h.accb, h.outs, h.steps, h.stores,
      by show (if slot = 0 then s.v a else s.units) = (if slot = 0 then s'.v a else s'.units); rw [h.units, hv a (.head _)]⟩
  | roload w a p =>
    simp only [tstep]
    rw [hv a (.head _)]
    cases Ps[t.ros.getD p 0]? with
    | none => exact True.intro
    | some P =>
      dsimp only
      exact alikeO_ite (h.push _)
  | range a b c =>
    simp only [tstep]
    rw [hv a (.head _), hv b (.tail _ (.head _)), hv c (.tail _ (.tail _ (.head _)))]
    exact alikeO_ite (h.push _)
  | loadx w at' b =>
    show Alike j (s.push (readM M (atx at' (s.v b)) w)) (s'.push (readM M (atx at' (s'.v b)) w))
    rw [hv b (.head _)]
    exact h.push _
  | storex w a b at' =>
    exact ⟨(h.push 0).size, (h.push 0).v, h.acca, h.accb, h.outs, h.steps,
      by show (atx at' (s.v b), w, s.v a) :: s.stores = (atx at' (s'.v b), w, s'.v a) :: s'.stores
         rw [h.stores, hv a (.head _), hv b (.tail _ (.head _))], h.units⟩

/-- **Operations that do not read value `j` keep two states alike.** -/
theorem trun_alike {Ps : Array Prog} {t : FissionTape} {M : Mem} {j : Nat} :
    ∀ (l : List FissionOp) {s s' : TSt}, Alike j s s' → Unread t j l = true → AlikeO j (trun Ps t M l s) (trun Ps t M l s')
  | [], _, _, h, _ => h
  | o :: l, s, s', h, hu => by
    have hu' : ((reads t o).all fun x => x != j) = true ∧ (l.all fun o => (reads t o).all (· != j)) = true := by
      unfold Unread at hu
      rwa [List.all_cons, Bool.and_eq_true] at hu
    have h1 := tstep_alike (Ps := Ps) (M := M) h o fun a ha => bne_iff_ne.mp (List.all_eq_true.mp hu'.1 a ha)
    show AlikeO j ((tstep Ps t M s o).bind (trun Ps t M l)) ((tstep Ps t M s' o).bind (trun Ps t M l))
    cases e1 : tstep Ps t M s o with
    | none =>
      cases e2 : tstep Ps t M s' o with
      | none => exact True.intro
      | some u' => rw [e1, e2] at h1; exact False.elim h1
    | some u =>
      cases e2 : tstep Ps t M s' o with
      | none => rw [e1, e2] at h1; exact False.elim h1
      | some u' => rw [e1, e2] at h1; exact trun_alike l h1 hu'.2

/-- States that are alike leave the same memory and the same units. -/
theorem AlikeO.result {M : Mem} {j : Nat} : ∀ {a b : Option TSt}, AlikeO j a b →
    a.map (fun u => (applyStores M u.stores, u.units)) = b.map (fun u => (applyStores M u.stores, u.units))
  | none, none, _ => rfl
  | some u, some u', h => by
    have h' : Alike j u u' := h
    show some (applyStores M u.stores, u.units) = some (applyStores M u'.stores, u'.units)
    rw [h'.stores, h'.units]
  | none, some _, h => False.elim h
  | some _, none, h => False.elim h

theorem trun_append {Ps : Array Prog} {t : FissionTape} {M : Mem} :
    ∀ (l l' : List FissionOp) (s : TSt), trun Ps t M (l ++ l') s = (trun Ps t M l s).bind (trun Ps t M l')
  | [], _, _ => rfl
  | o :: l, l', s => by
    show (tstep Ps t M s o).bind (trun Ps t M (l ++ l')) = ((tstep Ps t M s o).bind (trun Ps t M l)).bind (trun Ps t M l')
    cases tstep Ps t M s o with
    | none => rfl
    | some u => exact trun_append l l' u

/-- Every operation defines one value. -/
theorem tstep_size {Ps : Array Prog} {t : FissionTape} {M : Mem} {s u : TSt} {o : FissionOp} (h : tstep Ps t M s o = some u) :
    u.vals.size = s.vals.size + 1 := by
  cases o <;> simp only [tstep] at h <;> (repeat' split at h) <;> first
    | (cases h; exact Array.size_push ..)
    | cases h

theorem trun_size {Ps : Array Prog} {t : FissionTape} {M : Mem} :
    ∀ (l : List FissionOp) {s u : TSt}, trun Ps t M l s = some u → u.vals.size = s.vals.size + l.length
  | [], _, _, h => by cases h; rfl
  | o :: l, s, u, h => by
    have h' : (tstep Ps t M s o).bind (trun Ps t M l) = some u := h
    cases e : tstep Ps t M s o with
    | none => rw [e] at h'; cases h'
    | some w =>
      rw [e] at h'
      rw [trun_size l h', tstep_size e, List.length_cons]
      omega

/-- **A certified division in its tape, with any `r0`.** The tape `t` calls a certified division after the operations `pre`, and no operation
after the call reads the call's own value, which is the callee's `r0` (`Unread`; the value has the number `t.consts.size + pre.length`). Then
the tape means what it means with the call replaced by its three results: quotient and remainder in the four cells (`outs`), the
certificate's count of instructions, and any `x` in place of `r0`. So a host that divides natively does not have to know what the callee
leaves in `r0`. -/
theorem replay_divmod_tape {Ps : Array Prog} {t : FissionTape} {M : Mem} {pre post : List FissionOp} {i : Nat} {c : CallSpec} {P : Prog}
    {s : Spec} {s0 : TSt} (hops : t.ops.toList = pre ++ FissionOp.call i :: post) (hci : t.calls[i]? = some c) (hder : c.derive = none)
    (hP : Ps[c.prog]? = some P) (hpre : trun Ps t M pre { vals := t.consts } = some s0)
    (hc : CertIn (rerun P c #[]) c.entry s) (hk : s.kind = .divmod) (hr : s.regs = false) (hb : s.bound ≤ replayLimit) (hd : s.depth ≤ 23)
    (h : Site P c s.depth ((c.regs.map s0.v).getD 0 0)) (hin : c.ins = #[])
    (hz : nat2 ((c.regs.map s0.v).getD 3 0) ((c.regs.map s0.v).getD 4 0) ≠ 0)
    (hun : Unread t (t.consts.size + pre.length) post = true)
    {outs : Array UInt64} (hsz : outs.size = 4)
    (hcells : ∀ i j, i < 4 → cellIdx c.outs ((c.regs.map s0.v).getD 0 0 + UInt64.ofNat (8 * i)) .b8 = some j →
      some (outs.getD j 0) = (Kind.divmod.words ((c.regs.map s0.v).getD 1 0) ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0)
        ((c.regs.map s0.v).getD 4 0))[i]?)
    (x : UInt64) :
    evalTape Ps t M =
      (trun Ps t M post { s0.push x with
          outs := outs
          steps := s.cost.steps (operands ((c.regs.map s0.v).getD 1 0) ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0)
            ((c.regs.map s0.v).getD 4 0)) }).map
        fun u => (applyStores M u.stores, u.units) := by
  obtain ⟨r0, outs0, h1, h2, h3⟩ := replay_divmod (iv := #[]) hc hk hr hb hd h hin hz
  have hout : outs0 = outs := Array.ext (h2.trans hsz.symm) fun j hj0 hj1 => by
    obtain ⟨i', hi', hij⟩ := h.each j (by omega)
    have e : outs0.getD j 0 = outs.getD j 0 := Option.some.inj ((h3 i' j hi' hij).trans (hcells i' j hi' hij).symm)
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj0, Array.getElem?_eq_getElem hj1] at e
    exact e
  subst hout
  have hiv : (c.ins.map fun q => s0.v q.2.2) = #[] := by rw [hin]; simp
  have he : c.eval Ps (c.regs.map s0.v) (c.ins.map fun q => s0.v q.2.2) = some (s.cost.steps (operands ((c.regs.map s0.v).getD 1 0)
      ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0) ((c.regs.map s0.v).getD 4 0)), r0, outs0) := by
    unfold CallSpec.eval
    rw [hder, hiv]
    show (Ps[c.prog]?).bind (fun P => replay P c (c.regs.map s0.v) #[]) = _
    rw [hP]
    exact h1
  have hstep : tstep Ps t M s0 (.call i) = some { s0.push r0 with
      outs := outs0
      steps := s.cost.steps (operands ((c.regs.map s0.v).getD 1 0) ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0)
        ((c.regs.map s0.v).getD 4 0)) } := by
    simp only [tstep, hci, he]
  have hsize : s0.vals.size = t.consts.size + pre.length := trun_size pre hpre
  unfold evalTape
  rw [hops, trun_append, hpre]
  show ((tstep Ps t M s0 (.call i)).bind (trun Ps t M post)).map _ = _
  rw [hstep]
  refine AlikeO.result (trun_alike post ⟨?_, fun a ha => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ hun)
  · show (s0.vals.push r0).size = (s0.vals.push x).size
    rw [Array.size_push, Array.size_push]
  · show (s0.vals.push r0).getD a 0 = (s0.vals.push x).getD a 0
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_push,
      ite_eq_right (hsize ▸ ha), ite_eq_right (hsize ▸ ha)]

#trjitt_verify_axioms replay_divmod
#trjitt_verify_axioms tstep_alike
#trjitt_verify_axioms trun_alike
#trjitt_verify_axioms replay_divmod_tape

end Trjitt.Decompile.Udiv128
