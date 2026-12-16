import Trjitt.AxiomGate
import Trjitt.SbpfSem

/-!
# From relocated bytes to reference instruction fetches

The verifier's first pass can skip a slot only as the high half of an LDDW.
In that case its opcode is zero. This gives the converse direction to the
raw-decode agreement used for lifting, without replaying the entire verifier
in the kernel for each concrete slice.
-/

namespace Trjitt.Decompile
open Sbpf

def Fetch (p : VerifiedProgram) (pc : Nat) (i : Insn) : Prop :=
  pc < p.numSlots ∧ p.insns[pc]! = some i

private theorem lddw_high {v : Version} {t : ByteArray} {pc : Nat} {d : Reg} {x : UInt64}
    {perm : Bool} {w : RawWord}
    (h : decodeAtWithMode v t pc perm = .ok (.lddw d x))
    (hw : readRawWord t (pc + 1) = some w) : w.opc = 0 := by
  unfold decodeAtWithMode at h
  cases hr : readRawWord t pc with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some r =>
    simp only [hr, hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he : r.opc = 0x18
    · apply Decidable.byContradiction
      intro hn
      simp [he, hn] at h
      split at h <;> cases h
    · split at h
      repeat' first | contradiction | cases h | split at h

private theorem pass1_fetch {v : Version} {t : ByteArray} {n q : Nat} {w : RawWord}
    {i : Insn} {perm : Bool} (hlt : q < n) (hw : readRawWord t q = some w) (hn : w.opc ≠ 0)
    (hd : decodeAtWithMode v t q perm = .ok i) (pc : Nat) (a out : Array (Option Insn))
    (sz : a.size = n) (prev : q < pc → a[q]! = some i)
    (h : verifyDecodeLoopWithMode v t n pc a perm = .ok out) : out[q]! = some i := by
  rw [verifyDecodeLoopWithMode] at h
  split at h
  · rename_i hpc
    split at h
    · cases h
    rename_i j hj
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    have pos := j.slots_pos
    refine pass1_fetch hlt hw hn hd (pc + j.slots) _ out
      (by rw [array_set_bang_size]; exact sz) ?_ h
    intro hq
    by_cases he : q = pc
    · subst q
      rw [hd] at hj
      cases hj
      exact getElem_bang_set_bang_self _ _ _ (by omega)
    rw [getElem_bang_set_bang_ne _ _ _ _ (Ne.symm he)]
    apply prev
    by_cases hs : j.slots = 1
    · omega
    have hex : ∃ r x, j = .lddw r x := by
      cases j <;> simp [Insn.slots] at hs ⊢
    obtain ⟨r, x, rfl⟩ := hex
    simp only [Insn.slots] at hq
    by_cases hbefore : q < pc
    · exact hbefore
    have : q = pc + 1 := by omega
    subst q
    exact False.elim (hn (lddw_high hj hw))
  · cases h
    exact prev (by omega)
termination_by n - pc
decreasing_by omega

/-- Interface shared by both modes of the bytecode verifier. -/
structure Decoded (p : VerifiedProgram) (v : Version) (text : ByteArray) (perm : Bool) : Prop where
  version : p.version = v
  fetch : ∀ {pc w i}, readRawWord text pc = some w → w.opc ≠ 0 →
    decodeAtWithMode v text pc perm = .ok i → Fetch p pc i

private theorem read_lt {t : ByteArray} {pc : Nat} {w : RawWord}
    (h : readRawWord t pc = some w) : pc < t.size / 8 := by
  dsimp only [readRawWord] at h
  split at h
  · omega
  · cases h

theorem decoded_strict {v : Version} {t : ByteArray} {e : Nat} {p : VerifiedProgram}
    (h : verifyProgram v t e = .ok p) :
    Decoded p v t false ∧ p.entryPc = e ∧ p.cfg = AgaveConfig.forVersion v := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hd : verifyDecodeLoop v t (t.size / 8) 0 (Array.replicate (t.size / 8) none) with
  | error _ => rw [hd] at h; cases h
  | ok insns =>
    rw [hd] at h
    dsimp only at h
    split at h; · cases h
    cases hm : verifyMarkLeadersLoop (t.size / 8) insns (t.size / 8) 0
        (((Array.replicate (t.size / 8) false).set! 0 true).set! e true) with
    | error _ => rw [hm] at h; cases h
    | ok leaders =>
      rw [hm] at h
      cases h
      refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
      intro pc w i hw hn hi
      exact ⟨read_lt hw, pass1_fetch (read_lt hw) hw hn hi 0 _ _ (by simp) (by omega) hd⟩

theorem decoded_config {v : Version} {t : ByteArray} {e : Nat} {p : VerifiedProgram}
    (cfg : AgaveConfig) (h : verifyProgramWithConfig v t e cfg = .ok p) :
    Decoded p v t v.staticSyscalls ∧ p.entryPc = e ∧ p.cfg = cfg := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hd : verifyDecodeLoopWithMode v t (t.size / 8) 0 (Array.replicate (t.size / 8) none) v.staticSyscalls with
  | error _ => rw [hd] at h; cases h
  | ok insns =>
    rw [hd] at h
    dsimp only at h
    cases hm : verifyMarkLeadersLoopWithMode (t.size / 8) insns v.staticSyscalls (t.size / 8) 0
        (((Array.replicate (t.size / 8) false).set! 0 true).set! e true) with
    | error _ => rw [hm] at h; cases h
    | ok leaders =>
      rw [hm] at h
      cases h
      refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
      intro pc w i hw hn hi
      exact ⟨read_lt hw, pass1_fetch (read_lt hw) hw hn hi 0 _ _ (by simp) (by omega) hd⟩

#trjitt_verify_axioms decoded_strict
#trjitt_verify_axioms decoded_config
end Trjitt.Decompile
