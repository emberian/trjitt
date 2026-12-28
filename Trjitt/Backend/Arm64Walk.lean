import Trjitt.Backend.Arm64OpSimDiv
import Trjitt.Backend.Arm64Lookup
import Trjitt.Backend.Arm64SpillKit

/-!
# Straight ARM64 code that also stores

`Walk` follows the host through emitted words that write registers and memory: where it stands, the
registers it has written so far, and the memory as an explicit term. `read_apart` and `read_same`
read that term.
-/

namespace Trjitt.Backend.Arm64Walk
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu)

/-! ## Memory terms -/

theorem add_nat {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := Arm64HostOracle.add_toNat h

/-- A read away from a write sees through it. -/
theorem read_apart {m : Memory} {a b : BitVec 64} {k n : Nat} {v : BitVec (n * 8)}
    (ha : a.toNat + k ≤ 2 ^ 64) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + k ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    Memory.read_bytes k a (Memory.write_bytes n b v m) = Memory.read_bytes k a m := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hk : k ≤ 2 ^ 64 := by omega
  rw [Memory.getLsbD_read_bytes hk, Memory.getLsbD_read_bytes hk]
  simp only [hbit, decide_true, Bool.true_and]
  have hby : bit / 8 < k := Nat.div_lt_of_lt_mul (by omega)
  have hix : (a + BitVec.ofNat 64 (bit / 8)).toNat = a.toNat + bit / 8 := add_nat (by omega)
  rw [Memory.write_bytes_eq hb]
  generalize a + BitVec.ofNat 64 (bit / 8) = x at hix ⊢
  by_cases hlt : x < b
  · simp only [hlt, ↓reduceIte]
  · have : x.toNat ≥ b.toNat + n := by rw [BitVec.lt_def] at hlt; omega
    simp only [hlt, ge_iff_le, this, ↓reduceIte]

/-- A read of exactly what was written. -/
theorem read_same {m : Memory} {b : BitVec 64} {n : Nat} {v : BitVec (n * 8)} (hb : b.toNat + n ≤ 2 ^ 64)
    (hn : 0 < n) : Memory.read_bytes n b (Memory.write_bytes n b v m) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hk : n ≤ 2 ^ 64 := by omega
  rw [Memory.getLsbD_read_bytes hk]
  simp only [hbit, decide_true, Bool.true_and]
  have hby : bit / 8 < n := Nat.div_lt_of_lt_mul (by omega)
  have hix : (b + BitVec.ofNat 64 (bit / 8)).toNat = b.toNat + bit / 8 := add_nat (by omega)
  rw [Memory.write_bytes_eq hb]
  have h1 : ¬ (b + BitVec.ofNat 64 (bit / 8) < b) := by rw [BitVec.lt_def]; omega
  have h2 : ¬ ((b + BitVec.ofNat 64 (bit / 8)).toNat ≥ b.toNat + n) := by omega
  have h3 : (b + BitVec.ofNat 64 (bit / 8) - b).toNat = bit / 8 := by
    rw [BitVec.add_sub_cancel_left (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [h1, h2, ↓reduceIte, h3, BitVec.extractLsByte, BitVec.getLsbD_extractLsb',
    show bit % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega

theorem read_state (n : Nat) (a : BitVec 64) (s : ArmState) :
    read_mem_bytes n a s = Memory.read_bytes n a s.mem :=
  Memory.State.read_mem_bytes_eq_mem_read_bytes s

/-! ## Walks -/

/-- The host went from `s` to `t`, at the end of `b`, word `i`; it wrote only registers in `m`, and
    memory is now `M`. -/
structure Walk (base : BitVec 64) (img : ByteArray) (s : ArmState) (m : UInt32) (M : Memory)
    (b : CodeBuf) (i : Nat) (t : ArmState) : Prop where
  run : ∃ k, StepN arm64HostMachine k s t
  here : Here base img b i t
  gpr : ∀ rn, Spares m rn → r (.GPR rn) t = r (.GPR rn) s
  mem : t.mem = M

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s t : ArmState}
  {m : UInt32} {M : Memory}

local notation "img" => applyArm64Fixups cb offs

theorem Walk.start (h : Here base img b i s) : Walk base img s 0 s.mem b i s :=
  ⟨⟨0, .zero s⟩, h, fun _ _ => rfl, rfl⟩

theorem spares_left {m₁ m₂ : UInt32} {reg : BitVec 5} (h : Spares (m₁ ||| m₂) reg) :
    Spares m₁ reg ∧ Spares m₂ reg := by
  unfold Spares at h ⊢
  rw [u32_and_eq_zero_iff] at h
  rw [u32_and_eq_zero_iff, u32_and_eq_zero_iff]
  rw [UInt32.toBitVec_or] at h
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k _ <;>
    have a := congrArg (fun x => x.getLsbD k) h <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at a ⊢ <;>
    cases h1 : m₁.toBitVec.getLsbD k <;> cases h2 : m₂.toBitVec.getLsbD k <;>
    cases h3 : (regBit reg.toNat).toBitVec.getLsbD k <;> simp [h1, h2, h3] at a ⊢

/-- Continue with a run that writes no memory. -/
theorem Walk.pure {m' : UInt32} {b' : CodeBuf} {j : Nat} {u : ArmState} (w : Walk base img s m M b i t)
    (h : HostRun base img m' t b' j u) : Walk base img s (m ||| m') M b' j u := by
  obtain ⟨k, hk⟩ := w.run
  obtain ⟨k', hk'⟩ := h.run
  exact ⟨⟨k + k', hk.trans hk'⟩, h.here, fun rn hs =>
    (h.frame.gpr rn (spares_left hs).2).trans (w.gpr rn (spares_left hs).1), h.frame.mem_eq_of_pure.trans w.mem⟩

/-- One word that writes a register. -/
theorem Walk.word (w : Walk base img s m M b i t) {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64}
    (spec : WordSpec op rd f) (ext : CodeBufExtends (b.emitArm64Word op) cb) :
    ∃ u, Walk base img s (m ||| regBit rd.toNat) M (b.emitArm64Word op) (i + 1) u ∧
      r (.GPR rd) u = f t ∧ ∀ rn, rn ≠ rd → r (.GPR rn) u = r (.GPR rn) t := by
  obtain ⟨u, hr, hv⟩ := run_word spec w.here ext
  exact ⟨u, w.pure hr, hv, fun rn hn => hr.frame.gpr rn (spares_regBit (Ne.symm hn))⟩

/-- One word that stores. -/
theorem Walk.store (w : Walk base img s m M b i t) {op : BitVec 32} {a : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (h : ∃ u, Arm64SlowMem.Wrote base i t a n v u) :
    ∃ u, Walk base img s m (Memory.write_bytes n a v M) (b.emitArm64Word op) (i + 1) u ∧
      ∀ rn, r (.GPR rn) u = r (.GPR rn) t := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, hk⟩ := w.run
  refine ⟨u, ⟨⟨k + 1, hk.trans (.succ hu.step (.zero _))⟩, ⟨hu.err, w.here.wf.emitArm64Word _,
    by rw [emitArm64Word_size, w.here.pos]; omega, loadedArm64_of_program_eq w.here.at'.1 hu.program, hu.pc⟩,
    fun rn hs => (hu.gpr rn).trans (w.gpr rn hs), ?_⟩, hu.gpr⟩
  rw [hu.mem, Memory.write_mem_bytes_eq_mem_write_bytes, w.mem]

theorem Walk.str64 (w : Walk base img s m M b i t) {rt rn : BitVec 5} (imm : BitVec 12) (h1 : rt ≠ 31#5) (h2 : rn ≠ 31#5)
    (ext : CodeBufExtends (b.emitArm64Word (encodeStr64 rt rn imm)) cb) {a : BitVec 64} {v : BitVec 64}
    (ha : r (.GPR rn) t + (BitVec.zeroExtend 64 imm <<< 3) = a) (hv : r (.GPR rt) t = v) :
    ∃ u, Walk base img s m (Memory.write_bytes 8 a v M) (b.emitArm64Word (encodeStr64 rt rn imm)) (i + 1) u ∧
      ∀ rn, r (.GPR rn) u = r (.GPR rn) t := by
  subst ha hv
  exact w.store (Arm64SlowMem.str64 imm h1 h2 w.here.at'.2 w.here.err
    (fetch_emitted_word w.here.wf w.here.pos ext w.here.at'.1))

theorem Walk.str32 (w : Walk base img s m M b i t) {rt rn : BitVec 5} (imm : BitVec 12) (h1 : rt ≠ 31#5) (h2 : rn ≠ 31#5)
    (ext : CodeBufExtends (b.emitArm64Word (encodeStr32 rt rn imm)) cb) {a : BitVec 64} {v : BitVec 32}
    (ha : r (.GPR rn) t + (BitVec.zeroExtend 64 imm <<< 2) = a) (hv : BitVec.setWidth 32 (r (.GPR rt) t) = v) :
    ∃ u, Walk base img s m (Memory.write_bytes 4 a v M) (b.emitArm64Word (encodeStr32 rt rn imm)) (i + 1) u ∧
      ∀ rn, r (.GPR rn) u = r (.GPR rn) t := by
  subst ha hv
  exact w.store (Arm64SlowMem.str32 imm h1 h2 w.here.at'.2 w.here.err
    (fetch_emitted_word w.here.wf w.here.pos ext w.here.at'.1))

/-- A branch to a relocated target ends the walk there. -/
theorem Walk.jumps {m' : UInt32} {q : Nat} (w : Walk base img s m M b i t) (h : Jumps base img m' t q) :
    ∃ u, (∃ k, StepN arm64HostMachine k s u) ∧ AtWord base img q u ∧ r .ERR u = .None ∧
      (∀ rn, Spares (m ||| m') rn → r (.GPR rn) u = r (.GPR rn) s) ∧ u.mem = M := by
  obtain ⟨k, hk⟩ := w.run
  obtain ⟨k', u, hk', hf, ha⟩ := h
  exact ⟨u, ⟨k + k', hk.trans hk'⟩, ha, hf.err, fun rn hs =>
    (hf.gpr rn (spares_left hs).2).trans (w.gpr rn (spares_left hs).1), hf.mem_eq_of_pure.trans w.mem⟩

/-- `B` to a resolved target. -/
theorem run_b {tgt : UInt32} {j : Nat} (h : Here base img b i s) (ext : CodeBufExtends (emitBToTarget b tgt) cb)
    (L : Link cb offs tgt i 1 j 25) : Jumps base img 0 s j := by
  have hle := ext.bytesPrefix.1
  rw [emitBToTarget_size] at hle
  exact Jumps.of_step (f := fun _ => j) (emitBToTarget_spec defaultZoneMap base
    (L.site h (by omega) (Nat.le_refl _) (by omega)) ext) h.err h.at'

end

#trjitt_verify_axioms read_apart
#trjitt_verify_axioms read_same
#trjitt_verify_axioms Walk.pure
#trjitt_verify_axioms Walk.str64
#trjitt_verify_axioms Walk.jumps

end Trjitt.Backend.Arm64Walk
