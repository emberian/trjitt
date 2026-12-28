import Trjitt.Backend.Arm64ColdInsn

/-!
# Every instruction word of the ARM64 cold stepper

Byte order, loads and stores, and `insn_step`: a decoded word is one step of the guest.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (upd RefAt WordAt TokAt rhsOf regOf regOf_upd RegsIn aluEval AluFields tag64 tag32 endTag ldxTag stTag zero16 fields_alu64Imm fields_alu64Reg fields_alu32Imm
  fields_alu32Reg fields_lddw fields_endian fields_ldx fields_stx fields_stImm coldAddr)
open Trjitt.Backend.Arm64OpSimAlu (zext32_sext)
open Trjitt.Backend.Arm64ByteOrder (rev16_low rev32_eq rev64_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-- **Byte order.** -/
theorem endian_word (C : CoreAt base img T n P) (g0 : Ground env sp fb) {d : UInt8} {kd : EndianKind} {q : Nat} {f : Fields} (hf : f = ⟨endTag kd, d, 0, 0, 0⟩) (hd : d.toNat < 11)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (Cold ver env sp fb lr dep E base img HL m (upd R d.toNat (evalEndian kd (R d.toNat))) (pc + 1) md rf cu rd (T (lid n 27))) := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, -⟩ := A
  subst hf
  have h10 : G 10#5 = (R d.toNat).toBitVec := D.x
  have fin : ∀ {is : List I} {kb : Nat} {u : ArmState}, On base img kb ⟨G, noF, t.mem⟩ u → LAt base img T n kb (ws is ++ [bTo (lid n 7)]) → pre is ⟨G, noF, t.mem⟩ →
      (exec is ⟨G, noF, t.mem⟩).M = t.mem → Same caseRegs G (exec is ⟨G, noF, t.mem⟩).G → (exec is ⟨G, noF, t.mem⟩).G 10#5 = (evalEndian kd (R d.toNat)).toBitVec →
      Go u (Cold ver env sp fb lr dep E base img HL m (upd R d.toNat (evalEndian kd (R d.toNat))) (pc + 1) md rf cu rd (T (lid n 27))) := by
    intro is kb u hu Cb hp hM hs hv
    refine Go.trans (straight is hu Cb hp) fun u2 hu2 => ?_
    rw [hM] at hu2
    exact store_end C.next g0 hu2 (L.same hs (by decide)) Hd hd ((hs _ (by decide)).trans D.dst) hv ((hs _ (by decide)).trans h1)
  have h14 : G 14#5 = byteR (endTag kd) := by rw [D.tag]; show byteR (endTag kd &&& coldOpcMask) = _; cases kd <;> decide
  cases kd
  case le16 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => fin (is := [uxthR 10#5 10#5]) hu Cb ⟨trivial, trivial⟩ rfl (by same) ?_
    show setWidth 64 (setWidth 16 (G 10#5)) = _; rw [h10]; unfold evalEndian; dsimp only; trjitt_bv_arith
  case le32 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => fin (is := [movW 10#5 10#5]) hu Cb ⟨trivial, trivial⟩ rfl (by same) ?_
    show setWidth 64 (setWidth 32 (G 10#5)) = _; rw [h10]; unfold evalEndian; dsimp only; trjitt_bv_arith
  case le64 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => Go.trans (hu.b Cb.1) fun u2 hu2 => ?_
    have := next_end C.next g0 (hu2.weak (z' := ⟨G, noF, u2.mem⟩) (fun _ => rfl) hu2.mem.symm (fun _ _ h => h)) L (Hd.congr g0 hu2.mem) h1
    rwa [show upd R d.toNat (evalEndian .le64 (R d.toNat)) = R from funext fun i => by unfold upd evalEndian; split <;> simp_all]
  case be16 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => fin (is := [rev16 10#5 10#5, uxthR 10#5 10#5]) hu Cb ⟨trivial, trivial, trivial⟩ rfl (by same) ?_
    show setWidth 64 (setWidth 16 (setWidth 64 (rev_vector 32 16 8 (setWidth 32 (G 10#5)) _ _ _ _ _))) = _
    rw [h10]; exact rev16_low _
  case be32 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => fin (is := [rev32 10#5 10#5]) hu Cb ⟨trivial, trivial⟩ rfl (by same) ?_
    show setWidth 64 (rev_vector 32 32 8 (setWidth 32 (G 10#5)) _ _ _ _ _) = _
    rw [h10, rev32_eq]; exact (bswap32_toBitVec _).symm
  case be64 =>
    refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => fin (is := [rev64 10#5 10#5]) hu Cb ⟨trivial, trivial⟩ rfl (by same) ?_
    show rev_vector 64 64 8 (G 10#5) _ _ _ _ _ = _
    rw [h10, rev64_eq]; exact (bswap64_toBitVec _).symm

/-- **A load word.** -/
theorem ldx_word (C : CoreAt base img T n P) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {w : MemWidth} {d b : UInt8} {o : Int16} {q : Nat} {f : Fields}
    (hf : f = ⟨ldxTag w ||| coldFlagReg, d, b, o, 0⟩) (hd : d.toNat < 11) (hb : b.toNat < 11)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    OGo H g t (fun t' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ match m.load w (coldAddr R b.toNat o) with
      | some v => Cold ver env sp fb lr dep E base img HL' m (upd R d.toNat v) (pc + 1) md rf cu rd (T (lid n 27)) t'
      | none => Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T (lid n 14)) t') := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, -⟩ := A
  subst hf
  have h14 : G 14#5 = byteR (ldxTag w) := by rw [D.tag]; show byteR ((ldxTag w ||| coldFlagReg) &&& coldOpcMask) = _; cases w <;> decide
  have body : Go t (fun t' => ∃ kb, On base img kb ⟨G, noF, t.mem⟩ t' ∧ LAt base img T n kb (ldL w (lid n 14) P.tl ++ [bTo (lid n 7)])) := by
    cases w <;> exact to_mem C on h14 rfl rfl rfl
  refine OGo.trans body.lift fun u ⟨kb, hu, Cb⟩ => ?_
  refine OGo.trans (load_step g0 Hp Cb (hu.weak (z' := ⟨G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h)) L h1 (Hd.congr g0 hu.mem) hb D.src D.off) fun u2 h2 => ?_
  obtain ⟨HL', e, h2⟩ := h2
  unfold coldAddr
  revert h2
  cases m.load w (R b.toNat + sextInt64 o.toInt) with
  | some v => rintro ⟨G2, hu2, e10, hs, H2⟩; exact (store_end C.next g0 hu2 (L.same hs (by decide)) H2 hd ((hs _ (by decide)).trans D.dst) e10 ((hs _ (by decide)).trans h1)).lift.mono fun t' h => ⟨HL', e, h⟩
  | none => exact fun h => (Go.refl (Q := fun t' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T (lid n 14)) t') ⟨HL', e, h⟩).lift

/-- **A store word.** -/
theorem st_word (hs : ServesFaults H) (C : CoreAt base img T n P) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {w : MemWidth} {b : UInt8} {o : Int16} {q : Nat} {f : Fields}
    {x : UInt64} (ht : f.opc &&& coldOpcMask = stTag w) (hb : f.dst = b) (ho : f.off = o) (hx : rhsOf R f = x) {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    OGo H g t (fun t' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ match m.storeWithCfg cfg w (coldAddr R b.toNat o) x with
      | some m' => Cold ver env sp fb lr dep E base img HL' m' R (pc + 1) md rf cu rd (T (lid n 27)) t'
      | none => Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T (lid n 14)) t') := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, -⟩ := A
  subst hb ho hx
  have h14 : G 14#5 = byteR (stTag w) := by rw [D.tag, ht]
  have body : Go t (fun t' => ∃ kb, On base img kb ⟨G, noF, t.mem⟩ t' ∧ LAt base img T n kb (stL w (lid n 14) P.ts ++ [bTo (lid n 8)])) := by
    cases w <;> exact to_mem C on h14 rfl rfl rfl
  refine OGo.trans body.lift fun u ⟨kb, hu, Cb⟩ => ?_
  refine OGo.trans (store_step hs g0 Hp Cb (hu.weak (z' := ⟨G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h)) L h1 (Hd.congr g0 hu.mem) D.x D.off D.y hg) fun u2 h2 => ?_
  obtain ⟨HL', e, h2⟩ := h2
  unfold coldAddr
  revert h2
  cases m.storeWithCfg cfg w (R f.dst.toNat + sextInt64 f.off.toInt) (rhsOf R f) with
  | some m' => rintro ⟨-, G2, hu2, hs2, H2⟩; exact (next_end C.next g0 hu2 (L.same hs2 (by decide)) H2 ((hs2 _ (by decide)).trans h1)).lift.mono fun t h => ⟨HL', e, h⟩
  | none => exact fun h => (Go.refl (Q := fun t' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T (lid n 14)) t') ⟨HL', e, h⟩).lift

end

#trjitt_verify_axioms endian_word
#trjitt_verify_axioms ldx_word
#trjitt_verify_axioms st_word

end Trjitt.Backend.Arm64Cold
