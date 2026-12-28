import Trjitt.Backend.Arm64ColdWord

/-!
# Arithmetic, literals and the no-op of the ARM64 cold stepper

From a decoded word to the step-to-next label with the guest's result in the context, or to a division label.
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
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-- **An arithmetic word.** -/
theorem alu_word (C : CoreAt base img T n P) (g0 : Ground env sp fb) {w32 imm : Bool} {op : AluOp} {d : UInt8} {q : Nat} {f : Fields} {y : UInt64}
    (hf : AluFields ver w32 imm op d f) (hd : d.toNat < 11) (hy : rhsOf R f = y) (hz : imm = true → f.imm.toUInt64 = zext32 y)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (fun t' => match aluEval ver w32 op imm (R d.toNat) y with
      | some v => Cold ver env sp fb lr dep E base img HL m (upd R d.toNat v) (pc + 1) md rf cu rd (T (lid n 27)) t'
      | none => ∃ j, (j = 11 ∨ j = 12) ∧ Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n j)) t') := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, -⟩ := A
  have hdst := hf.dst
  have ex : G 10#5 = (R d.toNat).toBitVec := by rw [D.x, hdst]
  have ey : G 11#5 = y.toBitVec := by rw [D.y, hy]
  -- the end of either group
  have fin : ∀ {G1 : Regs} {u : ArmState} {v : UInt64}, On base img (T (lid n 7)) ⟨G1, noF, t.mem⟩ u → Same caseRegs G G1 → G1 10#5 = v.toBitVec →
      Go u (Cold ver env sp fb lr dep E base img HL m (upd R d.toNat v) (pc + 1) md rf cu rd (T (lid n 27))) := fun hu hs hv =>
    store_end C.next g0 hu (L.same hs (by decide)) Hd hd ((hs _ (by decide)).trans (by rw [D.dst, hdst])) hv ((hs _ (by decide)).trans h1)
  have trap : ∀ {u : ArmState}, (∃ G1, (On base img (T (lid n 11)) ⟨G1, noF, t.mem⟩ u ∨ On base img (T (lid n 12)) ⟨G1, noF, t.mem⟩ u) ∧ Same caseRegs G G1) →
      ∃ j, (j = 11 ∨ j = 12) ∧ Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n j)) u := by
    rintro u ⟨G1, hu | hu, hs⟩
    · exact ⟨11, .inl rfl, Cold.of_on g0 (hu.weak (z' := ⟨G1, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h)) (L.same hs (by decide)) ((hs _ (by decide)).trans h1) (Hd.congr g0 hu.mem)⟩
    · exact ⟨12, .inr rfl, Cold.of_on g0 (hu.weak (z' := ⟨G1, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h)) (L.same hs (by decide)) ((hs _ (by decide)).trans h1) (Hd.congr g0 hu.mem)⟩
  have ht := hf.tag
  have hk := hf.ok
  cases w32 with
  | false =>
    have hA : AluIn imm (R d.toNat) y G := ⟨ex, ey, fun hi => by rw [D.imm, ← hz hi]; exact (uint32_toUInt64_toBitVec _).symm, by rw [h5, bit7, hf.form]⟩
    refine Go.trans (alu64_out ver imm op hk hA on (by rw [D.tag, ht]; rfl) C.a64) fun u hu => ?_
    show Go u (fun t' => match evalAlu64 ver op imm (R d.toNat) y with | some v => _ | none => _)
    revert hu
    cases evalAlu64 ver op imm (R d.toNat) y with
    | some v => rintro ⟨G1, hu, hv, hs⟩; exact fin hu hs hv
    | none => exact fun hu => .refl (trap hu)
  | true =>
    have h14 : G 14#5 = byteR (tag32 ver imm op) := by rw [D.tag, ht]; rfl
    have h64 : (alu64 (lid n 7) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag32 ver imm op) = none := by
      cases op <;> first | exact hk.elim | (cases imm <;> cases ver <;> rfl)
    refine Go.trans (past on h14 C.a64 h64) fun u0 hu0 => ?_
    refine Go.trans (alu32_out ver imm op hk ex ey hu0 h14 C.a32) fun u hu => ?_
    show Go u (fun t' => match evalAlu32 ver op imm (R d.toNat) y with | some v => _ | none => _)
    revert hu
    cases evalAlu32 ver op imm (R d.toNat) y with
    | some v =>
      rintro ⟨G1, hu, hv, hs⟩
      refine Go.trans (sext_end C.next hu ((hs _ (by decide)).trans h5)) fun u2 ⟨G2, hu2, e10, hs2⟩ => ?_
      refine fin hu2 (hs.trans (hs2.mono (by decide))) ?_
      rw [e10, show (!(f.opc &&& coldFlagSext) == 0) = coldAlu32NeedsSext ver op imm from hf.sext rfl]; exact hv
    | none => exact fun hu => .refl (trap hu)

/-- **A literal.** -/
theorem lddw_word (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) {d : UInt8} {q : Nat} {f : Fields} {v : UInt64}
    (hf : f = ⟨coldOpcLddw, d, 0, 0, 0⟩) (hd : d.toNat < 11) (hl : CodeBuf.SliceAt img (q + 8) ((ZellicX86.toBytesLE v.toBitVec 8).map Trjitt.Emit.X64Encoder.byteToU8))
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (Cold ver env sp fb lr dep E base img HL m (upd R d.toNat v) (pc + 2) md rf cu rd (T (lid n 27))) := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, h15⟩ := A
  subst hf
  refine Go.trans (to_mem C on (tag := coldOpcLddw) (D.tag.trans (by show byteR (coldOpcLddw &&& coldOpcMask) = _; decide)) rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => ?_
  have e10 : setWidth 64 (Memory.read_bytes 8 (G 15#5 + zeroExtend 64 1#12 <<< 3) t.mem) = v.toBitVec := by
    rw [h15, show (zeroExtend 64 1#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 8 by decide, BitVec.add_assoc, ← BitVec.ofNat_add, read_image I g0.wf Hd.image (n := 8) (by decide) hl]
    exact BitVec.setWidth_eq _
  refine (straight lddwI hu Cb ⟨trivial, trivial, trivial, trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, hu2.weak (fun _ => rfl) hu2.mem.symm (fun _ _ h => h), ?_, h1, ?_⟩
  · refine ⟨L.ctx, ?_, L.md, L.rf, L.cu, L.dep, L.fb, L.sp⟩
    show G 2#5 + zeroExtend 64 2#12 = _
    rw [L.pc, BitVec.ofNat_add]; rfl
  · refine Hd.back g0 hd v (hu2.mem.trans ?_)
    show Memory.write_bytes 8 (G 0#5 + (G 6#5 <<< (3#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 3) (setWidth 64 (Memory.read_bytes 8 (G 15#5 + zeroExtend 64 1#12 <<< 3) t.mem)) t.mem = _
    rw [e10, add0, L.ctx, D.dst, reg_addr]

/-- **The no-op.** -/
theorem nop_word (C : CoreAt base img T n P) (g0 : Ground env sp fb) {q : Nat} {f : Fields} (hf : f.opc = coldOpcNop)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R (pc + 1) md rf cu rd (T (lid n 27))) := by
  obtain ⟨on, L, h1, Hd, ⟨G0, D⟩, h5, -⟩ := A
  have h14 : G 14#5 = byteR coldOpcNop := by rw [D.tag, hf]; decide
  refine Go.trans (to_mem C on h14 rfl rfl rfl) fun u ⟨kb, hu, Cb⟩ => ?_
  exact Go.trans (hu.b Cb.1) fun u2 hu2 => next_end C.next g0 (hu2.weak (z' := ⟨G, noF, u2.mem⟩) (fun _ => rfl) hu2.mem.symm (fun _ _ h => h)) L (Hd.congr g0 hu2.mem) h1

end

#trjitt_verify_axioms alu_word
#trjitt_verify_axioms lddw_word
#trjitt_verify_axioms nop_word

end Trjitt.Backend.Arm64Cold
