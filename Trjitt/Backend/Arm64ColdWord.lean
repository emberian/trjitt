import Trjitt.Backend.Arm64ColdMem

/-!
# From a word of the ARM64 cold stepper to its case

`CoreAt` is the listed stepper in an image, piece by piece. `to_decode` takes a funded word to its decoded fields and charges the unit;
`to_mem` goes on to the body of a tag of the last group.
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

/-- **The stepper in an image**, piece by piece. -/
structure CoreAt (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (P : Par) : Prop where
  fetch  : LAt base img T n (T (lid n 0)) (fetchL (lid n) P)
  word   : T (lid n 25) = T (lid n 0) + 9
  meter  : LAt base img T n (T (lid n 25)) (meterL (lid n) P)
  body   : T (lid n 3) = T (lid n 25) + len (meterL (lid n) P)
  decode : LAt base img T n (T (lid n 3)) (decodeL (lid n))
  a64    : LAt base img T n (T (lid n 5) + 1) (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12)))
  a32    : LAt base img T n (T (lid n 5) + 1 + len (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12)))) (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12)))
  mem    : LAt base img T n (T (lid n 5) + 1 + len (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) + len (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12))))
             (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts))
  next   : NextAt base img T n P

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-- The host behind the decoder of word `f`. -/
structure AtOp (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64)
    (pc : Nat) (md rf cu rd : BitVec 64) (q : Nat) (f : Fields) (k : Nat) (G : Regs) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  on   : On base img k ⟨G, noF, t.mem⟩ t
  loop : Loop env sp fb dep pc md rf cu G
  rd   : G 1#5 = rd
  held : Held ver env sp fb lr HL m R E t
  dec  : ∃ G0, Decoded R f G0 G
  opc  : G 5#5 = byteR f.opc
  word : G 15#5 = base + BitVec.ofNat 64 q

/-- From behind the meter to the decoded word. -/
theorem to_fields (C : CoreAt base img T n P) (I : ImageAt env base img) (g : Ground env sp fb) {G1 : Regs} {u : ArmState} (hu : On base img (T (lid n 3)) ⟨G1, noF, u.mem⟩ u)
    (L : Loop env sp fb dep pc md rf cu G1) (h1 : G1 1#5 = rd) (Hd : Held ver env sp fb lr HL m R E u)
    {q : Nat} {f : Fields} (h15 : G1 15#5 = base + BitVec.ofNat 64 q) (e5 : G1 5#5 = f.opc.toBitVec.setWidth 64) (hW : WordAt img q f) (hd : f.dst.toNat < 11) (hs : ((f.opc &&& coldFlagReg) == 0) = false → f.src.toNat < 11) :
    Go u (fun t' => ∃ G', AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G' t') := by
  have hr : RegsAt (G1 0#5) R u.mem := by rw [L.ctx]; exact Hd.regs
  refine (decode_run I g.wf Hd.image C.decode hu hW h15 e5 hr hd hs).mono fun u2 ⟨G2, hu2, D⟩ => ⟨G2, ?_⟩
  have key := D.rest
  refine ⟨hu2.weak (fun _ => rfl) hu2.mem.symm (fun _ _ h => (by cases h)), ?_, (key _ (by decide)).trans h1, Hd.congr g hu2.mem, ⟨_, D⟩,
    (key _ (by decide)).trans e5, (key _ (by decide)).trans h15⟩
  exact ⟨(key _ (by decide)).trans L.ctx, (key _ (by decide)).trans L.pc, (key _ (by decide)).trans L.md, (key _ (by decide)).trans L.rf,
    (key _ (by decide)).trans L.cu, (key _ (by decide)).trans L.dep, (key _ (by decide)).trans L.fb, (key _ (by decide)).trans L.sp⟩

/-- From the word label to the decoded word, with a unit paid. -/
theorem to_decode (C : CoreAt base img T n P) (I : ImageAt env base img) (g : Ground env sp fb) (h : On base img (T (lid n 25)) ⟨G, noF, t.mem⟩ t)
    {v : Int64} (L : Loop env sp fb dep pc md rf v.toBitVec G) (h1 : G 1#5 = rd) (Hd : Held ver env sp fb lr HL m R E t) (hmd : md ≠ 1#64) (hv : ¬ v ≤ 0)
    {q : Nat} {f : Fields} (h15 : G 15#5 = base + BitVec.ofNat 64 q) (hW : WordAt img q f) (h0 : f.opc ≠ 0) (hd : f.dst.toNat < 11) (hs : ((f.opc &&& coldFlagReg) == 0) = false → f.src.toNat < 11) :
    Go t (fun t' => ∃ G', AtOp ver env sp fb lr dep E base img HL m R pc md rf (v - 1).toBitVec rd q f (T (lid n 5) + 1) G' t') := by
  have hop : Memory.read_bytes 1 (base + BitVec.ofNat 64 q) t.mem = f.opc.toBitVec := read_image I g.wf Hd.image (n := 1) (by decide) (by
    rw [show (ZellicX86.toBytesLE f.opc.toBitVec 1).map Trjitt.Emit.X64Encoder.byteToU8 = [f.opc] from congrArg (fun x => [x]) (UInt8.eq_of_toBitVec_eq (by
      show (f.opc.toBitVec >>> (8 * 0)).setWidth 8 = _
      simp))]
    exact hW.opc)
  refine Go.trans (meter_run C.meter h h15 hop (by rw [show (Sy.G _ 3#5) = _ from L.md]; exact hmd) L.cu) fun u ⟨G1, e5, hu⟩ => ?_
  rw [ite_eq_right hv, ite_eq_right h0] at hu
  obtain ⟨hu, e12, hs1⟩ := hu
  exact to_fields C I g (hu.weak (z' := ⟨G1, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h))
    ⟨(hs1 _ (by decide)).trans L.ctx, (hs1 _ (by decide)).trans L.pc, (hs1 _ (by decide)).trans L.md, (hs1 _ (by decide)).trans L.rf, e12,
      (hs1 _ (by decide)).trans L.dep, (hs1 _ (by decide)).trans L.fb, (hs1 _ (by decide)).trans L.sp⟩
    ((hs1 _ (by decide)).trans h1) (Hd.congr g hu.mem) ((hs1 _ (by decide)).trans h15) e5 hW hd hs

/-- Past a group that lacks the tag. -/
theorem past {tag : UInt8} {l : List Case} {c : Nat} (h : On base img k ⟨G, noF, s.mem⟩ t) (h14 : G 14#5 = byteR tag) (C : LAt base img T n k (casesL n c l))
    (hf : l.find? (fun x => x.tag == tag) = none) : Go t (On base img (k + len (casesL n c l)) ⟨G, noF, s.mem⟩) := by
  have := cases_run tag l C h h14
  rwa [hf] at this

/-- To the body of a tag of the memory group. -/
theorem to_mem (C : CoreAt base img T n P) (h : On base img (T (lid n 5) + 1) ⟨G, noF, s.mem⟩ t) {tag : UInt8} (h14 : G 14#5 = byteR tag) {x : Case}
    (h1 : (alu64 (lid n 7) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none) (h2 : (alu32 (lid n 6) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none)
    (h3 : (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts).find? (fun x => x.tag == tag) = some x) :
    Go t (fun t' => ∃ kb, On base img kb ⟨G, noF, s.mem⟩ t' ∧ LAt base img T n kb (x.body ++ [bTo x.done])) := by
  refine Go.trans (past h h14 C.a64 h1) fun u hu => Go.trans (past hu h14 C.a32 h2) fun u2 hu2 => ?_
  have := cases_run tag _ C.mem hu2 h14
  rwa [h3] at this

/-- What one word leaves when the host's meter is `mc`: the invariant at the step-to-next label for the guest's next state, or a trap label for its halt. -/
def SteppedAt (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (HL : HostLayout)
    (md rf mc rd : BitVec 64) (st : PackedIrState) (o : PackedStepOutcome) (t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  match o with
  | .cont st' => st'.vm.cu = st.vm.cu - 1 ∧ ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver env sp fb lr dep E base img HL' st'.vm.mem (regOf st'.vm) st'.vm.pc md rf mc rd (T (lid n 27)) t
  | .halt code vm => vm.regs = st.vm.regs ∧ vm.pc = st.vm.pc ∧ vm.cu = st.vm.cu - 1 ∧ ∃ HL' j, (code = .accessViolation ∧ j = 14 ∨ code = .divByZeroOrOverflow ∧ (j = 11 ∨ j = 12)) ∧
      Cold ver env sp fb lr dep E base img HL' st.vm.mem (regOf st.vm) st.vm.pc md rf mc rd (T (lid n j)) t
  | _ => False

/-- What one word leaves: the invariant at the step-to-next label for the guest's next state, or a trap label for its halt. -/
def Stepped (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (HL : HostLayout)
    (md rf rd : BitVec 64) (st : PackedIrState) (o : PackedStepOutcome) (t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  match o with
  | .cont st' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver env sp fb lr dep E base img HL' st'.vm.mem (regOf st'.vm) st'.vm.pc md rf st'.vm.cu.toBitVec rd (T (lid n 27)) t
  | .halt code vm => vm.regs = st.vm.regs ∧ vm.pc = st.vm.pc ∧ vm.cu = st.vm.cu - 1 ∧ ∃ HL' j, (code = .accessViolation ∧ j = 14 ∨ code = .divByZeroOrOverflow ∧ (j = 11 ∨ j = 12)) ∧
      Cold ver env sp fb lr dep E base img HL' st.vm.mem (regOf st.vm) st.vm.pc md rf vm.cu.toBitVec rd (T (lid n j)) t
  | _ => False

/-- The host's meter follows the guest's. -/
theorem SteppedAt.meter {st : PackedIrState} {o : PackedStepOutcome} (h : SteppedAt ver env sp fb lr dep E base img T n HL md rf (st.vm.cu - 1).toBitVec rd st o t) :
    Stepped ver env sp fb lr dep E base img T n HL md rf rd st o t := by
  cases o with
  | cont st' => obtain ⟨e, HL', h1, h2⟩ := h; exact ⟨HL', h1, by rw [e]; exact h2⟩
  | halt code vm => obtain ⟨e1, e2, e3, HL', j, hj, h2⟩ := h; exact ⟨e1, e2, e3, HL', j, hj, by rw [e3]; exact h2⟩
  | _ => exact h

end

#trjitt_verify_axioms to_decode
#trjitt_verify_axioms to_mem

end Trjitt.Backend.Arm64Cold
