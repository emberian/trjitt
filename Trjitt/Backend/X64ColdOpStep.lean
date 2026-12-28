import Trjitt.Backend.X64ColdFields

/-!
# Steps of the cold stepper that touch no guest memory

`to_decode` takes a funded loop head to the decoder. `alu_step`, `lddw_step`, `endian_step` and `nop_step` take it
to the step-to-next label with the guest's result in the context, `alu_step` possibly to a division label.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- What a funded word costs: a unit of the meter, or in a deopt run one of the outstanding refund. -/
def payCu (md cu : BitVec 64) : BitVec 64 := if 1 < md.toNat then cu else cu - 1#64
def payRf (md rf : BitVec 64) : BitVec 64 := if 1 < md.toNat then rf - 1#64 else rf

/-- The meter lets the next word run. -/
def Funded (md cu : BitVec 64) : Prop := 1 < md.toNat ∨ ∃ v : Int64, cu = v.toBitVec ∧ ¬ v ≤ 0

section

variable {ver : Version} {cfg : AgaveConfig} {prof : Profile} {a : X64Abi} {img : ByteArray} {p : Nat} {G : List Fact}
  {E : State} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {pc : Nat} {md rf cu : BitVec 64} {s : State}
  {off : UInt32 → Nat} {n k0 kD : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat}

/-- The known words at a loop head. -/
abbrev coldF (HL : HostLayout) (G : List Fact) (R : Nat → UInt64) : List Fact :=
  .w64 (.ctx 0x78) (HL.flatPtr .stack) :: (G ++ ctxRegs R)

theorem coldF_regs (HL : HostLayout) (G : List Fact) (R : Nat → UInt64) : RegFacts R (coldF HL G R) := fun i hi =>
  List.mem_cons_of_mem _ (ctxRegs_facts R G i hi)

/-- The decoder's entry, with the word paid for. -/
def AtDecode (a : X64Abi) (p : Nat) (s : State) (off : UInt32 → Nat) (n : Nat) (F : List Fact) (pc : Nat)
    (md rf cu rd : BitVec 64) (w : Nat) (op : UInt8) (s' : State) : Prop :=
  ∃ g, CS a 0 (p + 40) true s (off (lid n 3)) g F s' ∧ LoopRegs a (p - 8) g pc md (payRf md rf) (payCu md cu) rd ∧
    g.rdx = a.codeBase.add w ∧ g.r10 = BitVec.ofNat 64 op.toNat

/-- **From the word label to the decoder.** -/
theorem word_decode (P : ColdPlace a p) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) {s0 : State}
    (z : RunIn prof a img (p + 40) s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) {g : Gprs} {F : List Fact}
    (h : CS a 0 (p + 40) true s0 (off (lid n 26)) g F s) {rd : BitVec 64} (L : LoopRegs a (p - 8) g pc md rf cu rd)
    (hfund : Funded md cu) (hmid : mid.isSome = false → md ≠ 1#64) {w : Nat} {f : Fields} (hW : WordAt img w f)
    (h0 : f.opc ≠ 0) (hrdx : g.rdx = a.codeBase.add w) :
    ExecReach prof s (AtDecode a p s0 off n F pc md rf cu rd w f.opc) := by
  obtain ⟨v, hv, hpos⟩ : ∃ v : Int64, (1 < md.toNat ∨ cu = v.toBitVec) ∧ (1 < md.toNat ∨ ¬ v ≤ 0) := by
    rcases hfund with h | ⟨v, h1, h2⟩
    · exact ⟨0, Or.inl h, Or.inl h⟩
    · exact ⟨v, Or.inr h1, Or.inr h2⟩
  refine (meter_run z hR C.meter h L.r8 (hv.imp id fun e => L.r15.trans e) hrdx hW.opc hmid).mono fun s1 h1 => ?_
  dsimp only at h1
  unfold meterNext at h1
  by_cases hm : 1 < md.toNat
  · rw [ite_eq_left hm, ite_eq_right h0] at h1
    refine ⟨_, h1, ⟨L.rbx, L.rsp, L.rsi, L.r8, ?_, ?_, L.rdi⟩, hrdx, rfl⟩
    · unfold payRf; rw [ite_eq_left hm]; exact congrArg (· - 1#64) L.r9
    · unfold payCu; rw [ite_eq_left hm]; exact L.r15
  · rw [ite_eq_right hm, ite_eq_right (hpos.resolve_left hm), ite_eq_right h0] at h1
    refine ⟨_, h1, ⟨L.rbx, L.rsp, L.rsi, L.r8, ?_, ?_, L.rdi⟩, hrdx, rfl⟩
    · unfold payRf; rw [ite_eq_right hm]; exact L.r9
    · unfold payCu; rw [ite_eq_right hm]; exact congrArg (· - 1#64) L.r15

/-- **From the loop head to the decoder.** -/
theorem to_decode (P : ColdPlace a p) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    (hpool : off pool < img.size) {rp rp' i : Nat} (hr : RefAt img rp i rp')
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu (a.codeBase.add rp) (off (lid n 0)) s)
    (hfund : Funded md cu) (hmid : mid.isSome = false → md ≠ 1#64) {f : Fields} (hW : WordAt img (off pool + 8 * i) f)
    (h0 : f.opc ≠ 0) :
    ExecReach prof s (AtDecode a p s off n (coldF HL G R) pc md rf cu (a.codeBase.add rp') (off pool + 8 * i) f.opc) := by
  have z := P.runIn h.env
  have L := h.regs
  refine ExecReach.trans (fetch_run z h.codeR (h.run P) C.fetch C.l27 C.index C.l26 (C.inside 27 (by decide) (by decide))
    hpool L.rdi hr) fun s1 h1 => ?_
  exact word_decode P C z h.codeR h1 ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, rfl⟩ hfund hmid hW h0 rfl

theorem Cold.of_next {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (hG : StackFacts p G) {rd rd' cu' rf' : BitVec 64} {k pc' : Nat} {R' : Nat → UInt64}
    {s' : State} (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy)
    (hn : AtNext a 0 (p + 40) true s off n (p - 8) pc' md rf' cu' rd' R' (coldF HL G R) s') :
    Cold ver cfg prof a img p G E HL m R' pc' md rf' cu' rd' (off (lid n 28)) s' policy := by
  obtain ⟨g', F', hc, L, hR, hF⟩ := hn
  exact h.of_cs P hG hc L hR hF

/-- The guest's result of an ALU instruction. -/
def aluEval (ver : Version) (w32 : Bool) (op : AluOp) (imm : Bool) (x y : UInt64) : Option UInt64 :=
  if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y

/-- **An ALU word.** `y` is the second operand the guest reads. -/
theorem alu_step (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    {rd rd' : BitVec 64} {k : Nat} (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) {w32 imm : Bool} {op : AluOp}
    {d : UInt8} {f : Fields} {w : Nat} (hW : WordAt img w f) (hf : AluFields ver w32 imm op d f) (hd : d.toNat < 11)
    (hs : imm = false → f.src.toNat < 11) {y : UInt64} (hy : rhsOf R f = y) {s' : State}
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' w f.opc s') :
    ExecReach prof s' (fun s'' => match aluEval ver w32 op imm (R d.toNat) y with
      | some v => Cold ver cfg prof a img p G E HL m (upd R d.toNat v) (pc + 1) md (payRf md rf) (payCu md cu) rd'
          (off (lid n 28)) s''
      | none => ∃ j, (j = 11 ∨ j = 12) ∧ Cold ver cfg prof a img p G E HL m R pc md (payRf md rf) (payCu md cu) rd'
          (off (lid n j)) s'') := by
  obtain ⟨g, hc, L, hrdx, h10⟩ := hdec
  have z := P.runIn h.env
  obtain ⟨htag, hform, hsx, hdst, hok⟩ := hf
  subst hform hdst hy
  refine (alu_run z h.codeR rfl C hW hc L (coldF_regs HL G R) hrdx h10 hd (fun hne => hs (by simpa using hne)) ver op w32
    (by cases w32 <;> exact hok) htag hsx).mono fun s'' hr => ?_
  unfold aluEval
  cases hv : (if w32 = true then evalAlu32 ver op ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f)
      else evalAlu64 ver op ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f)) with
  | some v => rw [hv] at hr; exact h.of_next P hG hr
  | none =>
    rw [hv] at hr
    obtain ⟨g', hk, L'⟩ := hr
    rcases hk with hk | hk
    · exact ⟨11, Or.inl rfl, h.of_cs P hG hk L' (coldF_regs HL G R) fun _ hf _ => hf⟩
    · exact ⟨12, Or.inr rfl, h.of_cs P hG hk L' (coldF_regs HL G R) fun _ hf _ => hf⟩

theorem endTag_bits (kd : EndianKind) : endTag kd &&& coldFlagReg = 0 ∧ 48 < (endTag kd &&& coldOpcMask).toNat ∧
    endTag kd &&& coldOpcMask = endTag kd := by cases kd <;> decide

/-- **`lddw`.** -/
theorem lddw_step (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    {rd rd' : BitVec 64} {k : Nat} (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) {d : UInt8} {v : UInt64}
    {w : Nat} (hW : WordAt img w ⟨coldOpcLddw, d, 0, 0, 0⟩) (hd : d.toNat < 11)
    (hl : CodeBuf.SliceAt img (w + 8) ((toBytesLE v.toBitVec 8).map byteToU8)) {s' : State}
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' w coldOpcLddw s') :
    ExecReach prof s' (Cold ver cfg prof a img p G E HL m (upd R d.toNat v) (pc + 2) md (payRf md rf) (payCu md cu) rd'
      (off (lid n 28))) := by
  obtain ⟨g, hc, L, hrdx, h10⟩ := hdec
  have z := P.runIn h.env
  refine ExecReach.trans (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 hd
    (fun hne => absurd (show coldOpcLddw &&& coldFlagReg = 0 by decide) hne)
    (Or.inl (show 48 < (coldOpcLddw &&& coldOpcMask).toNat by decide)) (by
      show memFind _ _ _ _ _ _ _ (coldOpcLddw &&& coldOpcMask) = _
      rw [show coldOpcLddw &&& coldOpcMask = coldOpcLddw by decide]; rfl)) ?_
  rintro s1 ⟨h1, L1⟩
  exact (lddw_run z h.codeR rfl hd (C.inside 28 (by decide) (by decide)) h1 L1 rfl hrdx hl (coldF_regs HL G R)).mono
    fun s2 h2 => h.of_next P hG h2

/-- **A byte-order conversion.** -/
theorem endian_step (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    {rd rd' : BitVec 64} {k : Nat} (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) {d : UInt8} {kd : EndianKind}
    {w : Nat} (hW : WordAt img w ⟨endTag kd, d, 0, 0, 0⟩) (hd : d.toNat < 11) {s' : State}
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' w (endTag kd) s') :
    ExecReach prof s' (Cold ver cfg prof a img p G E HL m (upd R d.toNat (evalEndian kd (R d.toNat))) (pc + 1) md
      (payRf md rf) (payCu md cu) rd' (off (lid n 28))) := by
  obtain ⟨g, hc, L, hrdx, h10⟩ := hdec
  have z := P.runIn h.env
  have h8 := C.inside 8 (by decide) (by decide)
  by_cases hk : kd = .le64
  · subst hk
    refine ExecReach.trans (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 hd
      (fun hne => absurd (endTag_bits .le64).1 hne) (Or.inl (endTag_bits .le64).2.1) (x := ([], lid n 8)) (by
        show memFind _ _ _ _ _ _ _ (endTag .le64 &&& coldOpcMask) = _
        rw [(endTag_bits .le64).2.2]; rfl)) ?_
    rintro s1 ⟨h1, L1⟩
    refine (nop_run z C.next h8 h1 L1 (coldF_regs HL G R)).mono fun s2 h2 => ?_
    have e : upd R d.toNat (evalEndian .le64 (R d.toNat)) = R := by
      funext i; unfold upd evalEndian; split
      · rename_i hi; rw [hi]
      · rfl
    rw [e]
    exact h.of_next P hG h2
  · refine ExecReach.trans (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 hd
      (fun hne => absurd (endTag_bits kd).1 hne) (Or.inl (endTag_bits kd).2.1) (x := (insItems (endSeq prof kd), lid n 7))
      (by
        show memFind _ _ _ _ _ _ _ (endTag kd &&& coldOpcMask) = _
        rw [(endTag_bits kd).2.2]
        cases kd <;> first | exact absurd rfl hk | rfl)) ?_
    rintro s1 ⟨h1, L1⟩
    exact (endian_run z rfl C.next kd hd h1 L1 rfl rfl (coldF_regs HL G R)).mono fun s2 h2 => h.of_next P hG h2

/-- **The one-unit no-op.** -/
theorem nop_step (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    {rd rd' : BitVec 64} {k : Nat} (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s)
    {w : Nat} (hW : WordAt img w ⟨coldOpcNop, 0, 0, 0, 0⟩) {s' : State}
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' w coldOpcNop s') :
    ExecReach prof s' (Cold ver cfg prof a img p G E HL m R (pc + 1) md (payRf md rf) (payCu md cu) rd' (off (lid n 28))) := by
  obtain ⟨g, hc, L, hrdx, h10⟩ := hdec
  have z := P.runIn h.env
  refine ExecReach.trans (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 (show (0 : UInt8).toNat < 11 by decide)
    (fun hne => absurd (show coldOpcNop &&& coldFlagReg = 0 by decide) hne)
    (Or.inr (show coldOpcNop &&& coldOpcMask = coldOpcNop by decide)) (x := ([], lid n 8)) (by
      show memFind _ _ _ _ _ _ _ (coldOpcNop &&& coldOpcMask) = _
      rw [show coldOpcNop &&& coldOpcMask = coldOpcNop by decide]; rfl)) ?_
  rintro s1 ⟨h1, L1⟩
  exact (nop_run z C.next (C.inside 8 (by decide) (by decide)) h1 L1 (coldF_regs HL G R)).mono fun s2 h2 => h.of_next P hG h2

#trjitt_verify_axioms to_decode
#trjitt_verify_axioms alu_step
#trjitt_verify_axioms lddw_step
#trjitt_verify_axioms endian_step
#trjitt_verify_axioms nop_step

end

end Trjitt.Backend.X64ColdSim
