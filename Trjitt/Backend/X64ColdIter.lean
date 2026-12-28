import Trjitt.Backend.X64ColdLeave
import Trjitt.Backend.X64OpSimMem

/-!
# One arithmetic iteration of the cold stepper

`CoreAt` is the listed stepper in an image, piece by piece; `X64ColdPlace` reads it off the linked
listing. `alu_iter` runs one iteration for an ALU word: from the loop head to the step-to-next label with
the result stored in the context, or to a division trap label.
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
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The label a list starts with is where the list starts. -/
theorem lat_lab {img : ByteArray} {off : UInt32 → Nat} {n k j : Nat} {r : List L} (h : LAt img off n k (.lab j :: r)) :
    off (lid n j) = k ∧ LAt img off n (off (lid n j)) r := ⟨h.1, h.1.symm ▸ h.2⟩

theorem codeLen_items (is : List Item) : codeLen (is.map L.i) = itemsLen is := by rw [codeLen, code_items]
theorem codeLen_lab (j : Nat) : codeLen [L.lab j] = 0 := rfl

/-- **The stepper in an image.** -/
structure CoreAt (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (pool tl ts epi : UInt32)
    (mid : Option X64ColdMidConfig) (dict bias : Nat) (k0 kD : Nat) : Prop where
  spill  : ItemsAt img off k0 (spillItems pool)
  entry  : ItemsAt img off (k0 + itemsLen (spillItems pool)) (entryItems n dict)
  l0     : off (lid n 0) = k0 + itemsLen (spillItems pool) + itemsLen (entryItems n dict)
  fetch  : ItemsAt img off (off (lid n 0)) (fetchItems n)
  l27    : off (lid n 27) = off (lid n 0) + itemsLen (fetchItems n)
  index  : ItemsAt img off (off (lid n 27)) (indexItems pool)
  l26    : off (lid n 26) = off (lid n 27) + itemsLen (indexItems pool)
  meter  : MeterCode img off n mid.isSome
  decode : DecodeCode img off n
  start  : kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length
  alu64  : LAt img off n kD (alu64L n 29 (lid n 7) (lid n 11) (lid n 12))
  alu32  : LAt img off n (kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)))
             (alu32L n 52 (lid n 6) (lid n 11) (lid n 12))
  mem    : LAt img off n (kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) +
             codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)))
             (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts)
  next   : NextCode img off n mid.isSome
  room   : kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) +
             codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) +
             codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts) < img.size
  halt   : ∃ c, LAt img off n (off (lid n 9)) (haltL n c bias epi)
  inside : ∀ j, j < 29 → j ∉ [17, 18, 19, 20, 21, 22, 23, 24, 25] → off (lid n j) < img.size

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-- The stepper's own registers. -/
structure LoopRegs (a : X64Abi) (q : Nat) (g : Gprs) (pc : Nat) (m rf cu rd : BitVec 64) : Prop where
  rbx : g.rbx = a.ctx
  rsp : g.rsp = a.stackBase.add q
  rsi : g.rsi = BitVec.ofNat 64 pc
  r8  : g.r8 = m
  r9  : g.r9 = rf
  r15 : g.r15 = cu
  rdi : g.rdi = rd

theorem LoopRegs.keep {q pc : Nat} {m rf cu rd : BitVec 64} {g g' : Gprs} (h : LoopRegs a q g pc m rf cu rd)
    (hk : Keep caseRegs g g') : LoopRegs a q g' pc m rf cu rd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(hk Trjitt.Emit.X64Encoder.rbx (by decide)).trans h1, (hk Trjitt.Emit.X64Encoder.rsp (by decide)).trans h2,
    (hk Trjitt.Emit.X64Encoder.rsi (by decide)).trans h3, (hk Trjitt.Emit.X64Encoder.r8 (by decide)).trans h4,
    (hk Trjitt.Emit.X64Encoder.r9 (by decide)).trans h5, (hk Trjitt.Emit.X64Encoder.r15 (by decide)).trans h6,
    (hk Trjitt.Emit.X64Encoder.rdi (by decide)).trans h7⟩

/-- `F'` keeps every fact of `F` that is not about `ctx.regs`. -/
def Stable (F F' : List Fact) : Prop := ∀ f ∈ F, (∀ o, f.loc = .ctx o → 88 ≤ o) → f ∈ F'

theorem stable_store {d : Nat} (hd : d < 11) (v : BitVec 64) (F : List Fact) :
    Stable F (.w64 (.ctx (8 * d)) v :: Off d F) := by
  intro f hf ho
  refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hf, ?_⟩)
  cases hl : f.loc with
  | stk o => rfl
  | ctx o => have := ho o hl; simp only [decide_eq_true_eq]; omega

/-- The register file after a write. -/
def upd (R : Nat → UInt64) (d : Nat) (v : UInt64) : Nat → UInt64 := fun i => if i = d then v else R i

theorem regFacts_store {R : Nat → UInt64} (h : RegFacts R F) (d : Nat) (v : UInt64) :
    RegFacts (upd R d v) (.w64 (.ctx (8 * d)) v.toBitVec :: Off d F) := by
  intro i hi
  unfold upd
  by_cases he : i = d
  · subst he; rw [ite_eq_left rfl]; exact List.mem_cons_self
  · rw [ite_eq_right he]
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h i hi, ?_⟩)
    show decide (8 * i + 8 ≤ 8 * d ∨ 8 * d + 8 ≤ 8 * i) = true
    exact decide_eq_true (by omega)

/-- At the step-to-next label with the register file `R` and the pc `pc`. -/
def AtNext (a : X64Abi) (lo hi : Nat) (c : Bool) (s0 : State) (off : UInt32 → Nat) (n q pc : Nat)
    (m rf cu rd : BitVec 64) (R : Nat → UInt64) (F : List Fact) (s' : State) : Prop :=
  ∃ g' F', CS a lo hi c s0 (off (lid n 28)) g' F' s' ∧ LoopRegs a q g' pc m rf cu rd ∧ RegFacts R F' ∧ Stable F F'

/-- At a division trap label, nothing stored. -/
def AtDiv (a : X64Abi) (lo hi : Nat) (c : Bool) (s0 : State) (off : UInt32 → Nat) (n q pc : Nat)
    (m rf cu rd : BitVec 64) (F : List Fact) (s' : State) : Prop :=
  ∃ g', (CS a lo hi c s0 (off (lid n 11)) g' F s' ∨ CS a lo hi c s0 (off (lid n 12)) g' F s') ∧
    LoopRegs a q g' pc m rf cu rd

theorem succ_pc (pc : Nat) : BitVec.ofNat 64 pc + 1#64 = BitVec.ofNat 64 (pc + 1) := by
  rw [BitVec.ofNat_add]

/-- From the store-back label on. -/
theorem finish_run (z : RunIn prof a img hi s0) (hc : c = true) {n q pc : Nat} {mid : Bool} (N : NextCode img off n mid)
    {m rf cu rd : BitVec 64} {R : Nat → UInt64} {d : Nat} {v : UInt64} (hd : d < 11)
    (h : CS a lo hi c s0 (off (lid n 7)) g F s) (L : LoopRegs a q g pc m rf cu rd) (h11 : g.r11 = BitVec.ofNat 64 d)
    (hv : g.r12 = v.toBitVec) (hF : RegFacts R F) :
    ExecReach prof s (AtNext a lo hi c s0 off n q (pc + 1) m rf cu rd (upd R d v) F) := by
  refine ExecReach.trans (store_run z hc N h hd h11 L.rbx) fun s1 h1 => ?_
  rw [hv] at h1
  refine ExecReach.mono (next_run z N h1) fun s2 h2 => ⟨_, _, h2, ⟨L.rbx, L.rsp, ?_, L.r8, L.r9, L.r15, L.rdi⟩,
    regFacts_store hF d v, stable_store hd _ F⟩
  show g.rsi + 1#64 = _
  rw [L.rsi, succ_pc]

/-- **An ALU word, behind the meter.** -/
theorem alu_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) (hc : c = true)
    {n q pc k0 kD : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat}
    (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) {m rf cu rd : BitVec 64} {R : Nat → UInt64} {f : Fields}
    {w : Nat} (hW : WordAt img w f) (h : CS a lo hi c s0 (off (lid n 3)) g F s) (L : LoopRegs a q g pc m rf cu rd)
    (hF : RegFacts R F) (hrdx : g.rdx = a.codeBase.add w) (h10 : g.r10 = BitVec.ofNat 64 f.opc.toNat)
    (hd : f.dst.toNat < 11) (hs : (f.opc &&& coldFlagReg) ≠ 0 → f.src.toNat < 11) (ver : Version) (op : AluOp)
    (w32 : Bool) (hop : if w32 then Is32 op else (op = .hor64 → ((f.opc &&& coldFlagReg) == 0) = true))
    (htag : f.opc &&& coldOpcMask = if w32 then tag32 ver ((f.opc &&& coldFlagReg) == 0) op
      else tag64 ver ((f.opc &&& coldFlagReg) == 0) op)
    (hsx : w32 = true → ((f.opc &&& coldFlagSext) != 0) = coldAlu32NeedsSext ver op ((f.opc &&& coldFlagReg) == 0)) :
    ExecReach prof s (fun s' =>
      match (if w32 then evalAlu32 ver op ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f)
        else evalAlu64 ver op ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f)) with
      | some v => AtNext a lo hi c s0 off n q (pc + 1) m rf cu rd (upd R f.dst.toNat v) F s'
      | none => AtDiv a lo hi c s0 off n q pc m rf cu rd F s') := by
  have room := C.room
  have i6 := C.inside 6 (by decide) (by decide)
  have i7 := C.inside 7 (by decide) (by decide)
  have i11 := C.inside 11 (by decide) (by decide)
  have i12 := C.inside 12 (by decide) (by decide)
  refine ExecReach.trans (decode_run z hR C.decode h hW hF hrdx L.rbx h10 hd hs) fun s1 h1 => ?_
  rw [← C.start] at h1
  have L1 : LoopRegs a q (decoded g R f) pc m rf cu rd := ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, L.rdi⟩
  have hrax : (decoded g R f).get rax = BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat := rfl
  cases w32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hop htag ⊢
    rw [htag] at hrax
    have hin : AluIn ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f) (decoded g R f) := by
      refine ⟨rfl, rfl, fun hi => ?_, ?_⟩
      · show f.imm.toBitVec.setWidth 64 = _
        unfold rhsOf
        rw [hi, ite_eq_left rfl, zext32_bv, sext32To64_toBitVec]
        have e : ((Int32.ofUInt32 f.imm).toBitVec.signExtend 64).setWidth 32 = f.imm.toBitVec := by
          exact X64OpSimMem.sext_low32 _
        rw [e]
      · show ((g.r10).setWidth 32 &&& _ == 0) = _
        rw [h10]
        exact form_bit f.opc
    refine ExecReach.trans (alu64_run (n := n) z h1 (ver := ver) hop hin hrax C.alu64 (by omega) i7 i11 i12) fun s2 h2 => ?_
    cases hv : evalAlu64 ver op ((f.opc &&& coldFlagReg) == 0) (R f.dst.toNat) (rhsOf R f) with
    | some v =>
      rw [hv] at h2
      obtain ⟨g2, k2, r2, kp⟩ := h2
      exact finish_run z hc C.next hd k2 (L1.keep kp) ((kp r11 (by decide)).trans rfl) r2 hF
    | none =>
      rw [hv] at h2
      obtain ⟨g2, k2, kp⟩ := h2
      exact ExecReach.refl ⟨g2, k2, L1.keep kp⟩
  | true =>
    simp only [↓reduceIte] at hop htag ⊢
    have h32 : 21 < (f.opc &&& coldOpcMask).toNat := by
      rw [htag]; cases op <;> first | exact hop.elim | (simp only [tag32]; try split) <;> decide
    refine ExecReach.trans (alu64_pass z h1 h32 (x := R f.dst.toNat) (y := rhsOf R f) rfl rfl hrax C.alu64 (by omega)
      i7 i11 i12) fun s2 h2 => ?_
    rw [htag] at hrax
    refine ExecReach.trans (alu32_run (n := n) z h2 (ver := ver) hop (x := R f.dst.toNat) (y := rhsOf R f) rfl rfl hrax
      C.alu32 (by omega) i6 i11 i12) fun s3 h3 => ?_
    have hsext := out32_sext ver ((f.opc &&& coldFlagReg) == 0) op (R f.dst.toNat) (rhsOf R f)
    cases hv : out32 ver ((f.opc &&& coldFlagReg) == 0) op (R f.dst.toNat) (rhsOf R f) with
    | some v =>
      rw [hv] at h3 hsext
      rw [← hsext]
      obtain ⟨g3, k3, r3, kp⟩ := h3
      refine ExecReach.trans (sext_run z C.next k3 ((kp r10 (by decide)).trans h10) r3) fun s4 h4 => ?_
      rw [hsx rfl] at h4
      have L3 := L1.keep kp
      exact finish_run z hc C.next hd h4 ⟨L3.rbx, L3.rsp, L3.rsi, L3.r8, L3.r9, L3.r15, L3.rdi⟩
        ((kp r11 (by decide)).trans rfl) rfl hF
    | none =>
      rw [hv] at h3 hsext
      rw [← hsext]
      obtain ⟨g3, k3, kp⟩ := h3
      exact ExecReach.refl ⟨g3, k3, L1.keep kp⟩

#trjitt_verify_axioms alu_run

end

end Trjitt.Backend.X64ColdSim
