import Trjitt.Backend.X64ColdAlu32
import Trjitt.Backend.X64LazyMeterProofs
import Trjitt.Backend.ColdStepperProofs

/-!
# Fetch, meter, decode and store-back of the cold stepper

The straight-line parts of one iteration, on a tracked run. `fetch_run` reads a reference of the
stream and leaves the address of its dictionary word, `meter_run` tests the budget and the end mark,
`decode_run` splits the word and reads the operands from the context, `finish_run` extends, stores and
steps to the next slot.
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
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-! ## More tracked instructions -/

/-- `mov dst, [base + idx * 2^sc]` of a known word. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.loadSib (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    (dst base idx : X64Reg) (sc : Fin 4) (l : Loc) (v : BitVec 64) (hidx : idx ≠ rsp) (hm : Fact.w64 l v ∈ F)
    (hea : g.get base + g.get idx * BitVec.ofNat 64 (2 ^ sc.val) + (0 : Int32).toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov64rmSib dst base idx sc 0).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov64rmSib dst base idx sc 0).length) (g.set dst v) F) := by
  have he := h.env z
  have hv := (h.held _ hm).2
  obtain ⟨sp, o, h1, h2, h3, -⟩ := spanPerm_loc he (h.held _ hm).1
  have hb := h.code z hc
  rw [← h.rip] at hb
  refine (IndexedWinGuard.step_mov64rmSib_ac prof s dst base idx sc 0 hidx sp o h.tf he.ac h3 h1
    (by rw [h.gpr]; exact hea.trans h2) hb).mono fun s' hs => h.of_stateAt ?_
  have hs' := hs.base
  rw [h.rip, addr_add_add, h.gpr, ← h2] at hs'
  have e : ofBytesLE 64 (readBytes s.proc.mm.mem ((Fact.w64 l v).loc.addr a) 8) = v := hv
  rw [e] at hs'
  exact hs'

/-- `movsx r64, r16`. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.movsx16 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    (dst src : X64Reg) (hc : CodeBuf.SliceAt img k ((movsx16_64 dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (movsx16_64 dst src).length)
      (g.set dst (((g.get src).setWidth 16).signExtend 64)) F) := by
  refine h.reg fun mem vec cf zf is => ?_
  have hc' := h.code z hc
  generalize s0.cpu.pkru = pk at is ⊢
  generalize s0.cpu.rflags.df = df at is ⊢
  kit_open is
  rw [← hrip] at hc'
  refine ExecSteps.one_of_bytesAt htf hc' (fun f => decode_movsx16_64 prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨_, _, _, rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

theorem decode_leaRip_rax (feat : Features) (fetch : Nat → Option Byte) (disp : Int32)
    (hf : FetchMatches fetch (leaRipRel rax disp)) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, 0, false⟩,
            .mem ⟨none, none, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, true, false, 0⟩],
           7, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [leaRipRel, le32i, le32])
  have hb1 := hf 1 (by simp [leaRipRel, le32i, le32])
  have hb2 := hf 2 (by simp [leaRipRel, le32i, le32])
  have hb3 := hf 3 (by simp [leaRipRel, le32i, le32])
  have hb4 := hf 4 (by simp [leaRipRel, le32i, le32])
  have hb5 := hf 5 (by simp [leaRipRel, le32i, le32])
  have hb6 := hf 6 (by simp [leaRipRel, le32i, le32])
  simp only [leaRipRel, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hr : rexByte true (decide (rax.val ≥ 8)) false false = 0x48#8 := by decide
  have hm : modrmByte 0 rax.val 5 = 0x05#8 := by decide
  rw [hr] at hb0
  rw [hm] at hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) disp.toUInt32 hb3 hb4 hb5 hb6
  trjitt_x86_decode

/-- `lea rax, [rip + ..]` of image offset `tgt`. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.leaRax (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    (tgt : Nat) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((leaRipRel rax (rel32Disp (k + 7) tgt)).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 7) (g.set rax (a.codeBase.add tgt)) F) := by
  have hc' := h.code z hc
  have hsz : k + 7 ≤ img.size := by have := hc.1; rw [List.length_map] at this; exact this
  have hkt := rel_exact z hsz ht
  refine h.reg fun mem vec cf zf is => ?_
  generalize rel32Disp (k + 7) tgt = disp at hc' hkt
  generalize s0.cpu.pkru = pk at is ⊢
  generalize s0.cpu.rflags.df = df at is ⊢
  kit_open is
  rw [← hrip] at hc'
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  have hn : Addr.add s.cpu.rip 7 = Addr.add a.codeBase (k + 7) := rip_step hrip rfl
  rw [← hn] at hkt
  refine ExecSteps.one_of_bytesAt htf hc' (fun f => decode_leaRip_rax prof.feat f disp) ?_
  dsimp only [ZellicX86.exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨_, _, _, hn, ?_, rfl, rfl, rfl, rfl, by simp [htf], by simp [hac], rfl, rfl, hss⟩⟩
  rw [← hkt]
  simp [hsext, rax]

/-! ## Flag tests -/

theorem flag_mode_a {m : BitVec 64} (h : g.get r8 = m) :
    FlagInsn prof (alu64ri32 .cmp r8 1) g .a (decide (1 < m.toNat)) := by
  intro s htf hG hb
  refine (step_cmp64ri32 prof s r8 1 htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  rw [h'.flags, hG, h]
  have e1 : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide
  have e2 : (m - 1#64 == 0#64) = decide (m.toNat = 1) := by
    by_cases hm : m = 1#64
    · subst hm; rfl
    · have : m.toNat ≠ 1 := fun h => hm (BitVec.eq_of_toNat_eq h)
      simp only [this, decide_false, beq_eq_false_iff_ne]
      intro h0
      refine hm ?_
      have h3 : m - 1#64 + 1#64 = 0#64 + 1#64 := by rw [h0]
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h3
  rw [e1]
  show (!(decide (m.toNat < 1 + 0) || (m - 1#64 == 0#64))) = _
  rw [e2]
  by_cases h1 : 1 < m.toNat
  · rw [decide_eq_true h1, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · by_cases h2 : m.toNat = 1
    · rw [decide_eq_false h1, decide_eq_true h2, Bool.or_true]; rfl
    · rw [decide_eq_false h1, decide_eq_true (show m.toNat < 1 + 0 by omega)]; rfl

theorem flag_mode_be {m : BitVec 64} (h : g.get r8 = m) :
    FlagInsn prof (alu64ri32 .cmp r8 1) g .be (decide (m.toNat ≤ 1)) := by
  intro s htf hG hb
  refine (flag_mode_a (prof := prof) h s htf hG hb).mono fun s' h' => ⟨h'.base, ?_⟩
  have h1 : (!(s'.cpu.rflags.cf || s'.cpu.rflags.zf)) = decide (1 < m.toNat) := h'.flags
  show (s'.cpu.rflags.cf || s'.cpu.rflags.zf) = _
  rw [← Bool.not_not (s'.cpu.rflags.cf || s'.cpu.rflags.zf), h1]
  by_cases h2 : 1 < m.toNat
  · simp [h2]
  · simp [h2, Nat.le_of_not_lt h2]

theorem flag_mode_e {m : BitVec 64} (h : g.get r8 = m) :
    FlagInsn prof (alu64ri32 .cmp r8 1) g .e (m == 1#64) := by
  intro s htf hG hb
  refine (step_cmp64ri32 prof s r8 1 htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  rw [h'.flags]
  show (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_sub, hG, h]
  rfl

theorem flag_cu {v : Int64} (h : g.get r15 = v.toBitVec) :
    FlagInsn prof (test64rr r15 r15) g .le (decide (v ≤ 0)) := by
  intro s htf hG hb
  refine (step_test64rr prof s r15 r15 htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  obtain ⟨af, hf⟩ := h'.flags
  rw [hf, hG, h]
  refine (X64Lazy.rflags_cond_le_test_self _ _ af).trans ?_
  rw [decide_eq_decide, Int64.le_iff_toInt_le, Int64.toInt_zero]
  rfl

/-- `test r, r` on a byte: zero or not. -/
theorem flag_opc_e {t : UInt8} (h : g.get r10 = BitVec.ofNat 64 t.toNat) :
    FlagInsn prof (test32rr r10 r10) g .e (t == 0) := by
  intro s htf hG hb
  refine (step_test32rr prof s r10 r10 htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  obtain ⟨af, hf⟩ := h'.flags
  rw [hf]
  show (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, BitVec.and_self, hG, h]
  have e : (BitVec.ofNat 64 t.toNat).setWidth 32 = BitVec.ofNat 32 t.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := t.toNat_lt; omega
  rw [e]
  have := t.toNat_lt
  by_cases h0 : t = 0
  · subst h0; rfl
  · have h1 : t.toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.mp h)
    rw [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne]
    intro h2
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    exact h1 (by change t.toNat % 2 ^ 32 = 0 at this; omega)

theorem flag_opc_ne {t : UInt8} (h : g.get r10 = BitVec.ofNat 64 t.toNat) :
    FlagInsn prof (test32rr r10 r10) g .ne (t != 0) := by
  intro s htf hG hb
  refine (flag_opc_e (prof := prof) h s htf hG hb).mono fun s' h' => ⟨h'.base, ?_⟩
  have h1 : s'.cpu.rflags.zf = (t == 0) := h'.flags
  show (!s'.cpu.rflags.zf) = _
  rw [h1]; rfl

/-! ## Fetch -/

/-- A reference to dictionary word `i` at image offset `p`; the next one is at `p'`. -/
def RefAt (img : ByteArray) (p i p' : Nat) : Prop :=
  (i < 65535 ∧ CodeBuf.SliceAt img p ((toBytesLE (BitVec.ofNat 16 i) 2).map byteToU8) ∧ p' = p + 2) ∨
  (i < 2 ^ 32 ∧ CodeBuf.SliceAt img p ((toBytesLE (65535#16) 2).map byteToU8) ∧
    CodeBuf.SliceAt img (p + 2) ((toBytesLE (BitVec.ofNat 32 i) 4).map byteToU8) ∧ p' = p + 6)

theorem flag_esc {v : BitVec 16} (h : g.get rax = v.setWidth 64) :
    FlagInsn prof (alu32ri32 .cmp rax 65535) g .ne (v != 65535#16) := by
  intro s htf hG hb
  refine (step_cmp32ri32 prof s rax _ htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  rw [h'.flags]
  show (Rflags.arith _ _ _ _ _).cond 5 = _
  rw [rflags_cond_ne_sub, hG, h]
  have e2 : (65535 : Int32).toBitVec = 65535#32 := by decide
  rw [e2]
  by_cases he : v = 65535#16
  · subst he; decide
  · have h1 : (v != 65535#16) = true := by simpa using he
    rw [h1]
    simp only [bne_iff_ne, ne_eq]
    intro h2
    refine he (BitVec.eq_of_toNat_eq ?_)
    have h3 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h3
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    omega

theorem two64 : (2 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 2 := by decide
theorem four64 : (4 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 4 := by decide
theorem add0 (x : BitVec 64) : x + (0 : Int32).toBitVec.signExtend 64 = x := by
  rw [show (0 : Int32).toBitVec.signExtend 64 = 0#64 by decide, BitVec.add_zero]

/-- **Fetch.** From the loop head with the stream pointer in `rdi` to the word address in `rdx`. -/
theorem fetch_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) {n : Nat} {pool : UInt32}
    (h : CS a lo hi c s0 (off (lid n 0)) g F s) (hF : ItemsAt img off (off (lid n 0)) (fetchItems n))
    (h27 : off (lid n 27) = off (lid n 0) + itemsLen (fetchItems n))
    (hI : ItemsAt img off (off (lid n 27)) (indexItems pool))
    (h26 : off (lid n 26) = off (lid n 27) + itemsLen (indexItems pool)) (hin : off (lid n 27) < img.size)
    (hpool : off pool < img.size) {p i p' : Nat} (hrdi : g.rdi = a.codeBase.add p) (hr : RefAt img p i p') :
    ExecReach prof s (CS a lo hi c s0 (off (lid n 26)) { g with
      rax := BitVec.ofNat 64 i, rdi := a.codeBase.add p', rdx := a.codeBase.add (off pool + 8 * i) } F) := by
  have idx : ∀ (s1 : State), CS a lo hi c s0 (off (lid n 27)) { g with rax := BitVec.ofNat 64 i, rdi := a.codeBase.add p' } F s1 →
      ExecReach prof s1 (CS a lo hi c s0 (off (lid n 26)) { g with
        rax := BitVec.ofNat 64 i, rdi := a.codeBase.add p', rdx := a.codeBase.add (off pool + 8 * i) } F) := by
    intro s1 h1
    obtain ⟨i1, i2, -⟩ := hI
    krun h1.leaRip z rdx (Or.inl rfl) (off pool) hpool i1 => s2 h2
    krun h2.leaSib z rdx rdx rax ⟨3, by decide⟩ 0 (by decide) i2 => s3 h3
    rw [addr_index _ _ _ _ _ (by decide)] at h3
    exact ExecReach.refl (h3.cast (by rw [h26]; unfold indexItems; klen) rfl fun _ hf => hf)
  unfold fetchItems at hF
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hF
  have dis : ∃ v : BitVec 16, CodeBuf.SliceAt img p ((toBytesLE v 2).map byteToU8) ∧
      ((v ≠ 65535#16 ∧ v.setWidth 64 = BitVec.ofNat 64 i ∧ p' = p + 2) ∨
        (v = 65535#16 ∧ i < 2 ^ 32 ∧ CodeBuf.SliceAt img (p + 2) ((toBytesLE (BitVec.ofNat 32 i) 4).map byteToU8) ∧
          p' = p + 6)) := by
    rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨_, h2, Or.inl ⟨fun e => ?_, ?_, h3⟩⟩
      · have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this; omega
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · exact ⟨_, h2, Or.inr ⟨rfl, h1, h3, h4⟩⟩
  obtain ⟨v, hv, hd⟩ := dis
  krun h.loadImg16 z hR rax rdi 0 p v hv (by rw [add0]; exact hrdi) c1 => s1 h1
  krun h1.addri z rdi 2 c2 => s2 h2
  rw [two64, hrdi] at h2
  have e2 : a.codeBase.add p + BitVec.ofNat 64 2 = a.codeBase.add (p + 2) := addr_add_add _ _ _
  rw [e2] at h2
  rcases hd with ⟨hne, hi, hp'⟩ | ⟨he, hi, hv2, hp'⟩
  · have f := flag_esc (prof := prof) (g := { g with rax := v.setWidth 64, rdi := a.codeBase.add (p + 2) }) (v := v) rfl
    rw [show (v != 65535#16) = true by simpa using hne] at f
    refine ExecReach.trans (ExecReach.of_steps (h2.testT z f hin ⟨c3, c4, trivial⟩)) fun s3 h3 => ?_
    exact idx s3 (h3.cast rfl (by rw [hi, hp']) fun _ hf => hf)
  · have f := flag_esc (prof := prof) (g := { g with rax := v.setWidth 64, rdi := a.codeBase.add (p + 2) }) (v := v) rfl
    rw [show (v != 65535#16) = false by simpa using he] at f
    refine ExecReach.trans (ExecReach.of_steps (h2.testF z f hin ⟨c3, c4, trivial⟩)) fun s3 h3 => ?_
    krun h3.loadImg32 z hR rax rdi 0 (p + 2) _ hv2 (add0 _) c5 => s4 h4
    krun h4.addri z rdi 4 c6 => s5 h5
    have e4 : a.codeBase.add (p + 2) + BitVec.ofNat 64 4 = a.codeBase.add (p + 2 + 4) := addr_add_add _ _ _
    rw [four64, e4] at h5
    refine idx s5 (h5.cast ?_ ?_ fun _ hf => hf)
    · rw [h27]; unfold fetchItems; klen
    · rw [hp']
      have : (BitVec.ofNat 32 i).setWidth 64 = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [this]

#trjitt_verify_axioms fetch_run

/-! ## Meter -/

/-- The pieces between the word label and the decoder. -/
structure MeterCode (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (mid : Bool) : Prop where
  meter  : ItemsAt img off (off (lid n 26)) (meterItems n mid)
  charge : ItemsAt img off (off (lid n 1)) (chargeItems n)
  deopt  : ItemsAt img off (off (lid n 2)) (deoptItems n)
  dec    : off (lid n 3) = off (lid n 2) + itemsLen (deoptItems n)
  in1    : off (lid n 1) < img.size
  in2    : off (lid n 2) < img.size
  in3    : off (lid n 3) < img.size
  in9    : off (lid n 9) < img.size
  in10   : off (lid n 10) < img.size
  in17   : mid = true → off (lid n 17) < img.size

/-- What the meter block does for opcode byte `op`: `m` is the mode word, `v` the meter in `r15`. A
    funded instruction is charged; an empty budget halts; the end mark ends an out-of-compute run,
    returns from a deopt run and goes to the pc dispatch in a mid-block entry. -/
def meterNext (n : Nat) (m : BitVec 64) (v : Int64) (op : UInt8) (g : Gprs) : UInt32 × Gprs :=
  if 1 < m.toNat then
    if op = 0 then (lid n 9, g) else (lid n 3, { g with r9 := g.r9 - 1#64 })
  else if v ≤ 0 then (lid n 10, g)
  else if op = 0 then (if m = 0#64 then (lid n 10, g) else (lid n 17, g))
  else (lid n 3, { g with r15 := g.r15 - 1#64 })

theorem meter_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) {n : Nat} {mid : Bool}
    (M : MeterCode img off n mid) (h : CS a lo hi c s0 (off (lid n 26)) g F s) {m : BitVec 64} {v : Int64} {op : UInt8}
    {q : Nat} (h8 : g.r8 = m) (h15 : 1 < m.toNat ∨ g.r15 = v.toBitVec) (hrdx : g.rdx = a.codeBase.add q)
    (hop : CodeBuf.SliceAt img q [op]) (hmid : mid = false → m ≠ 1#64) :
    ExecReach prof s (fun s' => let r := meterNext n m v op { g with r10 := BitVec.ofNat 64 op.toNat }
      CS a lo hi c s0 (off r.1) r.2 F s') := by
  have hM := M.meter
  unfold meterItems at hM
  obtain ⟨hM, hT⟩ := itemsAt_append.mp hM
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hM
  have hop' : CodeBuf.SliceAt img q ([op.toBitVec].map byteToU8) := by
    have : [op.toBitVec].map byteToU8 = [op] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]; rfl
    rw [this]; exact hop
  krun h.loadImg8 z hR r10 rdx 0 q op.toBitVec hop' (by rw [add0]; exact hrdx) c1 => s1 h1
  have e10 : op.toBitVec.setWidth 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
  rw [e10] at h1
  generalize hg1 : ({ g with r10 := BitVec.ofNat 64 op.toNat } : Gprs) = g1
  have h1' : CS a lo hi c s0 _ g1 F s1 := h1.cast rfl hg1 fun _ hf => hf
  have g8 : g1.get r8 = m := by rw [← hg1]; exact h8
  have g10 : g1.get r10 = BitVec.ofNat 64 op.toNat := by rw [← hg1]; rfl
  have fa := flag_mode_a (prof := prof) g8
  unfold meterNext
  dsimp only
  by_cases hm : 1 < m.toNat
  · -- deopt
    rw [decide_eq_true hm] at fa
    rw [ite_eq_left hm]
    refine ExecReach.trans (ExecReach.of_steps (h1'.testT z fa M.in2 ⟨c2, c3, trivial⟩)) fun s2 h2 => ?_
    have hD := M.deopt
    unfold deoptItems at hD
    obtain ⟨d1, d2, d3, -⟩ := hD
    have fe := flag_opc_e (prof := prof) g10
    by_cases h0 : op = 0
    · rw [show (op == 0) = true by simpa using h0] at fe
      rw [ite_eq_left h0]
      exact ExecReach.of_steps (h2.testT z fe M.in9 ⟨d1, d2, trivial⟩)
    · rw [show (op == 0) = false by simpa using h0] at fe
      rw [ite_eq_right h0]
      refine ExecReach.trans (ExecReach.of_steps (h2.testF z fe M.in9 ⟨d1, d2, trivial⟩)) fun s3 h3 => ?_
      krun h3.subri z r9 1 d3 => s4 h4
      exact ExecReach.refl (h4.cast (by rw [M.dec]; unfold deoptItems; klen) rfl fun _ hf => hf)
  rw [decide_eq_false hm] at fa
  rw [ite_eq_right hm]
  refine ExecReach.trans (ExecReach.of_steps (h1'.testF z fa M.in2 ⟨c2, c3, trivial⟩)) fun s2 h2 => ?_
  have g15 : g1.get r15 = v.toBitVec := by rw [← hg1]; exact h15.resolve_left hm
  have fc := flag_cu (prof := prof) g15
  by_cases hv : v ≤ 0
  · rw [decide_eq_true hv] at fc
    rw [ite_eq_left hv]
    exact ExecReach.of_steps (h2.testT z fc M.in10 ⟨c4, c5, trivial⟩)
  rw [decide_eq_false hv] at fc
  rw [ite_eq_right hv]
  refine ExecReach.trans (ExecReach.of_steps (h2.testF z fc M.in10 ⟨c4, c5, trivial⟩)) fun s3 h3 => ?_
  have fn := flag_opc_ne (prof := prof) g10
  by_cases h0 : op = 0
  · rw [show (op != 0) = false by simpa using h0] at fn
    rw [ite_eq_left h0]
    refine ExecReach.trans (ExecReach.of_steps (h3.testF z fn M.in1 ⟨c6, c7, trivial⟩)) fun s4 h4 => ?_
    have hT' : ItemsAt img off _ _ := hT
    rw [show itemsLen [Item.ins (movzx8rm r10 rdx 0), .ins (alu64ri32 .cmp r8 1), jc .a (lid n 2),
      .ins (test64rr x64Cu x64Cu), jc .le (lid n 10), .ins (test32rr r10 r10), jc .ne (lid n 1)] =
      (movzx8rm r10 rdx 0).length + (alu64ri32 .cmp r8 1).length + 6 + (test64rr r15 r15).length + 6 +
        (test32rr r10 r10).length + 6 by simp [itemsLen, Item.len, x64Cu]; omega] at hT'
    simp only [← Nat.add_assoc] at hT'
    cases mid with
    | false =>
      have hm0 : m = 0#64 := by
        have h1 := hmid rfl
        apply BitVec.eq_of_toNat_eq
        have : m.toNat ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq e)
        show m.toNat = 0; omega
      rw [ite_eq_left hm0]
      exact ExecReach.of_steps (h4.goto z M.in10 hT')
    | true =>
      obtain ⟨t1, t2, t3⟩ := hT'
      by_cases hm0 : m = 0#64
      · rw [ite_eq_left hm0]
        exact ExecReach.of_steps ((h4.testJe z r8 _ M.in10 t1 t2).mono fun s5 h5 =>
          h5.cast (ite_eq_left (g8.trans hm0)) rfl fun _ hf => hf)
      · rw [ite_eq_right hm0]
        refine ExecReach.trans (ExecReach.of_steps (h4.testJe z r8 _ M.in10 t1 t2)) fun s5 h5 => ?_
        rw [ite_eq_right (fun e => hm0 (g8.symm.trans e))] at h5
        exact ExecReach.of_steps (h5.goto z (M.in17 rfl) t3)
  · rw [show (op != 0) = true by simpa using h0] at fn
    rw [ite_eq_right h0]
    refine ExecReach.trans (ExecReach.of_steps (h3.testT z fn M.in1 ⟨c6, c7, trivial⟩)) fun s4 h4 => ?_
    have hC := M.charge
    unfold chargeItems at hC
    obtain ⟨d1, d2⟩ := hC
    refine ExecReach.step (h4.subri z r15 1 d1) fun s5 h5 => ?_
    exact ExecReach.of_steps (h5.goto z M.in3 d2)

#trjitt_verify_axioms meter_run

/-! ## Decode -/

/-- One dictionary word at image offset `q`, field by field. -/
structure WordAt (img : ByteArray) (q : Nat) (f : Fields) : Prop where
  opc  : CodeBuf.SliceAt img q [f.opc]
  regs : CodeBuf.SliceAt img (q + 1) [f.dst ||| f.src <<< 4]
  off  : CodeBuf.SliceAt img (q + 2) ((toBytesLE f.off.toBitVec 2).map byteToU8)
  imm  : CodeBuf.SliceAt img (q + 4) ((toBytesLE f.imm.toBitVec 4).map byteToU8)
  dst  : f.dst.toNat < 16
  src  : f.src.toNat < 16

theorem slice_one {q : Nat} {v : UInt8} (h : CodeBuf.SliceAt img q [v]) :
    CodeBuf.SliceAt img q ([v.toBitVec].map byteToU8) := by
  have : [v.toBitVec].map byteToU8 = [v] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]; rfl
  rw [this]; exact h

theorem u8_wide (v : UInt8) : v.toBitVec.setWidth 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

theorem u8_wide32 (v : UInt8) : (BitVec.ofNat 64 v.toNat).setWidth 32 = BitVec.ofNat 32 v.toNat := by
  have := v.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem nibbles : ∀ d s : Fin 16,
    ((BitVec.ofNat 32 (UInt8.ofNat d.val ||| UInt8.ofNat s.val <<< 4).toNat) &&& (0x0F : Int32).toBitVec).setWidth 64 =
      BitVec.ofNat 64 d.val ∧
    ((BitVec.ofNat 32 (UInt8.ofNat d.val ||| UInt8.ofNat s.val <<< 4).toNat) >>> (4 : UInt8).toNat).setWidth 64 =
      BitVec.ofNat 64 s.val := by decide +kernel

theorem opc_tag (op : UInt8) : ((BitVec.ofNat 32 op.toNat) &&& (0x3F : Int32).toBitVec).setWidth 64 =
    BitVec.ofNat 64 (op &&& coldOpcMask).toNat := by
  have h : ∀ v : BitVec 8, ((BitVec.ofNat 32 v.toNat) &&& (0x3F : Int32).toBitVec).setWidth 64 =
      BitVec.ofNat 64 (v &&& 0x3F#8).toNat := by decide +kernel
  exact h op.toBitVec

theorem form_bit (op : UInt8) : ((BitVec.ofNat 64 op.toNat).setWidth 32 &&& (0x80 : UInt32).toBitVec == 0) =
    ((op &&& coldFlagReg) == 0) := by
  have e : ∀ v : BitVec 8, ((BitVec.ofNat 64 v.toNat).setWidth 32 &&& (0x80 : UInt32).toBitVec == 0) =
      (v &&& 0x80#8 == 0#8) := by decide +kernel
  refine (e op.toBitVec).trans ?_
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro hh; exact UInt8.eq_of_toBitVec_eq hh
  · intro hh; exact congrArg UInt8.toBitVec hh

theorem flag_reg {op : UInt8} (h : g.get r10 = BitVec.ofNat 64 op.toNat) :
    FlagInsn prof (test32ri32 r10 0x80) g .e ((op &&& coldFlagReg) == 0) := by
  have f := flag_form (prof := prof) h
  rw [form_bit] at f
  exact f

theorem flag_sext {op : UInt8} (h : g.get r10 = BitVec.ofNat 64 op.toNat) :
    FlagInsn prof (test32ri32 r10 0x40) g .e ((op &&& coldFlagSext) == 0) := by
  intro s htf hG hb
  refine (step_test32ri32 prof s r10 _ htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  obtain ⟨af, hf⟩ := h'.flags
  rw [hf]
  show (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, hG, h]
  have e : ∀ v : BitVec 8, ((BitVec.ofNat 64 v.toNat).setWidth 32 &&& (0x40 : UInt32).toBitVec == 0) =
      (v &&& 0x40#8 == 0#8) := by decide +kernel
  refine (e op.toBitVec).trans ?_
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro hh; exact UInt8.eq_of_toBitVec_eq hh
  · intro hh; exact congrArg UInt8.toBitVec hh

/-- Guest register `i` is in the context. -/
def RegFacts (R : Nat → UInt64) (F : List Fact) : Prop := ∀ i, i < 11 → Fact.w64 (.ctx (8 * i)) (R i).toBitVec ∈ F

theorem ctx_reg (i : Nat) : a.ctx + BitVec.ofNat 64 i * BitVec.ofNat 64 (2 ^ (3 : Fin 4).val) +
    (0 : Int32).toBitVec.signExtend 64 = (Loc.ctx (8 * i)).addr a := by
  rw [add0, ← BitVec.ofNat_mul]
  show _ = a.ctx.add (8 * i)
  rw [Nat.mul_comm]; rfl

/-- The decoder's pieces. -/
structure DecodeCode (img : ByteArray) (off : UInt32 → Nat) (n : Nat) : Prop where
  dec : ItemsAt img off (off (lid n 3)) (decodeItems n)
  l4  : off (lid n 4) = off (lid n 3) + itemsLen (decodeItems n)
  imm : ItemsAt img off (off (lid n 4)) [.ins (movsxd r13 r14)]
  l5  : off (lid n 5) = off (lid n 4) + (movsxd r13 r14).length
  tag : ItemsAt img off (off (lid n 5)) [.ins (mov32rr rax r10), .ins (alu32ri32 .and rax 0x3F)]
  in4 : off (lid n 4) < img.size
  in5 : off (lid n 5) < img.size

/-- The second operand. -/
def rhsOf (R : Nat → UInt64) (f : Fields) : UInt64 :=
  if (f.opc &&& coldFlagReg) == 0 then sext32To64 (Int32.ofUInt32 f.imm) else R f.src.toNat

/-- The registers behind the decoder. -/
def decoded (g : Gprs) (R : Nat → UInt64) (f : Fields) : Gprs :=
  { g with
    rax := BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat
    rcx := BitVec.ofNat 64 f.src.toNat
    rbp := f.off.toBitVec.signExtend 64
    r11 := BitVec.ofNat 64 f.dst.toNat
    r12 := (R f.dst.toNat).toBitVec
    r13 := (rhsOf R f).toBitVec
    r14 := f.imm.toBitVec.setWidth 64 }

theorem decode_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) {n : Nat}
    (D : DecodeCode img off n) (h : CS a lo hi c s0 (off (lid n 3)) g F s) {f : Fields} {q : Nat} {R : Nat → UInt64}
    (hW : WordAt img q f) (hF : RegFacts R F) (hrdx : g.rdx = a.codeBase.add q) (hrbx : g.rbx = a.ctx)
    (h10 : g.r10 = BitVec.ofNat 64 f.opc.toNat) (hd : f.dst.toNat < 11)
    (hs : (f.opc &&& coldFlagReg) ≠ 0 → f.src.toNat < 11) :
    ExecReach prof s (CS a lo hi c s0 (off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length)
      (decoded g R f) F) := by
  have hdec := D.dec
  unfold decodeItems at hdec
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -⟩ := hdec
  have o1 : (1 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 1 := by decide
  have nib := nibbles ⟨f.dst.toNat, hW.dst⟩ ⟨f.src.toNat, hW.src⟩
  have ed : UInt8.ofNat f.dst.toNat = f.dst := by simp
  have es : UInt8.ofNat f.src.toNat = f.src := by simp
  dsimp only at nib
  rw [ed, es] at nib
  krun h.loadImg8 z hR r11 rdx 1 (q + 1) _ (slice_one hW.regs) (by rw [o1]; exact (congrArg (· + _) hrdx).trans (addr_add_add _ _ _)) c1 => s1 h1
  rw [u8_wide] at h1
  krun h1.mov32rr z rcx r11 c2 => s2 h2
  krun h2.and32 z r11 0x0F c3 => s3 h3
  rw [u8_wide32, nib.1] at h3
  krun h3.shr32 z rcx 4 (by decide) (by decide) c4 => s4 h4
  rw [X64ColdOoc.setWidth_round, nib.2] at h4
  krun h4.loadImg16 z hR rax rdx 2 (q + 2) _ hW.off (by rw [two64]; exact (congrArg (· + _) hrdx).trans (addr_add_add _ _ _)) c5 => s5 h5
  krun h5.movsx16 z rbp rax c6 => s6 h6
  have e16 : ∀ w : BitVec 16, (w.setWidth 64).setWidth 16 = w := fun w => by
    apply BitVec.eq_of_toNat_eq; have := w.isLt; simp only [BitVec.toNat_setWidth]; omega
  rw [e16] at h6
  krun h6.loadImg32 z hR r14 rdx 4 (q + 4) _ hW.imm (by rw [four64]; exact (congrArg (· + _) hrdx).trans (addr_add_add _ _ _)) c7 => s7 h7
  krun h7.loadSib z r12 rbx r11 ⟨3, by decide⟩ (.ctx (8 * f.dst.toNat)) _ (by decide) (hF _ hd) (by
    show g.rbx + _ + _ = _; rw [hrbx]; exact ctx_reg _) c8 => s8 h8
  -- the common tail
  have fin : ∀ (s9 : State) (v : BitVec 64) (r : BitVec 64),
      CS a lo hi c s0 (off (lid n 5)) { decoded g R f with rax := r, r13 := v } F s9 → v = (rhsOf R f).toBitVec →
      ExecReach prof s9 (CS a lo hi c s0 (off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length)
        (decoded g R f) F) := by
    intro s9 v r h9 hv
    subst hv
    obtain ⟨t1, t2, -⟩ := D.tag
    unfold decoded at h9 ⊢
    krun h9.mov32rr z rax r10 t1 => sa ha
    krun ha.and32 z rax 0x3F t2 => sb hb
    rw [h10, X64ColdOoc.setWidth_round, u8_wide32, opc_tag] at hb
    exact ExecReach.refl (hb.cast rfl (by rw [h10]) fun _ hf => hf)
  have fr : ∀ g' : Gprs, g'.get r10 = BitVec.ofNat 64 f.opc.toNat →
      FlagInsn prof (test32ri32 r10 0x80) g' .e ((f.opc &&& coldFlagReg) == 0) := fun g' h' => flag_reg h'
  cases hreg : (f.opc &&& coldFlagReg) == 0 with
  | true =>
    rw [hreg] at fr
    refine ExecReach.trans (ExecReach.of_steps (h8.testT z (fr _ h10) D.in4 ⟨c9, c10, trivial⟩)) fun s9 h9 => ?_
    krun h9.movsxd z r13 r14 D.imm.1 => sa ha
    refine fin sa _ _ (ha.cast (by rw [D.l5]; rfl) rfl fun _ hf => hf) ?_
    rw [X64ColdOoc.setWidth_round]
    unfold rhsOf
    rw [hreg, ite_eq_left rfl, sext32To64_toBitVec]
    rfl
  | false =>
    rw [hreg] at fr
    refine ExecReach.trans (ExecReach.of_steps (h8.testF z (fr _ h10) D.in4 ⟨c9, c10, trivial⟩)) fun s9 h9 => ?_
    have hs' := hs (by simpa using hreg)
    krun h9.loadSib z r13 rbx rcx ⟨3, by decide⟩ (.ctx (8 * f.src.toNat)) _ (by decide) (hF _ hs') (by
      show g.rbx + _ + _ = _; rw [hrbx]; exact ctx_reg _) c11 => sa ha
    refine ExecReach.trans (ExecReach.of_steps (ha.goto z D.in5 ⟨c12, trivial⟩)) fun sb hb => ?_
    refine fin sb _ _ (hb.cast rfl rfl fun _ hf => hf) ?_
    unfold rhsOf
    rw [hreg, ite_eq_right (by decide)]

#trjitt_verify_axioms decode_run

/-! ## Store-back -/

/-- The pieces behind the dispatch. -/
structure NextCode (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (mid : Bool) : Prop where
  ext  : ItemsAt img off (off (lid n 6)) [.ins (test32ri32 r10 0x40), jc .e (lid n 7), .ins (movsxd r12 r12)]
  l7   : off (lid n 7) = off (lid n 6) + (test32ri32 r10 0x40).length + 6 + (movsxd r12 r12).length
  back : ItemsAt img off (off (lid n 7)) [.ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0), .ins (mov64mr rdx 0 r12)]
  l8   : off (lid n 8) = off (lid n 7) + (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0).length + (mov64mr rdx 0 r12).length
  step : ItemsAt img off (off (lid n 8)) [.ins (alu64ri32 .add rsi 1)]
  l28  : off (lid n 28) = off (lid n 8) + (alu64ri32 .add rsi 1).length
  go   : ItemsAt img off (off (lid n 28)) ((if mid then [.ins (alu64ri32 .cmp r8 1), jc .e (lid n 17)] else []) ++ [jm (lid n 0)])
  in0  : off (lid n 0) < img.size
  in7  : off (lid n 7) < img.size
  in17 : mid = true → off (lid n 17) < img.size

/-- The optional sign extension of a 32-bit result. -/
theorem sext_run (z : RunIn prof a img hi s0) {n : Nat} {mid : Bool} (N : NextCode img off n mid)
    (h : CS a lo hi c s0 (off (lid n 6)) g F s) {op : UInt8} {v : UInt64} (h10 : g.r10 = BitVec.ofNat 64 op.toNat)
    (hv : g.r12 = v.toBitVec) :
    ExecReach prof s (CS a lo hi c s0 (off (lid n 7))
      { g with r12 := (sextIf ((op &&& coldFlagSext) != 0) v).toBitVec } F) := by
  obtain ⟨c1, c2, c3, -⟩ := N.ext
  have f := flag_sext (prof := prof) (g := g) h10
  cases hs : (op &&& coldFlagSext) == 0 with
  | true =>
    rw [hs] at f
    refine ExecReach.of_steps ((h.testT z f N.in7 ⟨c1, c2, trivial⟩).mono fun s1 h1 => h1.cast rfl ?_ fun _ hf => hf)
    simp only [bne, hs, sextIf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hv]
  | false =>
    rw [hs] at f
    refine ExecReach.trans (ExecReach.of_steps (h.testF z f N.in7 ⟨c1, c2, trivial⟩)) fun s1 h1 => ?_
    krun h1.movsxd z r12 r12 c3 => s2 h2
    refine ExecReach.refl (h2.cast (by rw [N.l7]; rfl) ?_ fun _ hf => hf)
    simp only [bne, hs, sextIf, Bool.not_false, ↓reduceIte, hv]
    rw [sext32To64_toBitVec]
    rfl

/-- The facts that do not speak of `ctx.regs[d]`. -/
def Off (d : Nat) (F : List Fact) : List Fact := F.filter fun f => match f.loc with
  | .ctx o => decide (o + f.len ≤ 8 * d ∨ 8 * d + 8 ≤ o)
  | .stk _ => true

theorem clear_off (d : Nat) (F : List Fact) : Clear 8 (.ctx (8 * d)) (Off d F) := by
  intro f hf
  have h := (List.mem_filter.mp hf).2
  unfold Loc.Apart
  cases hl : f.loc with
  | stk o => trivial
  | ctx o =>
    rw [hl] at h
    simpa using h

/-- Store the result and step to the next slot. -/
theorem store_run (z : RunIn prof a img hi s0) (hc : c = true) {n : Nat} {mid : Bool} (N : NextCode img off n mid)
    (h : CS a lo hi c s0 (off (lid n 7)) g F s) {d : Nat} (hd : d < 11) (h11 : g.r11 = BitVec.ofNat 64 d)
    (hrbx : g.rbx = a.ctx) :
    ExecReach prof s (CS a lo hi c s0 (off (lid n 8)) { g with rdx := a.ctx.add (8 * d) }
      (.w64 (.ctx (8 * d)) g.r12 :: Off d F)) := by
  obtain ⟨c1, c2, -⟩ := N.back
  krun h.leaSib z rdx rbx r11 ⟨3, by decide⟩ 0 (by decide) c1 => s1 h1
  have e3 : a.ctx + BitVec.ofNat 64 d * BitVec.ofNat 64 (2 ^ 3) + (0 : Int32).toBitVec.signExtend 64 = a.ctx.add (8 * d) :=
    ctx_reg d
  rw [hrbx, h11, e3] at h1
  have h2 := h1.cast (F' := Off d F) rfl rfl fun f hf => (List.mem_filter.mp hf).1
  krun h2.store z rdx 0 r12 (.ctx (8 * d)) (by show _ ≤ 2328; omega) ⟨hc, Or.inl (by omega)⟩ (clear_off d F)
    (add0 _) c2 => s3 h3
  exact ExecReach.refl (h3.cast N.l8.symm (by rw [hrbx, h11]) fun _ hf => hf)

theorem next_run (z : RunIn prof a img hi s0) {n : Nat} {mid : Bool} (N : NextCode img off n mid)
    (h : CS a lo hi c s0 (off (lid n 8)) g F s) :
    ExecReach prof s (CS a lo hi c s0 (off (lid n 28)) { g with rsi := g.rsi + 1#64 } F) := by
  refine ExecReach.of_steps ((h.addri z rsi 1 N.step.1).mono fun s1 h1 => h1.cast N.l28.symm rfl fun _ hf => hf)

/-- Back to the loop, or to the pc dispatch in a mid-block entry. -/
theorem again_run (z : RunIn prof a img hi s0) {n : Nat} {mid : Bool} (N : NextCode img off n mid)
    (h : CS a lo hi c s0 (off (lid n 28)) g F s) (hmid : mid = false → g.r8 ≠ 1#64) :
    ExecReach prof s (CS a lo hi c s0 (if g.r8 = 1#64 then off (lid n 17) else off (lid n 0)) g F) := by
  have hg := N.go
  cases mid with
  | false =>
    rw [ite_eq_right (hmid rfl)]
    exact ExecReach.of_steps (h.goto z N.in0 hg)
  | true =>
    have f := flag_mode_e (prof := prof) (g := g) (m := g.r8) rfl
    obtain ⟨c1, c2, c3⟩ := hg
    by_cases h1 : g.r8 = 1#64
    · rw [show (g.r8 == 1#64) = true by simpa using h1] at f
      rw [ite_eq_left h1]
      exact ExecReach.of_steps (h.testT z f (N.in17 rfl) ⟨c1, c2, trivial⟩)
    · rw [show (g.r8 == 1#64) = false by simpa using h1] at f
      rw [ite_eq_right h1]
      refine ExecReach.trans (ExecReach.of_steps (h.testF z f (N.in17 rfl) ⟨c1, c2, trivial⟩)) fun s1 h2 => ?_
      exact ExecReach.of_steps (h2.goto z N.in0 c3)

#trjitt_verify_axioms sext_run
#trjitt_verify_axioms store_run
#trjitt_verify_axioms again_run

end

end Trjitt.Backend.X64ColdSim
