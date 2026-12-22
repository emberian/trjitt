import Trjitt.AxiomGate
import Trjitt.Backend.X64LazySteps

/-!
# CU metering of lazily emitted x86-64 code over `ZellicX86`

`X64Lazy.debitBlock` charges a whole block on entry; an underfunded block restores the
meter and re-enters through the slow resolver, whose fragments charge one instruction at a
time. The theorems here execute those exact byte sequences on the ISA model.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard
open X64IsaLemmas X64Emit X64EmitOps

/-! ## Composition of register-only steps -/

theorem RegStep.trans {s s1 s2 : State} {r1 r2 : Addr} {g1 g2 : Gprs}
    (h1 : RegStep s s1 r1 g1) (h2 : RegStep s1 s2 r2 g2) : RegStep s s2 r2 g2 :=
  ⟨h2.proc.trans h1.proc, h2.thread.trans h1.thread, h2.pkru.trans h1.pkru, h2.rip, h2.tf,
   h2.ac.trans h1.ac, h2.gpr⟩

theorem RegStep.gpr_eq {s s' : State} {r : Addr} {g g' : Gprs}
    (h : RegStep s s' r g) (he : g = g') : RegStep s s' r g' := he ▸ h

theorem RegStep.rip_eq {s s' : State} {r r' : Addr} {g : Gprs}
    (h : RegStep s s' r g) (he : r = r') : RegStep s s' r' g := he ▸ h

theorem gprs_set_get_self (g : Gprs) (r : ZellicX86.Reg) : g.set r (g.get r) = g := by
  apply gprs_ext
  intro r'
  by_cases h : r = r'
  · subst h; rw [gprs_get_set_self]
  · rw [gprs_get_set_ne _ h]

/-! ## Arithmetic bridges -/

theorem ofNat64_toInt (n : Nat) (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The host meter register holds the guest `Int64` meter bit for bit. -/
theorem int64_sub_nat_toBitVec (cu : Int64) (k : Nat) :
    (cu - Int64.ofInt (k : Int)).toBitVec = cu.toBitVec - BitVec.ofNat 64 k := by
  change cu.toBitVec - BitVec.ofInt 64 (k : Int) = _
  rw [BitVec.ofInt_natCast]

theorem int64_le_zero_iff (cu : Int64) : cu ≤ 0 ↔ cu.toBitVec.toInt ≤ 0 := by
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [Int64.le_iff_toInt_le, h0]
  rfl

theorem rflags_cond_le_test_self (x : BitVec 64) (f : Rflags) (af : Bool) :
    (f.arith (x &&& x) false false af).cond 14 = decide (x.toInt ≤ 0) := by
  have h := rflags_cond_le_sub (by decide : 0 < 64) x 0#64 f
  have hsub : x - 0#64 = x := BitVec.sub_zero x
  have hov : overflowSub x 0#64 x = false := by simp [overflowSub]
  rw [hsub, hov] at h
  have h14 : ∀ (cf af' : Bool),
      (f.arith x cf false af').cond 14 = (f.arith x false false af).cond 14 := by
    intro cf af'; simp [Rflags.cond, Rflags.arith]
  rw [BitVec.and_self, ← h14 (borrowSub x 0#64 false) (auxSub x 0#64 false), h]
  simp

/-! ## Encoding lengths the emitter's hand-written displacements rely on -/

theorem int32_ofNat_toInt (n : Nat) (h : n < 2 ^ 31) : (Int32.ofInt (n : Int)).toInt = (n : Int) :=
  Int32.toInt_ofInt_of_le (by omega) (by omega)

theorem alu64ri32_cu_length (op : X64AluOp) (cost : Nat) (h : cost < 2 ^ 31) :
    (alu64ri32 op x64Cu (Int32.ofInt (cost : Int))).length = if cost < 128 then 4 else 7 := by
  unfold alu64ri32 fitsInt8
  rw [int32_ofNat_toInt cost h]
  by_cases hc : cost < 128
  · have : (-128 : Int) ≤ (cost : Int) ∧ (cost : Int) ≤ 127 := by omega
    simp [hc, this]
  · have h127 : ¬ ((cost : Int) ≤ 127) := by omega
    simp [hc, h127, le32i, le32]

theorem mov32ri_low_length (r : X64Reg) (hr : r.val < 8) (imm : UInt32) :
    (mov32ri r imm).length = 5 := by
  have : ¬ r.val ≥ 8 := by omega
  simp [mov32ri, rexOpt, le32, this]

theorem jccRel8_length (cc : X64Cond) (d : Int8) : (jccRel8 cc d).length = 2 := rfl

theorem test64rr_length (a b : X64Reg) : (test64rr a b).length = 3 := rfl

/-! ## `mov r32, imm32; jmp target` tails -/

/-- A `mov r32, imm32` whose next instruction is a linked `jmp`. -/
structure MovJmpLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (r : X64Reg) (imm : UInt32) (off : Nat) (tgt : Addr) : Prop where
  mov : EmittedAt b (emitMov32ri b r imm) buf off
  jmp : X64JmpResolved buf base feat (off + ((emitMov32ri b r imm).bytes.size - b.bytes.size)) tgt

theorem movJmp_sound (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (r : X64Reg) (imm : UInt32) (off : Nat) (tgt : Addr)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : MovJmpLoaded buf base prof.feat b r imm off tgt)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s' tgt (s.cpu.gpr.set r (imm.toBitVec.setWidth 64))) := by
  obtain ⟨hB, hsz⟩ := hL.mov.to_bytesAt hload (emitMov32ri_bytes b r imm)
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov32ri prof s r imm htf (by rw [hrip]; exact hB)) fun s1 h1 => ?_
  refine (rstep_jmpResolved prof s1 buf base _ tgt (h1.loaded hload) h1.tf
    (by rw [h1.rip, hrip, addr_add_add, hsz]) hL.jmp).mono fun s2 h2 => ?_
  exact (h1.trans h2).gpr_eq h1.gpr

/-- `oocPureShared` as `X64Lazy.runtime` emits it. -/
def oocPureSharedEmit (ep : UInt32) : CodeBuf → CodeBuf := fun b =>
  emitJmpFixup (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) ep

/-- The out-of-compute tail: `eax` carries the exit code into the common epilogue. -/
theorem oocPureShared_sound (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (off : Nat) (epilogue : Addr)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : MovJmpLoaded buf base prof.feat b rax ExitCode.outOfCompute.toUInt32 off epilogue)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s' epilogue
        (s.cpu.gpr.set rax (ExitCode.outOfCompute.toUInt32.toBitVec.setWidth 64))) :=
  movJmp_sound prof s buf base b rax _ off epilogue hload hL htf hrip

/-! ## Block debit, inline form (`pc ≥ 0x400000`) -/

/-- The fixup-free prefix of the inline debit: `sub r15, cost; jge +d; add r15, cost; mov edx, pc`. -/
def debitInlineRun (b : CodeBuf) (pc cost : Nat) : CodeBuf :=
  emitMov32ri
    (emitAlu64ri32
      (emitJccRel8 (emitAlu64ri32 b .sub x64Cu (Int32.ofInt cost)) .ge (if cost < 128 then 14 else 17))
      .add x64Cu (Int32.ofInt cost))
    rdx pc.toUInt32

theorem debitBlock_inline_cb (s : EmitState) (pc cost : Nat) (hpc : ¬ pc < 0x400000) :
    (debitBlock s pc cost).cb =
      emitJmpFixup (debitInlineRun s.cb pc cost) s.targets.coldStepCore := by
  cases s
  simp only [debitBlock, EmitState.withCb, hpc, ↓reduceIte, debitInlineRun]

theorem debitInlineRun_bytes (b : CodeBuf) (pc cost : Nat) :
    (debitInlineRun b pc cost).bytes = CodeBuf.pushBytes b.bytes
      ((alu64ri32 .sub x64Cu (Int32.ofInt cost) ++
        (jccRel8 .ge (if cost < 128 then 14 else 17) ++
          (alu64ri32 .add x64Cu (Int32.ofInt cost) ++ mov32ri rdx pc.toUInt32))).map byteToU8) := by
  unfold debitInlineRun
  rw [emitMov32ri_bytes, emitAlu64ri32_bytes, emitJccRel8_bytes, emitAlu64ri32_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- **The hand-written `jge` displacement is exact.** For every block cost the emitter can
    pass, the short branch over `add r15, cost; mov edx, pc; jmp rel32` lands on the first byte
    after that `jmp`: 14 when the immediate fits a byte, 17 otherwise. -/
theorem debitInline_jge_displacement (pc cost : Nat) (hcost : cost < 2 ^ 31) :
    (if cost < 128 then 14 else 17 : Nat) =
      (alu64ri32 .add x64Cu (Int32.ofInt cost) ++ mov32ri rdx pc.toUInt32).length + 5 := by
  rw [List.length_append, alu64ri32_cu_length .add cost hcost, mov32ri_low_length rdx (by decide)]
  split <;> rfl

/-- Placement of an inline debit in a linked image. -/
structure DebitInlineLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (pc cost off : Nat) (cold : Addr) : Prop where
  run  : EmittedAt b (debitInlineRun b pc cost) buf off
  jmp  : X64JmpResolved buf base feat
           (off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size)) cold
  next : off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size) + 5 < buf.size

theorem bytesAt_add {feat : Features} {s : State} {base : Addr} {m n : Nat} {bs : List Byte}
    (h : BytesAt feat s ((Addr.add base m).add n) bs) : BytesAt feat s (Addr.add base (m + n)) bs := by
  rwa [addr_add_add] at h

/-- Everything the proofs need about the two immediate encodings, with the common length
    named so the offset arithmetic is linear. -/
private theorem debitInline_facts (b : CodeBuf) (pc cost : Nat) (hcost : cost < 2 ^ 31)
    (hsz : (debitInlineRun b pc cost).bytes.size - b.bytes.size =
      (alu64ri32 .sub x64Cu (Int32.ofInt cost) ++
        (jccRel8 .ge (if cost < 128 then 14 else 17) ++
          (alu64ri32 .add x64Cu (Int32.ofInt cost) ++ mov32ri rdx pc.toUInt32))).length) :
    ∃ L : Nat,
      (alu64ri32 .sub x64Cu (Int32.ofInt (cost : Int))).length = L ∧
      (alu64ri32 .add x64Cu (Int32.ofInt (cost : Int))).length = L ∧
      ((if cost < 128 then 14 else 17 : Int8)).toBitVec.signExtend 64 = BitVec.ofNat 64 (L + 10) ∧
      (debitInlineRun b pc cost).bytes.size - b.bytes.size = L + 2 + L + 5 := by
  refine ⟨if cost < 128 then 4 else 7, alu64ri32_cu_length .sub cost hcost,
    alu64ri32_cu_length .add cost hcost, by split <;> rfl, ?_⟩
  rw [hsz]
  simp only [List.length_append, alu64ri32_cu_length _ cost hcost, jccRel8_length,
    mov32ri_low_length rdx (by decide)]
  omega

/-- **Funded block.** With `cost ≤ cu` (signed), two instructions leave `r15 = cu - cost` and
    fall through to the block body; nothing else changes. -/
theorem debitBlock_inline_funded (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (pc cost off : Nat) (cold : Addr)
    (hcost : cost < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : DebitInlineLoaded buf base prof.feat b pc cost off cold)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hfund : (cost : Int) ≤ (s.cpu.gpr.get x64Cu).toInt) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size) + 5))
        (s.cpu.gpr.set x64Cu (s.cpu.gpr.get x64Cu - BitVec.ofNat 64 cost))) := by
  obtain ⟨hB, hsz0⟩ := hL.run.to_bytesAt hload (debitInlineRun_bytes b pc cost)
  obtain ⟨L, hlenSub, hlenAdd, hD, hsz⟩ := debitInline_facts b pc cost hcost hsz0
  have hy : (Int32.ofInt (cost : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 cost :=
    int32_ofNat_lt31_sext64 cost hcost
  have hB1 := hB.append_right
  rw [addr_add_add, hlenSub] at hB1
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_sub64ri32_flags prof s x64Cu (Int32.ofInt cost) htf (by rw [hrip]; exact hB.append_left))
    fun s1 ⟨h1, hfl1⟩ => ?_
  have hrip1 : s1.cpu.rip = Addr.add base (off + L) := by
    rw [h1.rip, hrip, addr_add_add, hlenSub]
  have hge : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ge.code = true := by
    rw [rflags_cond_rf_false, hfl1]
    change (Rflags.arith _ _ _ _ _).cond 13 = true
    rw [rflags_cond_ge_sub (by decide : 0 < 64), hy, ofNat64_toInt cost (by omega)]
    exact decide_eq_true hfund
  have htgt : (s1.cpu.rip.add 2) +
      ((if cost < 128 then 14 else 17 : Int8)).toBitVec.signExtend 64 =
      Addr.add base (off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size) + 5) := by
    rw [hrip1, hD, addr_add_add, addr_add_bv, hsz]
    congr 1
    omega
  refine (rstep_jccRel8 prof s1 .ge _ h1.tf
    (fun _ => by rw [htgt]; exact loadedX64_canonical hload hL.next)
    (by rw [hrip1]; exact h1.bytesAt hB1.append_left)).mono fun s2 h2 => ?_
  have h2' : RegStep s1 s2
      (Addr.add base (off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size) + 5))
      s1.cpu.gpr := by
    simpa only [hge, ↓reduceIte, htgt] using h2
  exact (h1.trans h2').gpr_eq (by rw [h1.gpr, hy])

/-- **Underfunded block.** With `cu < cost` the meter is restored bit for bit, `edx` carries
    the block's pc, and control enters the slow resolver (`coldStepCore`). -/
theorem debitBlock_inline_underfunded (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (pc cost off : Nat) (cold : Addr)
    (hcost : cost < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : DebitInlineLoaded buf base prof.feat b pc cost off cold)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hunder : (s.cpu.gpr.get x64Cu).toInt < (cost : Int)) :
    ExecSteps prof 5 s (fun s' =>
      RegStep s s' cold (s.cpu.gpr.set rdx (pc.toUInt32.toBitVec.setWidth 64))) := by
  obtain ⟨hB, hsz0⟩ := hL.run.to_bytesAt hload (debitInlineRun_bytes b pc cost)
  obtain ⟨L, hlenSub, hlenAdd, hD, hsz⟩ := debitInline_facts b pc cost hcost hsz0
  have hy : (Int32.ofInt (cost : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 cost :=
    int32_ofNat_lt31_sext64 cost hcost
  have hB1 := hB.append_right
  rw [addr_add_add, hlenSub] at hB1
  have hB2 := hB1.append_right
  rw [addr_add_add, jccRel8_length] at hB2
  have hB3 := hB2.append_right
  rw [addr_add_add, hlenAdd] at hB3
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (rstep_sub64ri32_flags prof s x64Cu (Int32.ofInt cost) htf (by rw [hrip]; exact hB.append_left))
    fun s1 ⟨h1, hfl1⟩ => ?_
  have hrip1 : s1.cpu.rip = Addr.add base (off + L) := by
    rw [h1.rip, hrip, addr_add_add, hlenSub]
  have hge : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ge.code = false := by
    rw [rflags_cond_rf_false, hfl1]
    change (Rflags.arith _ _ _ _ _).cond 13 = false
    rw [rflags_cond_ge_sub (by decide : 0 < 64), hy, ofNat64_toInt cost (by omega)]
    exact decide_eq_false (by omega)
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_jccRel8 prof s1 .ge _ h1.tf (fun h => by rw [hge] at h; cases h)
      (by rw [hrip1]; exact h1.bytesAt hB1.append_left)) fun s2 h2 => ?_
  have h2' : RegStep s1 s2 (s1.cpu.rip.add 2) s1.cpu.gpr := by
    simpa only [hge, Bool.false_eq_true, ↓reduceIte] using h2
  have h12 := h1.trans h2'
  have hrip2 : s2.cpu.rip = Addr.add base (off + L + 2) := by
    rw [h12.rip, hrip1, addr_add_add]
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_alu64ri32 prof s2 .add (by decide) x64Cu (Int32.ofInt cost) h12.tf
      (by rw [hrip2]; exact h12.bytesAt hB2.append_left)) fun s3 h3 => ?_
  have h13 := h12.trans h3
  have hrip3 : s3.cpu.rip = Addr.add base (off + L + 2 + L) := by
    rw [h13.rip, hrip2, addr_add_add, hlenAdd]
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov32ri prof s3 rdx pc.toUInt32 h13.tf
      (by rw [hrip3]; exact h13.bytesAt hB3)) fun s4 h4 => ?_
  have h14 := h13.trans h4
  refine (rstep_jmpResolved prof s4 buf base _ cold (h14.loaded hload) h14.tf
    (by rw [h14.rip, hrip3, addr_add_add, mov32ri_low_length rdx (by decide), hsz]; congr 1; omega)
    hL.jmp).mono fun s5 h5 => ?_
  refine (h14.trans h5).gpr_eq ?_
  rw [h14.gpr, h13.gpr, h12.gpr, h1.gpr, hy]
  simp only [evalX64Alu, gprs_get_set_self, gprs_set_set_self, BitVec.sub_add_cancel,
    gprs_set_get_self]

/-! ## Per-instruction meter of slow fragments -/

/-- The meter prefix `compileFunction` puts before every instruction of a slow fragment. -/
def slowMeterEmit (ooc : UInt32) (pos : Nat) : CodeBuf → CodeBuf := fun b =>
  let b := emitMov32ri b rcx pos.toUInt32
  let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le ooc
  emitAlu64ri32 b .sub x64Cu 1

/-- Its fixup-free head: `mov ecx, pos; test r15, r15`. -/
def slowMeterHead (b : CodeBuf) (pos : Nat) : CodeBuf :=
  emitTest64rr (emitMov32ri b rcx pos.toUInt32) x64Cu x64Cu

theorem slowMeterEmit_eq (ooc : UInt32) (pos : Nat) (b : CodeBuf) :
    slowMeterEmit ooc pos b = emitAlu64ri32 (emitJccFixup (slowMeterHead b pos) .le ooc) .sub x64Cu 1 :=
  rfl

theorem slowMeterHead_bytes (b : CodeBuf) (pos : Nat) :
    (slowMeterHead b pos).bytes = CodeBuf.pushBytes b.bytes
      ((mov32ri rcx pos.toUInt32 ++ test64rr x64Cu x64Cu).map byteToU8) := by
  unfold slowMeterHead
  rw [emitTest64rr_bytes, emitMov32ri_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- Placement of one meter prefix: head, linked `jle oocPureShared`, then `sub r15, 1`. -/
structure SlowMeterLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (ooc : UInt32) (pos off jccLen oocOff : Nat) : Prop where
  head : EmittedAt b (slowMeterHead b pos) buf off
  jcc  : X64JccResolved buf base feat
           (off + ((slowMeterHead b pos).bytes.size - b.bytes.size)) jccLen oocOff .le
  tail : EmittedAt (emitJccFixup (slowMeterHead b pos) .le ooc) (slowMeterEmit ooc pos b) buf
           (off + ((slowMeterHead b pos).bytes.size - b.bytes.size) + jccLen)

/-- **Exhausted meter.** `cu ≤ 0` (signed) branches to `oocPureShared` with `ecx = pos` and
    the meter untouched: the guest's `cu ≤ 0 → outOfCompute` at `pc = pos`. -/
theorem slowMeter_exhausted (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (ooc : UInt32) (pos off jccLen oocOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SlowMeterLoaded buf base prof.feat b ooc pos off jccLen oocOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hooc : (s.cpu.gpr.get x64Cu).toInt ≤ 0) :
    ExecSteps prof 3 s (fun s' =>
      RegStep s s' (Addr.add base oocOff)
        (s.cpu.gpr.set rcx (pos.toUInt32.toBitVec.setWidth 64))) := by
  obtain ⟨hB, hsz⟩ := hL.head.to_bytesAt hload (slowMeterHead_bytes b pos)
  have hlenMov := mov32ri_low_length rcx (by decide) pos.toUInt32
  rw [List.length_append, hlenMov, test64rr_length] at hsz
  have hB1 := hB.append_right
  rw [addr_add_add, hlenMov] at hB1
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_mov32ri prof s rcx pos.toUInt32 htf (by rw [hrip]; exact hB.append_left)) fun s1 h1 => ?_
  have hrip1 : s1.cpu.rip = Addr.add base (off + 5) := by rw [h1.rip, hrip, addr_add_add, hlenMov]
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_test64rr prof s1 x64Cu x64Cu h1.tf (by rw [hrip1]; exact h1.bytesAt hB1))
    fun s2 ⟨h2, af, hfl2⟩ => ?_
  have h12 := h1.trans h2
  have hcu1 : s1.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
    rw [h1.gpr, gprs_get_set_ne _ (by decide)]
  have hle : ({ s2.cpu.rflags with rf := false } : Rflags).cond X64Cond.le.code = true := by
    rw [rflags_cond_rf_false, hfl2]
    change (Rflags.arith _ _ _ _ _).cond 14 = true
    rw [rflags_cond_le_test_self, hcu1]
    exact decide_eq_true hooc
  refine (rstep_jccResolved prof s2 buf base _ jccLen oocOff .le (h12.loaded hload) h12.tf
    (by rw [h12.rip, hrip1, addr_add_add, hsz]) hL.jcc).mono fun s3 h3 => ?_
  have h3' : RegStep s2 s3 (Addr.add base oocOff) s2.cpu.gpr := by
    simpa only [hle, ↓reduceIte] using h3
  exact (h12.trans h3').gpr_eq (by rw [h12.gpr, h1.gpr])

/-- **Charged instruction.** `0 < cu` falls through with `ecx = pos` and `r15 = cu - 1`. -/
theorem slowMeter_charged (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (ooc : UInt32) (pos off jccLen oocOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SlowMeterLoaded buf base prof.feat b ooc pos off jccLen oocOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : 0 < (s.cpu.gpr.get x64Cu).toInt) :
    ExecSteps prof 4 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((slowMeterHead b pos).bytes.size - b.bytes.size) + jccLen + 4))
        ((s.cpu.gpr.set rcx (pos.toUInt32.toBitVec.setWidth 64)).set x64Cu
          (s.cpu.gpr.get x64Cu - 1#64))) := by
  obtain ⟨hB, hsz⟩ := hL.head.to_bytesAt hload (slowMeterHead_bytes b pos)
  have hlenMov := mov32ri_low_length rcx (by decide) pos.toUInt32
  rw [List.length_append, hlenMov, test64rr_length] at hsz
  have hB1 := hB.append_right
  rw [addr_add_add, hlenMov] at hB1
  obtain ⟨hBt, _⟩ := hL.tail.to_bytesAt hload
    (emitAlu64ri32_bytes (emitJccFixup (slowMeterHead b pos) .le ooc) .sub x64Cu 1)
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_mov32ri prof s rcx pos.toUInt32 htf (by rw [hrip]; exact hB.append_left)) fun s1 h1 => ?_
  have hrip1 : s1.cpu.rip = Addr.add base (off + 5) := by rw [h1.rip, hrip, addr_add_add, hlenMov]
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_test64rr prof s1 x64Cu x64Cu h1.tf (by rw [hrip1]; exact h1.bytesAt hB1))
    fun s2 ⟨h2, af, hfl2⟩ => ?_
  have h12 := h1.trans h2
  have hcu1 : s1.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
    rw [h1.gpr, gprs_get_set_ne _ (by decide)]
  have hle : ({ s2.cpu.rflags with rf := false } : Rflags).cond X64Cond.le.code = false := by
    rw [rflags_cond_rf_false, hfl2]
    change (Rflags.arith _ _ _ _ _).cond 14 = false
    rw [rflags_cond_le_test_self, hcu1]
    exact decide_eq_false (by omega)
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_jccResolved prof s2 buf base _ jccLen oocOff .le (h12.loaded hload) h12.tf
      (by rw [h12.rip, hrip1, addr_add_add, hsz]) hL.jcc) fun s3 h3 => ?_
  have h3' : RegStep s2 s3
      (Addr.add base (off + ((slowMeterHead b pos).bytes.size - b.bytes.size) + jccLen))
      s2.cpu.gpr := by
    simpa only [hle, Bool.false_eq_true, ↓reduceIte] using h3
  have h13 := h12.trans h3'
  refine (rstep_alu64ri32 prof s3 .sub (by decide) x64Cu 1 h13.tf
    (by rw [h13.rip]; exact h13.bytesAt hBt)).mono fun s4 h4 => ?_
  refine ((h13.trans h4).rip_eq ?_).gpr_eq ?_
  · rw [h13.rip, addr_add_add]; rfl
  · have h1s : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide
    rw [h13.gpr, h12.gpr, h1.gpr, gprs_get_set_ne _ (by decide), h1s]
    rfl

#trjitt_verify_axioms movJmp_sound
#trjitt_verify_axioms oocPureShared_sound
#trjitt_verify_axioms debitBlock_inline_cb
#trjitt_verify_axioms debitInline_jge_displacement
#trjitt_verify_axioms debitBlock_inline_funded
#trjitt_verify_axioms debitBlock_inline_underfunded
#trjitt_verify_axioms slowMeter_exhausted
#trjitt_verify_axioms slowMeter_charged

end Trjitt.Backend.X64Lazy
