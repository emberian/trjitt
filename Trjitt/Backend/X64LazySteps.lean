import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyLinked

/-!
# One-instruction `ZellicX86` rules that keep the whole machine context

The helpers shared by lazily emitted code (`X64Lazy.runtime`) mix register arithmetic with
`CALL`/`RET`, which need `thread.shstk = none`, and with memory operands, which need
`rflags.ac = false`. `RegStep` records everything an instruction leaves alone, so a chain of
steps can reach a `RET` or a load without re-deriving those facts.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard

/-- An instruction that changes only `rip`, the general registers and status flags. -/
structure RegStep (s s' : State) (rip : Addr) (g : Gprs) : Prop where
  proc   : s'.proc = s.proc
  thread : s'.thread = s.thread
  pkru   : s'.cpu.pkru = s.cpu.pkru
  rip    : s'.cpu.rip = rip
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = s.cpu.rflags.ac
  gpr    : s'.cpu.gpr = g

theorem RegStep.loaded {feat : Features} {s s' : State} {rip : Addr} {g : Gprs}
    {base : Addr} {buf : ByteArray} (h : RegStep s s' rip g)
    (hload : CodeBuf.LoadedX64 feat s base buf) : CodeBuf.LoadedX64 feat s' base buf :=
  loadedX64_of_same_mem_pkru hload (by rw [h.proc]) h.pkru

theorem RegStep.bytesAt {feat : Features} {s s' : State} {rip : Addr} {g : Gprs}
    {base : Addr} {bs : List Byte} (h : RegStep s s' rip g)
    (hb : BytesAt feat s base bs) : BytesAt feat s' base bs :=
  hb.of_same_mem_pkru (by rw [h.proc]) h.pkru

theorem RegStep.spanPerm {feat : Features} {s s' : State} {rip : Addr} {g : Gprs}
    {sp : HostSpan} {acc : Access} (h : RegStep s s' rip g)
    (hp : X86SpanPerm feat s sp acc) : X86SpanPerm feat s' sp acc :=
  x86_spanPerm_of_same_mem_pkru hp (by rw [h.proc]) h.pkru

theorem loadedX64_canonical {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    (hload : CodeBuf.LoadedX64 feat s base buf) {i : Nat} (hi : i < buf.size) :
    Addr.canonical feat.la57 (Addr.add base i) = true :=
  (hload i hi).1

private theorem chk_rip_rf (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

/-! ## Register moves and immediates -/

theorem rstep_mov64ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt64)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add 10) (s.cpu.gpr.set dst imm.toBitVec)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
  have himm : BitVec.ofNat 64 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm, setWidth_64_self]

theorem rstep_mov32ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (mov32ri dst imm).length)
        (s.cpu.gpr.set dst (imm.toBitVec.setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm]

theorem rstep_mov32rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (mov32rr dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩⟩

/-! ## Arithmetic -/

theorem rstep_shift32imm (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift32imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (shift32imm op dst imm).length)
        (s.cpu.gpr.set dst
          ((evalX64Shift op ((s.cpu.gpr.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift32imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    have hlt : imm.toNat < 2 ^ 8 := imm.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 32 = 0
    · simp only [himm, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
      simp
    · have hlt32 : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 32 = 1
      · simp only [himm, hc1, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩⟩
        simp [hc1]
      · simp only [himm, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩⟩
        simp)

theorem rstep_alu64ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (alu64ri32 op dst imm).length)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (imm.toBitVec.signExtend 64)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f op dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩⟩
    simp [hsext, heq, setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `SUB r64, imm` with the exact status flags the following `Jcc` reads. -/
theorem rstep_sub64ri32_flags (prof : Profile) (s : State) (dst : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 .sub dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      let x := s.cpu.gpr.get dst
      let y := imm.toBitVec.signExtend 64
      RegStep s s' (s.cpu.rip.add (alu64ri32 .sub dst imm).length) (s.cpu.gpr.set dst (x - y)) ∧
      s'.cpu.rflags = { s.cpu.rflags with rf := false }.arith (x - y)
        (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f .sub dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩, ?_⟩⟩
  · simp [hsext]
  · simp [hsext]

theorem rstep_alu32ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (alu32ri32 op dst imm).length)
        (s.cpu.gpr.set dst
          ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) imm.toBitVec).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32ri32 prof.feat f op dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩⟩
    simp [himm, bitvec_add_zero_bool, bitvec_sub_zero_bool]

theorem rstep_alu64rr (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr op dst src)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (s.cpu.gpr.get src)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩⟩
    simp [setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `SUB r64, r64` with the exact status flags the following `Jcc` reads. -/
theorem rstep_sub64rr_flags (prof : Profile) (s : State) (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .sub dst rhs)) :
    ExecSteps prof 1 s (fun s' =>
      let x := s.cpu.gpr.get dst
      let y := s.cpu.gpr.get rhs
      RegStep s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (x - y)) ∧
      s'.cpu.rflags = { s.cpu.rflags with rf := false }.arith (x - y)
        (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .sub dst rhs) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩, ?_⟩⟩
  · simp [setWidth_64_self, bitvec_sub_zero_bool]
  · simp [setWidth_64_self, bitvec_sub_zero_bool]

/-- `TEST r64, r64`: registers untouched, flags from the bitwise AND. -/
theorem rstep_test64rr (prof : Profile) (s : State) (a b : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (test64rr a b)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add 3) s.cpu.gpr ∧
      ∃ af, s'.cpu.rflags = { s.cpu.rflags with rf := false }.arith
        (s.cpu.gpr.get a &&& s.cpu.gpr.get b) false false af) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_test64rr prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], rfl⟩, ?_⟩⟩
  exact ⟨_, by simp [setWidth_64_self]; rfl⟩

/-! ## Control transfers -/

theorem rstep_jccRel8 (prof : Profile) (s : State) (cc : X64Cond) (off : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel8 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      RegStep s s'
        (if taken then (s.cpu.rip.add 2) + off.toBitVec.signExtend 64 else s.cpu.rip.add 2)
        s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel8 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [hsext], htf, rfl, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩⟩

theorem rstep_jccRel32 (prof : Profile) (s : State) (cc : X64Cond) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 6) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel32 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      RegStep s s'
        (if taken then (s.cpu.rip.add 6) + off.toBitVec.signExtend 64 else s.cpu.rip.add 6)
        s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel32 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [hsext], htf, rfl, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩⟩

/-- A linked conditional branch, short or near. -/
theorem rstep_jccResolved (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (off jccLen missOff : Nat) (cc : X64Cond)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hjcc : X64JccResolved buf base prof.feat off jccLen missOff cc) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      RegStep s s'
        (if taken then Addr.add base missOff else Addr.add base (off + jccLen)) s.cpu.gpr) := by
  rcases hjcc with ⟨rfl, d, hsl, htgt, hcan⟩ | ⟨rfl, d, hsl, htgt, hcan⟩
  · have hb : BytesAt prof.feat s s.cpu.rip (jccRel32 cc d) := by
      rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
    have hst := rstep_jccRel32 prof s cc d htf
      (fun _ => by rw [hrip, addr_add_add, htgt]; exact hcan) hb
    refine hst.mono fun s' h => ?_
    simpa only [hrip, addr_add_add, htgt] using h
  · have hb : BytesAt prof.feat s s.cpu.rip (jccRel8 cc d) := by
      rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
    have hst := rstep_jccRel8 prof s cc d htf
      (fun _ => by rw [hrip, addr_add_add, htgt]; exact hcan) hb
    refine hst.mono fun s' h => ?_
    simpa only [hrip, addr_add_add, htgt] using h

theorem rstep_jmpRel32 (prof : Profile) (s : State) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  trjitt_x86_req
  simp only [hsext, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [hsext], htf, rfl, rfl⟩⟩

/-- A linked `JMP rel32`. -/
theorem rstep_jmpResolved (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (off : Nat) (tgt : Addr)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hjmp : X64JmpResolved buf base prof.feat off tgt) :
    ExecSteps prof 1 s (fun s' => RegStep s s' tgt s.cpu.gpr) := by
  obtain ⟨d, hsl, htgt, hcan⟩ := hjmp
  have hb : BytesAt prof.feat s s.cpu.rip (jmpRel32 d) := by
    rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
  have hst := rstep_jmpRel32 prof s d htf (by rw [hrip, addr_add_add, htgt]; exact hcan) hb
  refine hst.mono fun s' h => ?_
  simpa only [hrip, addr_add_add, htgt] using h

theorem rstep_jmpReg (prof : Profile) (s : State) (tgt : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 (s.cpu.gpr.get tgt) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpReg tgt)) :
    ExecSteps prof 1 s (fun s' => RegStep s s' (s.cpu.gpr.get tgt) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpReg prof.feat f tgt) ?_
  dsimp only [exec, Sem.jmp, jumpTo]
  trjitt_x86_req
  simp only [setWidth_64_self, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩⟩

/-! ## Loads -/

theorem rstep_mov64rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (Addr.add s.cpu.rip (mov64rm dst base disp).length)
        (s.cpu.gpr.set dst
          (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      chk_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
  simp

theorem rstep_mov64rmSib (prof : Profile) (s : State) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rmSib dst base idx scaleLog2 disp)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (Addr.add s.cpu.rip (mov64rmSib dst base idx scaleLog2 disp).length)
        (s.cpu.gpr.set dst
          (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode
    (fun f => decode_mov64rmSib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      chk_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
  simp

/-! ## Stack -/

/-- `PUSH r64`: the only instruction here that writes memory besides `CALL`. -/
theorem rstep_push64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (s.cpu.gpr.get r) 8))).proc ∧
      s'.thread = s.thread ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_push64 prof.feat f r) ?_
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.push]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, readOp,
             ZellicX86.push64, Prog.readReg, Prog.writeReg, Prog.write, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu, regOf_val, setWidth_64_self,
             h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [chk_rip_rf prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, hac, rfl⟩⟩

theorem rstep_pop64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hsp_hi : spOff + 8 ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.pop64 r)) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
        ((s.cpu.gpr.set rsp (Addr.add sp.base (spOff + 8))).set r
          (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_pop64 prof.feat f r) ?_
  have hsp_add : Addr.add sp.base spOff + 8 = Addr.add sp.base (spOff + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add spOff 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.pop]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, writeOp,
             ZellicX86.pop64, Prog.readReg, Prog.writeReg, Prog.read, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu,
             h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]
  rw [chk_rip_rf prof.feat s sp .read true spOff 8 _ false hac hperm hsp_hi]
  simp only [Pure.pure, Req.bind, hsp_add]
  refine ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, ?_⟩⟩
  simp only [State.modCpu, regOf_val, setWidth_64_self, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]

theorem rstep_ret (prof : Profile) (s : State) (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hsp_hi : spOff + 8 ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57
      (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8)) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip ret) :
    ExecSteps prof 1 s (fun s' =>
      RegStep s s' (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8))
        (s.cpu.gpr.set rsp (Addr.add sp.base (spOff + 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (decode_ret prof.feat) ?_
  have hsp_add : Addr.add sp.base spOff + 8 = Addr.add sp.base (spOff + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add spOff 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.ret]
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.readThread, Prog.readReg, Prog.read,
             Prog.writeReg, Prog.writeRip, done, Prog.bind, Bind.bind, Pure.pure, Prog.run,
             State.modCpu, hshstk, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]
  rw [chk_rip_rf prof.feat s sp .read true spOff 8 _ false hac hperm hsp_hi]
  simp only [Pure.pure, Req.bind, Prog.run, State.modCpu, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide,
             hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp_add]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩⟩

/-- `CALL r64`: pushes the address of the next instruction and enters the address in `tgt`. -/
theorem rstep_callReg (prof : Profile) (s : State) (tgt : X64Reg) (htgt : tgt ≠ rsp)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57 (s.cpu.gpr.get tgt) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (callReg tgt)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add s.cpu.rip (callReg tgt).length) 8))).proc ∧
      s'.thread = s.thread ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.gpr.get tgt ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_callReg prof.feat f tgt) ?_
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  simp only [exec, Sem.call, readOp, Prog.readThread, Prog.readRip, ZellicX86.push64, Prog.readReg,
             Prog.writeReg, Prog.writeRip, Prog.write, done, Prog.bind, Bind.bind, Pure.pure,
             Prog.run, State.modCpu, hshstk, hcan, Bool.not_true, Bool.false_eq_true,
             regOf_val, setWidth_64_self,
             ↓reduceIte, h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [chk_rip_rf prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, hac, rfl⟩⟩

#trjitt_verify_axioms rstep_mov64ri
#trjitt_verify_axioms rstep_mov32ri
#trjitt_verify_axioms rstep_mov32rr
#trjitt_verify_axioms rstep_shift32imm
#trjitt_verify_axioms rstep_alu64ri32
#trjitt_verify_axioms rstep_sub64ri32_flags
#trjitt_verify_axioms rstep_alu32ri32
#trjitt_verify_axioms rstep_alu64rr
#trjitt_verify_axioms rstep_sub64rr_flags
#trjitt_verify_axioms rstep_test64rr
#trjitt_verify_axioms rstep_jccRel8
#trjitt_verify_axioms rstep_jccRel32
#trjitt_verify_axioms rstep_jccResolved
#trjitt_verify_axioms rstep_jmpRel32
#trjitt_verify_axioms rstep_jmpResolved
#trjitt_verify_axioms rstep_jmpReg
#trjitt_verify_axioms rstep_mov64rm
#trjitt_verify_axioms rstep_mov64rmSib
#trjitt_verify_axioms rstep_push64
#trjitt_verify_axioms rstep_pop64
#trjitt_verify_axioms rstep_ret
#trjitt_verify_axioms rstep_callReg

end Trjitt.Backend.X64Lazy
