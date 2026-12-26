import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyMeterProofs

/-!
# Lazy runtime helpers that use the host stack

The call form of `X64Lazy.debitBlock` (`mov edx, pack; call oocStepWide`), the `oocStepWide`
body it enters, and the `.exit` path through `oocPureWide` all push or pop a return address.
`StackCtx` bundles what a state must satisfy for that: the code image mapped beside a
writable, readable host stack, no shadow stack, `tf = ac = 0`.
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

/-! ## Machine context for stack-using helpers -/

/-- The code image `buf` at `code.base` and the host stack span `sp`, with `rsp` at offset
    `spOff` of that span. -/
structure StackCtx (feat : Features) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (spOff : Nat) : Prop where
  loaded  : CodeBuf.LoadedX64 feat s code.base buf
  bufLen  : buf.size ≤ code.len
  codeCan : code.canonicalLa48
  spCan   : sp.canonicalLa48
  disj    : sp.disjoint code
  noAlias : X86PrivNoAlias s.proc.mm.mem
  permW   : X86SpanPerm feat s sp .write
  permR   : X86SpanPerm feat s sp .read
  shstk   : s.thread.shstk = none
  tf      : s.cpu.rflags.tf = false
  ac      : s.cpu.rflags.ac = false
  rspAt   : s.cpu.gpr.get rsp = Addr.add sp.base spOff
  spHi    : spOff ≤ sp.len

/-- Register-only steps keep the context; only the stack offset may move. -/
theorem StackCtx.regStep {feat : Features} {s s' : State} {code sp : HostSpan} {buf : ByteArray}
    {spOff spOff' : Nat} {rip : Addr} {g : Gprs}
    (hctx : StackCtx feat s code sp buf spOff) (h : RegStep s s' rip g)
    (hrsp : g.get rsp = Addr.add sp.base spOff') (hhi : spOff' ≤ sp.len) :
    StackCtx feat s' code sp buf spOff' where
  loaded  := h.loaded hctx.loaded
  bufLen  := hctx.bufLen
  codeCan := hctx.codeCan
  spCan   := hctx.spCan
  disj    := hctx.disj
  noAlias := by rw [h.proc]; exact hctx.noAlias
  permW   := h.spanPerm hctx.permW
  permR   := h.spanPerm hctx.permR
  shstk   := by rw [h.thread]; exact hctx.shstk
  tf      := h.tf
  ac      := by rw [h.ac]; exact hctx.ac
  rspAt   := by rw [h.gpr]; exact hrsp
  spHi    := hhi

/-- A write inside the stack span (`PUSH`, `CALL`) keeps the context. -/
theorem StackCtx.write {feat : Features} {s s' : State} {code sp : HostSpan} {buf : ByteArray}
    {spOff spOff' k : Nat} {bs : List Byte}
    (hctx : StackCtx feat s code sp buf spOff)
    (hproc : s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base k) bs)).proc)
    (hin : k + bs.length ≤ sp.len)
    (hthr : s'.thread = s.thread) (hpkru : s'.cpu.pkru = s.cpu.pkru)
    (htf : s'.cpu.rflags.tf = false) (hac : s'.cpu.rflags.ac = false)
    (hrsp : s'.cpu.gpr.get rsp = Addr.add sp.base spOff') (hhi : spOff' ≤ sp.len) :
    StackCtx feat s' code sp buf spOff' := by
  have hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base k) bs := by
    rw [hproc]; rfl
  exact {
    loaded  := loadedX64_writeBytes_disjoint_span hmem hpkru hctx.noAlias hctx.spCan hctx.codeCan
                 hctx.disj hin hctx.bufLen hctx.loaded
    bufLen  := hctx.bufLen
    codeCan := hctx.codeCan
    spCan   := hctx.spCan
    disj    := hctx.disj
    noAlias := by rw [hmem]; exact x86_writeBytes_preserves_noAlias _ _ _ hctx.noAlias
    permW   := fun i hi => ⟨(hctx.permW i hi).1, by
      rw [hmem, hpkru, x86_writeBytes_preserves_check _ _ _ _ _ _ _ hctx.noAlias]
      exact (hctx.permW i hi).2⟩
    permR   := fun i hi => ⟨(hctx.permR i hi).1, by
      rw [hmem, hpkru, x86_writeBytes_preserves_check _ _ _ _ _ _ _ hctx.noAlias]
      exact (hctx.permR i hi).2⟩
    shstk   := by rw [hthr]; exact hctx.shstk
    tf      := htf
    ac      := hac
    rspAt   := hrsp
    spHi    := hhi }

/-! ## Small bridges -/

theorem _root_.Trjitt.Tactics.ZellicX86Sim.BytesAt.next {feat : Features} {s : State} {base : Addr} {off n : Nat}
    {i rest : List Byte} (h : BytesAt feat s (Addr.add base off) (i ++ rest))
    (hn : i.length = n) : BytesAt feat s (Addr.add base (off + n)) rest := by
  have := h.append_right
  rwa [addr_add_add, hn] at this

theorem _root_.Trjitt.Tactics.ZellicX86Sim.BytesAt.canonical0 {feat : Features} {s : State} {a : Addr} {bs : List Byte}
    (h : BytesAt feat s a bs) (hne : 0 < bs.length) : Addr.canonical feat.la57 a = true := by
  have := (h 0 hne).1
  rwa [addr_add_zero] at this

theorem rip_next {s s' : State} {base : Addr} {off n n' : Nat}
    (h : s'.cpu.rip = s.cpu.rip.add n') (hrip : s.cpu.rip = Addr.add base off) (hn : n' = n) :
    s'.cpu.rip = Addr.add base (off + n) := by
  rw [h, hrip, addr_add_add, hn]

theorem gprs_set_other_get (g : Gprs) {r r' : ZellicX86.Reg} (h : r ≠ r') (v : BitVec 64) :
    (g.set r v).set r' (g.get r') = g.set r v := by
  have := gprs_set_get_self (g.set r v) r'
  rwa [gprs_get_set_ne g h v] at this

theorem zext32_toInt (x : BitVec 32) : (x.setWidth 64).toInt = (x.toNat : Int) := by
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  have hn : (x.setWidth 64).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]

theorem zext32_trunc (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem nat_toUInt32_toNat {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem nat_toUInt32_zext {n : Nat} (hn : n < 2 ^ 32) :
    n.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change n.toUInt32.toNat % 2 ^ 64 = n % 2 ^ 64
  rw [nat_toUInt32_toNat hn]

/-- The shift in `oocStepWide` recovers the block cost from the packed argument. -/
theorem packColdArgs_shr (pc cost : UInt32) (hpc : pc < 0x400000) (hcost : cost < 1024) :
    (packColdArgs pc cost).toBitVec >>> 22 = cost.toBitVec := by
  have h := congrArg UInt32.toNat (unpack_packColdArgs pc cost hpc hcost).2
  rw [UInt32.toNat_shiftRight] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  exact h

/-- The mask in `oocStepWide` recovers the block pc from the packed argument. -/
theorem packColdArgs_and (pc cost : UInt32) (hpc : pc < 0x400000) (hcost : cost < 1024) :
    (packColdArgs pc cost).toBitVec &&& 4194303#32 = pc.toBitVec :=
  congrArg UInt32.toBitVec (unpack_packColdArgs pc cost hpc hcost).1

/-! ## `oocStepWide`: the shared body behind a call-form block debit -/

/-- `oocStepWide` as `X64Lazy.runtime` emits it; the slow resolver follows directly. -/
def oocStepWideEmit : CodeBuf → CodeBuf := fun b =>
  let b := emitMov32rr b rcx rdx
  let b := emitShift32imm b .shr rcx 22
  let b := emitAlu64rr b .sub x64Cu rcx
  let b := emitJccRel8 b .l 1
  let b := emitRet b
  let b := emitAlu64rr b .add x64Cu rcx
  let b := emitAlu32ri32 b .and rdx 0x3fffff
  emitAlu64ri32 b .add rsp 8

theorem oocStepWideEmit_bytes (b : CodeBuf) :
    (oocStepWideEmit b).bytes = CodeBuf.pushBytes b.bytes
      ((mov32rr rcx rdx ++ (shift32imm .shr rcx 22 ++ (alu64rr .sub x64Cu rcx ++
        (jccRel8 .l 1 ++ (Trjitt.Emit.X64Encoder.ret ++ (alu64rr .add x64Cu rcx ++
          (alu32ri32 .and rdx 0x3fffff ++ alu64ri32 .add rsp 8))))))).map byteToU8) := by
  unfold oocStepWideEmit
  dsimp only
  rw [emitAlu64ri32_bytes, emitAlu32ri32_bytes, emitAlu64rr_bytes, emitRet_bytes,
      emitJccRel8_bytes, emitAlu64rr_bytes, emitShift32imm_bytes, emitMov32rr_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- The body is 24 bytes, so the slow resolver starts at `off + 24`. -/
theorem oocStepWideEmit_size (b : CodeBuf) :
    (oocStepWideEmit b).bytes.size = b.bytes.size + 24 := by
  rw [oocStepWideEmit_bytes, CodeBuf.pushBytes_size]
  rfl

private theorem oocStepWide_prefix (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (off spOff : Nat) (pc cost : UInt32)
    (hpc : pc < 0x400000) (hcost : cost < 1024)
    (hctx : StackCtx prof.feat s code sp buf spOff)
    (hL : EmittedAt b (oocStepWideEmit b) buf off)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hedx : s.cpu.gpr.get rdx = (packColdArgs pc cost).toBitVec.setWidth 64) :
    ExecSteps prof 3 s (fun s3 =>
      RegStep s s3 (Addr.add code.base (off + 2 + 3 + 3))
        ((s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64)).set x64Cu
          (s.cpu.gpr.get x64Cu - cost.toBitVec.setWidth 64)) ∧
      ∃ f : Rflags, s3.cpu.rflags = f.arith
        (s.cpu.gpr.get x64Cu - cost.toBitVec.setWidth 64)
        (borrowSub (s.cpu.gpr.get x64Cu) (cost.toBitVec.setWidth 64) false)
        (overflowSub (s.cpu.gpr.get x64Cu) (cost.toBitVec.setWidth 64)
          (s.cpu.gpr.get x64Cu - cost.toBitVec.setWidth 64))
        (auxSub (s.cpu.gpr.get x64Cu) (cost.toBitVec.setWidth 64) false)) := by
  obtain ⟨hB, -⟩ := hL.to_bytesAt hctx.loaded (oocStepWideEmit_bytes b)
  have hB1 := hB.next (n := 2) rfl
  have hB2 := hB1.next (n := 3) rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_mov32rr prof s rcx rdx hctx.tf (by rw [hrip]; exact hB.append_left)) fun s1 h1 => ?_
  have hrip1 := rip_next (n := 2) h1.rip hrip rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_shift32imm prof s1 .shr rcx 22 h1.tf (by rw [hrip1]; exact h1.bytesAt hB1.append_left))
    fun s2 h2 => ?_
  have h12 := h1.trans h2
  have hrip2 := rip_next (n := 3) h12.rip hrip1 rfl
  have hg2 : s2.cpu.gpr = s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64) := by
    rw [h12.gpr, h1.gpr, gprs_get_set_self, gprs_set_set_self, hedx, zext32_trunc, zext32_trunc]
    congr 1
    change ((packColdArgs pc cost).toBitVec >>> 22).setWidth 64 = _
    rw [packColdArgs_shr pc cost hpc hcost]
  refine (rstep_sub64rr_flags prof s2 x64Cu rcx h12.tf
    (by rw [hrip2]; exact h12.bytesAt hB2.append_left)).mono fun s3 ⟨h3, hfl3⟩ => ?_
  have hcu2 : s2.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
    rw [hg2, gprs_get_set_ne _ (by decide)]
  have hrcx2 : s2.cpu.gpr.get rcx = cost.toBitVec.setWidth 64 := by
    rw [hg2, gprs_get_set_self]
  have h13 := h12.trans h3
  refine ⟨(h13.rip_eq (by rw [hrip2, addr_add_add])).gpr_eq (by rw [hcu2, hrcx2, hg2]),
    ⟨_, by rw [hfl3, hcu2, hrcx2]⟩⟩

/-- **Funded block, helper side.** Entered by `call` with the packed `(pc, cost)` in `edx`:
    `cost ≤ cu` returns to the caller with `r15 = cu - cost`. -/
theorem oocStepWide_funded (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (b : CodeBuf) (off spOff : Nat) (pc cost : UInt32)
    (hpc : pc < 0x400000) (hcost : cost < 1024)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : spOff + 8 ≤ sp.len)
    (hL : EmittedAt b (oocStepWideEmit b) buf off)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hedx : s.cpu.gpr.get rdx = (packColdArgs pc cost).toBitVec.setWidth 64)
    (hret : Addr.canonical prof.feat.la57
      (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8)) = true)
    (hfund : (cost.toNat : Int) ≤ (s.cpu.gpr.get x64Cu).toInt) :
    ExecSteps prof 5 s (fun s' =>
      RegStep s s' (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8))
        (((s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64)).set x64Cu
          (s.cpu.gpr.get x64Cu - cost.toBitVec.setWidth 64)).set rsp
            (Addr.add sp.base (spOff + 8)))) := by
  obtain ⟨hB, -⟩ := hL.to_bytesAt hctx.loaded (oocStepWideEmit_bytes b)
  have hB3 := ((hB.next (n := 2) rfl).next (n := 3) rfl).next (n := 3) rfl
  have hB4 := hB3.next (n := 2) rfl
  have hfund' : (cost.toBitVec.toNat : Int) ≤ (s.cpu.gpr.get x64Cu).toInt := hfund
  refine ExecSteps.trans (n1 := 3) (n2 := 2)
    (oocStepWide_prefix prof s code sp buf b off spOff pc cost hpc hcost hctx hL hrip hedx)
    fun s3 ⟨h3, f, hfl3⟩ => ?_
  have hl : ({ s3.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code = false := by
    rw [rflags_cond_rf_false, hfl3]
    change (Rflags.arith _ _ _ _ _).cond 12 = false
    rw [rflags_cond_l_sub (by decide : 0 < 64), zext32_toInt]
    exact decide_eq_false (by omega)
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_jccRel8 prof s3 .l 1 h3.tf (fun h => by rw [hl] at h; cases h)
      (by rw [h3.rip]; exact h3.bytesAt hB3.append_left)) fun s4 h4 => ?_
  have h4' : RegStep s3 s4 (s3.cpu.rip.add 2) s3.cpu.gpr := by
    simpa only [hl, Bool.false_eq_true, ↓reduceIte] using h4
  have h14 := h3.trans h4'
  have hrip4 : s4.cpu.rip = Addr.add code.base (off + 2 + 3 + 3 + 2) := by
    rw [h14.rip, h3.rip, addr_add_add]
  have hrsp4 : s4.cpu.gpr.get rsp = Addr.add sp.base spOff := by
    rw [h14.gpr, h3.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
    exact hctx.rspAt
  have hctx4 := hctx.regStep h14 (by rw [← h14.gpr]; exact hrsp4) hctx.spHi
  refine (rstep_ret prof s4 sp spOff h14.tf hctx4.ac hctx4.shstk hctx4.permR hsp hrsp4
    (by rw [h14.proc]; exact hret) (by rw [hrip4]; exact h14.bytesAt hB4.append_left)).mono
    fun s5 h5 => ?_
  refine ((h14.trans h5).rip_eq (by rw [h14.proc])).gpr_eq ?_
  rw [h14.gpr, h3.gpr]

/-- **Underfunded block, helper side.** `cu < cost` restores the meter, leaves the block's
    pc in `edx`, drops the return address and falls into the slow resolver at `off + 24`. -/
theorem oocStepWide_underfunded (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (b : CodeBuf) (off spOff : Nat) (pc cost : UInt32)
    (hpc : pc < 0x400000) (hcost : cost < 1024)
    (hctx : StackCtx prof.feat s code sp buf spOff)
    (hL : EmittedAt b (oocStepWideEmit b) buf off)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hedx : s.cpu.gpr.get rdx = (packColdArgs pc cost).toBitVec.setWidth 64)
    (hunder : (s.cpu.gpr.get x64Cu).toInt < (cost.toNat : Int)) :
    ExecSteps prof 7 s (fun s' =>
      RegStep s s' (Addr.add code.base (off + 24))
        (((s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64)).set rdx (pc.toBitVec.setWidth 64)).set rsp
          (Addr.add sp.base (spOff + 8)))) := by
  obtain ⟨hB, -⟩ := hL.to_bytesAt hctx.loaded (oocStepWideEmit_bytes b)
  have hB3 := ((hB.next (n := 2) rfl).next (n := 3) rfl).next (n := 3) rfl
  have hB5 := (hB3.next (n := 2) rfl).next (n := 1) rfl
  have hB6 := hB5.next (n := 3) rfl
  have hB7 := hB6.next (n := 6) rfl
  have hunder' : (s.cpu.gpr.get x64Cu).toInt < (cost.toBitVec.toNat : Int) := hunder
  refine ExecSteps.trans (n1 := 3) (n2 := 4)
    (oocStepWide_prefix prof s code sp buf b off spOff pc cost hpc hcost hctx hL hrip hedx)
    fun s3 ⟨h3, f, hfl3⟩ => ?_
  have hl : ({ s3.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code = true := by
    rw [rflags_cond_rf_false, hfl3]
    change (Rflags.arith _ _ _ _ _).cond 12 = true
    rw [rflags_cond_l_sub (by decide : 0 < 64), zext32_toInt]
    exact decide_eq_true hunder'
  have h1s : (1 : Int8).toBitVec.signExtend 64 = BitVec.ofNat 64 1 := by decide
  have htgt : (s3.cpu.rip.add 2) + (1 : Int8).toBitVec.signExtend 64 =
      Addr.add code.base (off + 2 + 3 + 3 + 2 + 1) := by
    rw [h3.rip, h1s, addr_add_add, addr_add_bv]
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_jccRel8 prof s3 .l 1 h3.tf
      (fun _ => by rw [htgt]; exact hB5.canonical0 (by decide))
      (by rw [h3.rip]; exact h3.bytesAt hB3.append_left)) fun s4 h4 => ?_
  have h4' : RegStep s3 s4 (Addr.add code.base (off + 2 + 3 + 3 + 2 + 1)) s3.cpu.gpr := by
    simpa only [hl, ↓reduceIte, htgt] using h4
  have h14 := h3.trans h4'
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_alu64rr prof s4 .add (by decide) x64Cu rcx h14.tf
      (by rw [h14.rip]; exact h14.bytesAt hB5.append_left)) fun s5 h5 => ?_
  have h15 := h14.trans h5
  have hrip5 := rip_next (n := 3) h15.rip h14.rip rfl
  have hg5 : s5.cpu.gpr = s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64) := by
    rw [h15.gpr, h14.gpr, h3.gpr]
    simp only [evalX64Alu]
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_self, gprs_set_set_self,
        BitVec.sub_add_cancel]
    exact gprs_set_other_get _ (by decide) _
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_alu32ri32 prof s5 .and (by decide) rdx 0x3fffff h15.tf
      (by rw [hrip5]; exact h15.bytesAt hB6.append_left)) fun s6 h6 => ?_
  have h16 := h15.trans h6
  have hrip6 := rip_next (n := 6) h16.rip hrip5 rfl
  have hg6 : s6.cpu.gpr =
      (s.cpu.gpr.set rcx (cost.toBitVec.setWidth 64)).set rdx (pc.toBitVec.setWidth 64) := by
    rw [h16.gpr, hg5, gprs_get_set_ne _ (by decide), hedx, zext32_trunc]
    congr 1
    change ((packColdArgs pc cost).toBitVec &&& 4194303#32).setWidth 64 = _
    rw [packColdArgs_and pc cost hpc hcost]
  refine (rstep_alu64ri32 prof s6 .add (by decide) rsp 8 h16.tf
    (by rw [hrip6]; exact h16.bytesAt hB7)).mono fun s7 h7 => ?_
  have h8s : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide
  refine ((h16.trans h7).rip_eq ?_).gpr_eq ?_
  · rw [hrip6, addr_add_add]; rfl
  · rw [hg6]
    simp only [evalX64Alu]
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hctx.rspAt, h8s, addr_add_bv]

/-! ## Block debit, call form (`pc < 0x400000`) -/

theorem debitBlock_call_cb (s : EmitState) (pc cost : Nat) (hpc : pc < 0x400000) :
    (debitBlock s pc cost).cb =
      emitCallFixup (emitMov32ri s.cb rdx (packColdArgs pc.toUInt32 cost.toUInt32))
        s.targets.oocStepWide := by
  cases s
  simp only [debitBlock, EmitState.withCb, hpc, ↓reduceIte]

/-- Placement of a call-form debit: `mov edx, pack(pc, cost)` then a linked `call oocStepWide`. -/
structure DebitCallLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (pc cost off : Nat) (helper : Addr) : Prop where
  mov  : EmittedAt b (emitMov32ri b rdx (packColdArgs pc.toUInt32 cost.toUInt32)) buf off
  call : X64CallResolved buf base feat
           (off + ((emitMov32ri b rdx (packColdArgs pc.toUInt32 cost.toUInt32)).bytes.size -
             b.bytes.size)) helper
  next : off + 10 < buf.size

private theorem debitCall_enter (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (b : CodeBuf) (pc cost off spOff : Nat) (helper : Addr)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 8 ≤ spOff)
    (hL : DebitCallLoaded buf code.base prof.feat b pc cost off helper)
    (hrip : s.cpu.rip = Addr.add code.base off) :
    ExecSteps prof 2 s (fun s2 =>
      s2.cpu.rip = helper ∧
      s2.cpu.gpr = (s.cpu.gpr.set rdx
        ((packColdArgs pc.toUInt32 cost.toUInt32).toBitVec.setWidth 64)).set rsp
          (Addr.add sp.base (spOff - 8)) ∧
      s2.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add code.base (off + 10)) 8) ∧
      ZellicX86.ofBytesLE 64 (readBytes s2.proc.mm.mem (Addr.add sp.base (spOff - 8)) 8) =
        Addr.add code.base (off + 10) ∧
      StackCtx prof.feat s2 code sp buf (spOff - 8)) := by
  obtain ⟨hB, hsz⟩ := hL.mov.to_bytesAt hctx.loaded (emitMov32ri_bytes b rdx _)
  have hlen := mov32ri_low_length rdx (by decide) (packColdArgs pc.toUInt32 cost.toUInt32)
  rw [hlen] at hsz
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov32ri prof s rdx _ hctx.tf (by rw [hrip]; exact hB)) fun s1 h1 => ?_
  have hrip1 : s1.cpu.rip = Addr.add code.base (off + 5) := by
    rw [h1.rip, hrip, addr_add_add, hlen]
  have hctx1 : StackCtx prof.feat s1 code sp buf spOff :=
    hctx.regStep h1 (by rw [gprs_get_set_ne _ (by decide)]; exact hctx.rspAt) hctx.spHi
  have hcall := hL.call
  rw [hsz] at hcall
  refine (step_x64CallResolved prof s1 buf code.base (off + 5) helper sp spOff hctx1.loaded
    hctx1.tf hctx1.ac hctx1.shstk hctx1.permW hsp hctx1.spHi hctx1.rspAt hrip1 hcall).mono
    fun s2 ⟨hproc2, hthr2, hpkru2, hrip2, htf2, hac2, hgpr2, _⟩ => ?_
  have hmem2 : s2.proc.mm.mem = writeBytes s1.proc.mm.mem (Addr.add sp.base (spOff - 8))
      (ZellicX86.toBytesLE (Addr.add code.base (off + 5 + 5)) 8) := by
    rw [hproc2]; rfl
  have hctx2 : StackCtx prof.feat s2 code sp buf (spOff - 8) :=
    hctx1.write hproc2 (by rw [zellicX86_toBytesLE_length]; have := hctx.spHi; omega) hthr2 hpkru2 htf2 hac2
      (by rw [hgpr2, gprs_get_set_self]) (by have := hctx.spHi; omega)
  refine ⟨hrip2, by rw [hgpr2, h1.gpr], by rw [hmem2, h1.proc], ?_, hctx2⟩
  rw [hmem2]
  exact readBytes8_writeBytes8_roundtrip prof.feat s1 sp (spOff - 8) _ hctx1.noAlias hctx1.spCan
    hctx1.permW (by have := hctx.spHi; omega)

/-- **Funded block, call form.** `mov edx, pack; call oocStepWide` and the helper's five
    instructions return to the block body with `r15 = cu - cost`; the stack is balanced and
    only the consumed return slot below `rsp` was written. -/
theorem debitBlock_call_funded (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (b bh : CodeBuf) (pc cost off hoff spOff : Nat)
    (hpc : pc < 0x400000) (hcost : cost < 1024)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 8 ≤ spOff)
    (hL : DebitCallLoaded buf code.base prof.feat b pc cost off (Addr.add code.base hoff))
    (hH : EmittedAt bh (oocStepWideEmit bh) buf hoff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hfund : (cost : Int) ≤ (s.cpu.gpr.get x64Cu).toInt) :
    ExecSteps prof 7 s (fun s' =>
      s'.cpu.rip = Addr.add code.base (off + 10) ∧
      s'.cpu.gpr = ((s.cpu.gpr.set rdx
        ((packColdArgs pc.toUInt32 cost.toUInt32).toBitVec.setWidth 64)).set rcx
          (BitVec.ofNat 64 cost)).set x64Cu (s.cpu.gpr.get x64Cu - BitVec.ofNat 64 cost) ∧
      s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add code.base (off + 10)) 8) ∧
      StackCtx prof.feat s' code sp buf spOff) := by
  have hpc32 : pc.toUInt32 < 0x400000 := by
    rw [UInt32.lt_iff_toNat_lt, nat_toUInt32_toNat (by omega)]; exact hpc
  have hcost32 : cost.toUInt32 < 1024 := by
    rw [UInt32.lt_iff_toNat_lt, nat_toUInt32_toNat (by omega)]; exact hcost
  have hcz : cost.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 cost :=
    nat_toUInt32_zext (by omega)
  refine ExecSteps.trans (n1 := 2) (n2 := 5)
    (debitCall_enter prof s code sp buf b pc cost off spOff _ hctx hsp hL hrip)
    fun s2 ⟨hrip2, hg2, hmem2, hret2, hctx2⟩ => ?_
  have hcu2 : s2.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
    rw [hg2, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
  refine (oocStepWide_funded prof s2 code sp buf bh hoff (spOff - 8) pc.toUInt32 cost.toUInt32
    hpc32 hcost32 hctx2 (by have := hctx.spHi; omega) hH hrip2
    (by rw [hg2, gprs_get_set_ne _ (by decide), gprs_get_set_self])
    (by rw [hret2]; exact loadedX64_canonical hctx.loaded hL.next)
    (by rw [hcu2, nat_toUInt32_toNat (by omega)]; exact hfund)).mono fun s3 h3 => ?_
  have hsp8 : spOff - 8 + 8 = spOff := by omega
  refine ⟨by rw [h3.rip, hret2], ?_, by rw [h3.proc, hmem2],
    hctx2.regStep h3 (by rw [gprs_get_set_self, hsp8]) hctx.spHi⟩
  rw [h3.gpr, hcu2, hcz, hg2, hsp8, ← hctx.rspAt]
  apply gprs_ext
  intro r
  simp only [gprs_get_set_eq_ite]
  by_cases h1 : r = rsp
  · subst h1; simp (decide := true)
  · by_cases h2 : r = x64Cu
    · subst h2; simp (decide := true)
    · by_cases h3 : r = rcx
      · subst h3; simp (decide := true)
      · simp (decide := true) [h1, h2, h3]

/-- **Underfunded block, call form.** The meter is restored, `edx` holds the block's pc,
    the pushed return address is dropped, and control is at the slow resolver that follows
    `oocStepWide` (`hoff + 24`). -/
theorem debitBlock_call_underfunded (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b bh : CodeBuf) (pc cost off hoff spOff : Nat)
    (hpc : pc < 0x400000) (hcost : cost < 1024)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 8 ≤ spOff)
    (hL : DebitCallLoaded buf code.base prof.feat b pc cost off (Addr.add code.base hoff))
    (hH : EmittedAt bh (oocStepWideEmit bh) buf hoff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hunder : (s.cpu.gpr.get x64Cu).toInt < (cost : Int)) :
    ExecSteps prof 9 s (fun s' =>
      s'.cpu.rip = Addr.add code.base (hoff + 24) ∧
      s'.cpu.gpr = (s.cpu.gpr.set rdx (BitVec.ofNat 64 pc)).set rcx (BitVec.ofNat 64 cost) ∧
      s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add code.base (off + 10)) 8) ∧
      StackCtx prof.feat s' code sp buf spOff) := by
  have hpc32 : pc.toUInt32 < 0x400000 := by
    rw [UInt32.lt_iff_toNat_lt, nat_toUInt32_toNat (by omega)]; exact hpc
  have hcost32 : cost.toUInt32 < 1024 := by
    rw [UInt32.lt_iff_toNat_lt, nat_toUInt32_toNat (by omega)]; exact hcost
  have hcz : cost.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 cost :=
    nat_toUInt32_zext (by omega)
  have hpz : pc.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 pc :=
    nat_toUInt32_zext (by omega)
  refine ExecSteps.trans (n1 := 2) (n2 := 7)
    (debitCall_enter prof s code sp buf b pc cost off spOff _ hctx hsp hL hrip)
    fun s2 ⟨hrip2, hg2, hmem2, hret2, hctx2⟩ => ?_
  have hcu2 : s2.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
    rw [hg2, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
  refine (oocStepWide_underfunded prof s2 code sp buf bh hoff (spOff - 8) pc.toUInt32
    cost.toUInt32 hpc32 hcost32 hctx2 hH hrip2
    (by rw [hg2, gprs_get_set_ne _ (by decide), gprs_get_set_self])
    (by rw [hcu2, nat_toUInt32_toNat (by omega)]; exact hunder)).mono fun s3 h3 => ?_
  have hsp8 : spOff - 8 + 8 = spOff := by omega
  refine ⟨h3.rip, ?_, by rw [h3.proc, hmem2],
    hctx2.regStep h3 (by rw [gprs_get_set_self, hsp8]) hctx.spHi⟩
  rw [h3.gpr, hcz, hpz, hg2, hsp8, ← hctx.rspAt]
  apply gprs_ext
  intro r
  simp only [gprs_get_set_eq_ite]
  by_cases h1 : r = rsp
  · subst h1; simp (decide := true)
  · by_cases h2 : r = rdx
    · subst h2; simp (decide := true)
    · by_cases h3 : r = rcx
      · subst h3; simp (decide := true)
      · simp (decide := true) [h1, h2, h3]

/-! ## `.exit`: `mov ecx, pc; jmp oocPureWide` and the `oocPureWide` body -/

theorem emitOp_exit_cb (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (direct : Bool) :
    (emitOp ir plan st pc refund .exit direct).cb =
      emitJmpFixup (emitMov32ri st.cb rcx pc.toUInt32) st.targets.oocPureWide := by
  cases st
  simp only [emitOp, EmitState.withCb]

/-- `oocPureWide` as `X64Lazy.runtime` emits it. -/
def oocPureWideEmit (ep : UInt32) : CodeBuf → CodeBuf := fun b =>
  let b := emitMov64rm b rax rsp frameOffCallDepth
  let b := emitJccFixup (emitTest64rr b rax rax) .e ep
  emitX64ExitPopRet 5 0 b

/-- Its fixup-free head: `mov rax, [rsp + frameOffCallDepth]; test rax, rax`. -/
def oocPureWideHead (b : CodeBuf) : CodeBuf :=
  emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth) rax rax

theorem oocPureWideEmit_eq (ep : UInt32) (b : CodeBuf) :
    oocPureWideEmit ep b = emitX64ExitPopRet 5 0 (emitJccFixup (oocPureWideHead b) .e ep) := rfl

/-- What takes a call's frame off: the callee's header and the padding, the five saved registers, and the return. -/
def exitPopRetBytes : List Byte :=
  alu64ri32 .add rsp (calleeHeaderBytes + 16) ++ (Trjitt.Emit.X64Encoder.pop64 rbp ++
    (Trjitt.Emit.X64Encoder.pop64 r14 ++ (Trjitt.Emit.X64Encoder.pop64 r13 ++
      (Trjitt.Emit.X64Encoder.pop64 r12 ++ (Trjitt.Emit.X64Encoder.pop64 r11 ++ ret)))))

theorem emitX64ExitPopRet_bytes (b : CodeBuf) :
    (emitX64ExitPopRet 5 0 b).bytes = CodeBuf.pushBytes b.bytes (exitPopRetBytes.map byteToU8) := by
  rw [emitX64ExitPopRet_five]
  rw [emitRet_bytes, emitPop64_bytes, emitPop64_bytes, emitPop64_bytes, emitPop64_bytes, emitPop64_bytes,
    emitAlu64ri32_bytes]
  simp only [exitPopRetBytes, CodeBuf.pushBytes_append, List.map_append]

theorem oocPureWideHead_bytes (b : CodeBuf) :
    (oocPureWideHead b).bytes = CodeBuf.pushBytes b.bytes
      ((mov64rm rax rsp frameOffCallDepth ++ test64rr rax rax).map byteToU8) := by
  unfold oocPureWideHead
  rw [emitTest64rr_bytes, emitMov64rm_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- Placement of `oocPureWide`: head, linked `je epilogueCommon`, and what takes the frame off and returns. -/
structure OocPureWideLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (ep : UInt32) (off jccLen epOff : Nat) : Prop where
  head : EmittedAt b (oocPureWideHead b) buf off
  jcc  : X64JccResolved buf base feat
           (off + ((oocPureWideHead b).bytes.size - b.bytes.size)) jccLen epOff .e
  ret  : EmittedAt (emitJccFixup (oocPureWideHead b) .e ep) (oocPureWideEmit ep b) buf
           (off + ((oocPureWideHead b).bytes.size - b.bytes.size) + jccLen)

private theorem oocPureWide_head (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (ep : UInt32) (off jccLen epOff spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hin : spOff + 48 ≤ sp.len)
    (hL : OocPureWideLoaded buf code.base prof.feat b ep off jccLen epOff)
    (hrip : s.cpu.rip = Addr.add code.base off) :
    ExecSteps prof 2 s (fun s2 =>
      RegStep s s2 (Addr.add code.base (off + ((oocPureWideHead b).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set rax
          (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 40)) 8))) ∧
      ({ s2.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code =
        (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 40)) 8) ==
          0#64)) := by
  obtain ⟨hB, hsz⟩ := hL.head.to_bytesAt hctx.loaded (oocPureWideHead_bytes b)
  have hlen : (mov64rm rax rsp frameOffCallDepth).length = 5 := rfl
  rw [List.length_append, hlen, test64rr_length] at hsz
  have hB1 := hB.next hlen
  have hd : frameOffCallDepth.toBitVec.signExtend 64 = BitVec.ofNat 64 40 := by decide
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov64rm prof s rax rsp frameOffCallDepth sp (spOff + 40) hctx.tf hctx.ac hctx.permR
      (by omega) (by rw [hctx.rspAt, hd, addr_add_bv]) (by rw [hrip]; exact hB.append_left))
    fun s1 h1 => ?_
  have hrip1 : s1.cpu.rip = Addr.add code.base (off + 5) := by
    rw [h1.rip, hrip, addr_add_add, hlen]
  refine (rstep_test64rr prof s1 rax rax h1.tf (by rw [hrip1]; exact h1.bytesAt hB1)).mono
    fun s2 ⟨h2, af, hfl2⟩ => ?_
  have h12 := h1.trans h2
  refine ⟨(h12.rip_eq (by rw [hrip1, addr_add_add, hsz])).gpr_eq h1.gpr, ?_⟩
  rw [rflags_cond_rf_false, hfl2]
  change (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, BitVec.and_self, h1.gpr, gprs_get_set_self]

/-- **Top-level `exit`.** With call depth 0 in the frame, `oocPureWide` branches to the
    common epilogue; `rax` is 0 and everything else is as the caller left it. -/
theorem oocPureWide_top (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (ep : UInt32) (off jccLen epOff spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hin : spOff + 48 ≤ sp.len)
    (hL : OocPureWideLoaded buf code.base prof.feat b ep off jccLen epOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hdepth : ZellicX86.ofBytesLE 64
      (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 40)) 8) = 0#64) :
    ExecSteps prof 3 s (fun s' =>
      RegStep s s' (Addr.add code.base epOff) (s.cpu.gpr.set rax 0#64)) := by
  refine ExecSteps.trans (n1 := 2) (n2 := 1)
    (oocPureWide_head prof s code sp buf b ep off jccLen epOff spOff hctx hin hL hrip)
    fun s2 ⟨h2, hcond⟩ => ?_
  have he : ({ s2.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = true := by
    rw [hcond, hdepth]; rfl
  refine (rstep_jccResolved prof s2 buf code.base _ jccLen epOff .e (h2.loaded hctx.loaded) h2.tf
    h2.rip hL.jcc).mono fun s3 h3 => ?_
  have h3' : RegStep s2 s3 (Addr.add code.base epOff) s2.cpu.gpr := by
    simpa only [he, ↓reduceIte] using h3
  exact (h2.trans h3').gpr_eq (by rw [h2.gpr, hdepth])

/-- One `pop` of a run of them: `s` is the state in front of the run, `G` its registers but for `rsp`. -/
private theorem pop_next (prof : Profile) {s t : State} {code sp : HostSpan} {buf : ByteArray} {spOff o k n : Nat}
    {G : Gprs} {r : X64Reg} {rest : List Byte} (hctx : StackCtx prof.feat s code sp buf spOff) (hr : rsp ≠ r)
    (hk : k + 8 ≤ sp.len) (h : RegStep s t (Addr.add code.base o) (G.set rsp (Addr.add sp.base k)))
    (hn : (Trjitt.Emit.X64Encoder.pop64 r).length = n)
    (hB : BytesAt prof.feat s (Addr.add code.base o) (Trjitt.Emit.X64Encoder.pop64 r ++ rest)) :
    ExecSteps prof 1 t (fun t' => RegStep s t' (Addr.add code.base (o + n))
      ((G.set r (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base k) 8))).set rsp
        (Addr.add sp.base (k + 8)))) := by
  refine (rstep_pop64 prof t r sp k h.tf (by rw [h.ac]; exact hctx.ac) (h.spanPerm hctx.permR) hk
    (by rw [h.gpr, gprs_get_set_self]) (by rw [h.rip]; exact h.bytesAt hB.append_left)).mono fun t' h' => ?_
  exact ((h.trans h').rip_eq (by rw [h.rip, addr_add_add, hn])).gpr_eq
    (by rw [h.gpr, h.proc, gprs_set_set_self, gprs_set_set_comm _ hr])

/-- **Nested `exit`.** With a nonzero call depth, `oocPureWide` takes the 112 bytes of the call's frame off the stack:
    the saved registers are back, and control is at the return address the call left. -/
theorem oocPureWide_nested (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (ep : UInt32) (off jccLen epOff spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hin : spOff + 112 ≤ sp.len)
    (hL : OocPureWideLoaded buf code.base prof.feat b ep off jccLen epOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hdepth : ZellicX86.ofBytesLE 64
      (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 40)) 8) ≠ 0#64)
    (hret : Addr.canonical prof.feat.la57
      (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 104)) 8)) = true) :
    let word := fun k => ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + k)) 8)
    ExecSteps prof 10 s (fun s' =>
      RegStep s s' (word 104)
        (((((((s.cpu.gpr.set rax (word 40)).set rbp (word 64)).set r14 (word 72)).set r13 (word 80)).set r12
          (word 88)).set r11 (word 96)).set rsp (Addr.add sp.base (spOff + 112)))) := by
  intro word
  obtain ⟨hBr, -⟩ := hL.ret.to_bytesAt hctx.loaded
    (emitX64ExitPopRet_bytes (emitJccFixup (oocPureWideHead b) .e ep))
  refine ExecSteps.trans (n1 := 2) (n2 := 8)
    (oocPureWide_head prof s code sp buf b ep off jccLen epOff spOff hctx (by omega) hL hrip)
    fun s2 ⟨h2, hcond⟩ => ?_
  have he : ({ s2.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = false := by
    rw [hcond]; exact beq_eq_false_iff_ne.mpr hdepth
  refine ExecSteps.trans (n1 := 1) (n2 := 7)
    (rstep_jccResolved prof s2 buf code.base _ jccLen epOff .e (h2.loaded hctx.loaded) h2.tf
      h2.rip hL.jcc) fun s3 h3 => ?_
  have h3' : RegStep s2 s3
      (Addr.add code.base (off + ((oocPureWideHead b).bytes.size - b.bytes.size) + jccLen))
      s2.cpu.gpr := by
    simpa only [he, Bool.false_eq_true, ↓reduceIte] using h3
  have h13 := h2.trans h3'
  generalize off + ((oocPureWideHead b).bytes.size - b.bytes.size) + jccLen = o at h13 hBr
  have hrsp3 : s3.cpu.gpr.get rsp = Addr.add sp.base spOff := by
    rw [h13.gpr, h2.gpr, gprs_get_set_ne _ (by decide)]; exact hctx.rspAt
  have hlen : (alu64ri32 .add rsp (calleeHeaderBytes + 16)).length = 4 := by decide
  have hd : (calleeHeaderBytes + 16 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 64 := by decide
  unfold exitPopRetBytes at hBr
  refine ExecSteps.trans (n1 := 1) (n2 := 6)
    (rstep_alu64ri32 prof s3 .add (by decide) rsp _ h13.tf (by rw [h13.rip]; exact h13.bytesAt hBr.append_left))
    fun s4 h4 => ?_
  have h14 : RegStep s s4 (Addr.add code.base (o + 4))
      ((s.cpu.gpr.set rax (word 40)).set rsp (Addr.add sp.base (spOff + 64))) :=
    ((h13.trans h4).rip_eq (by rw [h13.rip, addr_add_add, hlen])).gpr_eq (by
      rw [hrsp3, hd, h13.gpr, h2.gpr]
      show (Gprs.set _ rsp (Addr.add sp.base spOff + BitVec.ofNat 64 64)) = _
      rw [addr_add_bv])
  have hB1 := hBr.next hlen
  refine ExecSteps.trans (n1 := 1) (n2 := 5)
    (pop_next prof hctx (by decide) (by omega) h14 (n := 1) (by decide) hB1) fun s5 h5 => ?_
  have hB2 := hB1.next (n := 1) (by decide)
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (pop_next prof hctx (by decide) (by omega) h5 (n := 2) (by decide) hB2) fun s6 h6 => ?_
  have hB3 := hB2.next (n := 2) (by decide)
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (pop_next prof hctx (by decide) (by omega) h6 (n := 2) (by decide) hB3) fun s7 h7 => ?_
  have hB4 := hB3.next (n := 2) (by decide)
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (pop_next prof hctx (by decide) (by omega) h7 (n := 2) (by decide) hB4) fun s8 h8 => ?_
  have hB5 := hB4.next (n := 2) (by decide)
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (pop_next prof hctx (by decide) (by omega) h8 (n := 2) (by decide) hB5) fun s9 h9 => ?_
  have hB6 := hB5.next (n := 2) (by decide)
  refine (rstep_ret prof s9 sp (spOff + 104) h9.tf (by rw [h9.ac]; exact hctx.ac)
    (by rw [h9.thread]; exact hctx.shstk) (h9.spanPerm hctx.permR) (by omega)
    (by rw [h9.gpr, gprs_get_set_self]) (by rw [h9.proc]; exact hret)
    (by rw [h9.rip]; exact h9.bytesAt hB6)).mono fun s10 h10 => ?_
  exact ((h9.trans h10).rip_eq (by rw [h9.proc])).gpr_eq (by rw [h9.gpr, gprs_set_set_self])

/-- **`exit` at call depth 0, from the block.** `mov ecx, pc; jmp oocPureWide` then the helper:
    control reaches `epilogueCommon` with the halting pc in `ecx` and `rax = 0`. -/
theorem exit_top_sound (prof : Profile) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b bw : CodeBuf) (ep : UInt32) (pc off woff jccLen epOff spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hin : spOff + 48 ≤ sp.len)
    (hE : MovJmpLoaded buf code.base prof.feat b rcx pc.toUInt32 off (Addr.add code.base woff))
    (hW : OocPureWideLoaded buf code.base prof.feat bw ep woff jccLen epOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hdepth : ZellicX86.ofBytesLE 64
      (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 40)) 8) = 0#64) :
    ExecSteps prof 5 s (fun s' =>
      RegStep s s' (Addr.add code.base epOff)
        ((s.cpu.gpr.set rcx (pc.toUInt32.toBitVec.setWidth 64)).set rax 0#64)) := by
  refine ExecSteps.trans (n1 := 2) (n2 := 3)
    (movJmp_sound prof s buf code.base b rcx pc.toUInt32 off _ hctx.loaded hE hctx.tf hrip)
    fun s2 h2 => ?_
  have hctx2 := hctx.regStep h2
    (by rw [gprs_get_set_ne _ (by decide)]; exact hctx.rspAt) hctx.spHi
  refine (oocPureWide_top prof s2 code sp buf bw ep woff jccLen epOff spOff hctx2 hin hW h2.rip
    (by rw [h2.proc]; exact hdepth)).mono fun s5 h5 => ?_
  exact (h2.trans h5).gpr_eq (by rw [h2.gpr])

/-! ## `overrunStub`: falling off the end of the text -/

/-- `overrunStub` as `X64Lazy.runtime` emits it (`numSlots` is `ir.numSlots`). -/
def overrunStubEmit (numSlots : Nat) (ooc ep : UInt32) : CodeBuf → CodeBuf := fun b =>
  let b := emitMov32ri b rcx numSlots.toUInt32
  let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le ooc
  let b := emitAlu64ri32 b .sub x64Cu 1
  emitJmpFixup (emitMov32ri b rax ExitCode.executionOverrun.toUInt32) ep

theorem overrunStubEmit_eq (numSlots : Nat) (ooc ep : UInt32) (b : CodeBuf) :
    overrunStubEmit numSlots ooc ep b =
      emitJmpFixup (emitMov32ri (slowMeterEmit ooc numSlots b) rax
        ExitCode.executionOverrun.toUInt32) ep := rfl

/-- **Execution overrun with budget left.** One CU is charged at `pc = numSlots` and the
    epilogue receives `ExitCode.executionOverrun`; with no budget the stub's `jle` instead
    takes `slowMeter_exhausted` to `oocPureShared`. -/
theorem overrunStub_charged (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (ooc : UInt32) (numSlots off jccLen oocOff : Nat) (epilogue : Addr)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hM : SlowMeterLoaded buf base prof.feat b ooc numSlots off jccLen oocOff)
    (hT : MovJmpLoaded buf base prof.feat (slowMeterEmit ooc numSlots b) rax
      ExitCode.executionOverrun.toUInt32
      (off + ((slowMeterHead b numSlots).bytes.size - b.bytes.size) + jccLen + 4) epilogue)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : 0 < (s.cpu.gpr.get x64Cu).toInt) :
    ExecSteps prof 6 s (fun s' =>
      RegStep s s' epilogue
        (((s.cpu.gpr.set rcx (numSlots.toUInt32.toBitVec.setWidth 64)).set x64Cu
          (s.cpu.gpr.get x64Cu - 1#64)).set rax
            (ExitCode.executionOverrun.toUInt32.toBitVec.setWidth 64))) := by
  refine ExecSteps.trans (n1 := 4) (n2 := 2)
    (slowMeter_charged prof s buf base b ooc numSlots off jccLen oocOff hload hM htf hrip hcu)
    fun s4 h4 => ?_
  refine (movJmp_sound prof s4 buf base _ rax _ _ epilogue (h4.loaded hload) hT h4.tf h4.rip).mono
    fun s6 h6 => ?_
  exact (h4.trans h6).gpr_eq (by rw [h4.gpr])

/-! ## Guest reading: `r15` holds the guest `Int64` meter -/

/-- With the guest meter `cu` in `r15`, a funded inline debit (`cost ≤ cu`) leaves `r15`
    holding `cu - cost`. -/
theorem debitBlock_inline_funded_guest (prof : Profile) (s : State) (buf : ByteArray)
    (base : Addr) (b : CodeBuf) (pc cost off : Nat) (cold : Addr) (cu : Int64)
    (hcost : cost < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : DebitInlineLoaded buf base prof.feat b pc cost off cold)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : s.cpu.gpr.get x64Cu = cu.toBitVec)
    (hfund : (cost : Int) ≤ cu.toInt) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((debitInlineRun b pc cost).bytes.size - b.bytes.size) + 5))
        (s.cpu.gpr.set x64Cu (cu - Int64.ofInt (cost : Int)).toBitVec)) :=
  (debitBlock_inline_funded prof s buf base b pc cost off cold hcost hload hL htf hrip
    (by rw [hcu]; exact hfund)).mono fun _ h =>
      h.gpr_eq (by rw [hcu, int64_sub_nat_toBitVec])

/-- With the guest meter `cu` in `r15`, `cu ≤ 0` takes the slow fragment's `jle` to
    `oocPureShared` with the pc in `ecx`: the guest's out-of-compute halt at that pc. -/
theorem slowMeter_exhausted_guest (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (ooc : UInt32) (pos off jccLen oocOff : Nat) (cu : Int64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SlowMeterLoaded buf base prof.feat b ooc pos off jccLen oocOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : s.cpu.gpr.get x64Cu = cu.toBitVec)
    (hooc : cu ≤ 0) :
    ExecSteps prof 3 s (fun s' =>
      RegStep s s' (Addr.add base oocOff)
        (s.cpu.gpr.set rcx (pos.toUInt32.toBitVec.setWidth 64))) :=
  slowMeter_exhausted prof s buf base b ooc pos off jccLen oocOff hload hL htf hrip
    (by rw [hcu]; exact (int64_le_zero_iff cu).mp hooc)

/-- With the guest meter `cu` in `r15`, `¬ cu ≤ 0` charges exactly one CU. -/
theorem slowMeter_charged_guest (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (ooc : UInt32) (pos off jccLen oocOff : Nat) (cu : Int64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SlowMeterLoaded buf base prof.feat b ooc pos off jccLen oocOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : s.cpu.gpr.get x64Cu = cu.toBitVec)
    (hpos : ¬ cu ≤ 0) :
    ExecSteps prof 4 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((slowMeterHead b pos).bytes.size - b.bytes.size) + jccLen + 4))
        ((s.cpu.gpr.set rcx (pos.toUInt32.toBitVec.setWidth 64)).set x64Cu
          (cu - Int64.ofInt 1).toBitVec)) :=
  (slowMeter_charged prof s buf base b ooc pos off jccLen oocOff hload hL htf hrip
    (by
      rw [hcu]
      have hn : ¬ cu.toBitVec.toInt ≤ 0 := fun h => hpos ((int64_le_zero_iff cu).mpr h)
      omega)).mono fun _ h => h.gpr_eq (by rw [hcu]; rfl)

/-- With the guest meter `cu` in `r15`, a funded call-form debit leaves `r15` holding
    `cu - cost`. -/
theorem debitCall_funded_guest_cu (cu : Int64) (cost : Nat) (g : BitVec 64)
    (hcu : g = cu.toBitVec) :
    g - BitVec.ofNat 64 cost = (cu - Int64.ofInt (cost : Int)).toBitVec := by
  rw [hcu, int64_sub_nat_toBitVec]

#trjitt_verify_axioms oocStepWide_funded
#trjitt_verify_axioms oocStepWide_underfunded
#trjitt_verify_axioms debitBlock_call_cb
#trjitt_verify_axioms debitBlock_call_funded
#trjitt_verify_axioms debitBlock_call_underfunded
#trjitt_verify_axioms emitOp_exit_cb
#trjitt_verify_axioms oocPureWide_top
#trjitt_verify_axioms oocPureWide_nested
#trjitt_verify_axioms exit_top_sound
#trjitt_verify_axioms overrunStub_charged
#trjitt_verify_axioms debitBlock_inline_funded_guest
#trjitt_verify_axioms slowMeter_exhausted_guest
#trjitt_verify_axioms slowMeter_charged_guest

end Trjitt.Backend.X64Lazy
