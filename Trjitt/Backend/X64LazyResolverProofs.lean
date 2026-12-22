import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyStackProofs

/-!
# The lazy resolver over `ZellicX86`

`X64Lazy.resolver` is entered with a guest pc in `edx`. Its fast path reads a two-level table
of published entry points and jumps to the entry; a miss saves the guest caller-saved
registers and calls the host to compile the region. The host function is outside the ISA
model: it appears here only as the explicit return contract `LazyResolveReturn`.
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

/-- Decide an equation between register files built from `Gprs.set` chains. -/
macro "gprs_eq" : tactic =>
  `(tactic| (apply gprs_ext; intro r; simp only [gprs_get_set_eq_ite];
             repeat' split
             all_goals simp_all (config := { decide := true })))

theorem emitJmpReg_bytes (b : CodeBuf) (tgt : X64Reg) :
    (emitJmpReg b tgt).bytes = CodeBuf.pushBytes b.bytes ((jmpReg tgt).map byteToU8) := by
  simp only [emitJmpReg, jmpReg, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

/-! ## Index arithmetic of the two-level table -/

theorem zext_shr8 (x : BitVec 32) : (x >>> 8).setWidth 64 = BitVec.ofNat 64 (x.toNat / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem zext_and255 (x : BitVec 32) :
    (x &&& 255#32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  have h : x.toNat &&& (255#32).toNat = x.toNat % 256 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, h, BitVec.toNat_ofNat]

/-- Effective address of `[a + idx*8]` when the index register holds `n`. -/
theorem sib8_ea (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 n * BitVec.ofNat 64 (2 ^ 3) + (0 : Int32).toBitVec.signExtend 64 =
      Addr.add a (8 * n) := by
  have h0 : (0 : Int32).toBitVec.signExtend 64 = 0#64 := by decide
  have hmul : BitVec.ofNat 64 n * BitVec.ofNat 64 (2 ^ 3) = BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mul_comm 8 n]
    exact (Nat.mul_mod n 8 (2 ^ 64)).symm
  rw [h0, BitVec.add_zero, hmul]
  rfl

/-! ## Fast path -/

/-- First fixup-free run: `mov rax, table; mov ecx, edx; shr ecx, 8; mov rax, [rax+rcx*8]; test rax, rax`. -/
def resolverFastA (table : UInt64) (b : CodeBuf) : CodeBuf :=
  emitTest64rr
    (emitMov64rmSib (emitShift32imm (emitMov32rr (emitMov64ri b rax table) rcx rdx) .shr rcx 8)
      rax rax rcx ⟨3, by decide⟩)
    rax rax

/-- Second fixup-free run: `mov ecx, edx; and ecx, 255; mov rax, [rax+rcx*8]; test rax, rax`. -/
def resolverFastB (b : CodeBuf) : CodeBuf :=
  emitTest64rr
    (emitMov64rmSib (emitAlu32ri32 (emitMov32rr b rcx rdx) .and rcx 255) rax rax rcx ⟨3, by decide⟩)
    rax rax

/-- The fast lookup exactly as `X64Lazy.resolver` emits it when `slow = false`. -/
def resolverFastEmit (table : UInt64) (miss : UInt32) : CodeBuf → CodeBuf := fun b =>
  let b := emitMov64ri b rax table
  let b := emitMov32rr b rcx rdx
  let b := emitShift32imm b .shr rcx 8
  let b := emitMov64rmSib b rax rax rcx ⟨3, by decide⟩
  let b := emitJccFixup (emitTest64rr b rax rax) .e miss
  let b := emitMov32rr b rcx rdx
  let b := emitAlu32ri32 b .and rcx 255
  let b := emitMov64rmSib b rax rax rcx ⟨3, by decide⟩
  let b := emitJccFixup (emitTest64rr b rax rax) .e miss
  emitJmpReg b rax

theorem resolverFastEmit_eq (table : UInt64) (miss : UInt32) (b : CodeBuf) :
    resolverFastEmit table miss b =
      emitJmpReg (emitJccFixup (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) .e miss)
        rax := rfl

theorem resolverFastA_bytes (table : UInt64) (b : CodeBuf) :
    (resolverFastA table b).bytes = CodeBuf.pushBytes b.bytes
      ((mov64ri rax table ++ (mov32rr rcx rdx ++ (shift32imm .shr rcx 8 ++
        (mov64rmSib rax rax rcx ⟨3, by decide⟩ ++ test64rr rax rax)))).map byteToU8) := by
  unfold resolverFastA
  rw [emitTest64rr_bytes, emitMov64rmSib_bytes, emitShift32imm_bytes, emitMov32rr_bytes,
      emitMov64ri_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem resolverFastB_bytes (b : CodeBuf) :
    (resolverFastB b).bytes = CodeBuf.pushBytes b.bytes
      ((mov32rr rcx rdx ++ (alu32ri32 .and rcx 255 ++
        (mov64rmSib rax rax rcx ⟨3, by decide⟩ ++ test64rr rax rax))).map byteToU8) := by
  unfold resolverFastB
  rw [emitTest64rr_bytes, emitMov64rmSib_bytes, emitAlu32ri32_bytes, emitMov32rr_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- Placement of the fast lookup in a linked image: two runs, two linked `je miss`, `jmp rax`. -/
structure ResolverFastLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat) : Prop where
  segA : EmittedAt b (resolverFastA table b) buf off
  jcc1 : X64JccResolved buf base feat
           (off + ((resolverFastA table b).bytes.size - b.bytes.size)) j1 missOff .e
  segB : EmittedAt (emitJccFixup (resolverFastA table b) .e miss)
           (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) buf
           (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1)
  jcc2 : X64JccResolved buf base feat
           (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1 +
             ((resolverFastB (emitJccFixup (resolverFastA table b) .e miss)).bytes.size -
               (emitJccFixup (resolverFastA table b) .e miss).bytes.size)) j2 missOff .e
  jmp  : EmittedAt
           (emitJccFixup (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) .e miss)
           (resolverFastEmit table miss b) buf
           (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1 +
             ((resolverFastB (emitJccFixup (resolverFastA table b) .e miss)).bytes.size -
               (emitJccFixup (resolverFastA table b) .e miss).bytes.size) + j2)

/-- What the fast path reads for guest pc `pc`: the level-1 slot `table[pc >>> 8]` holds
    `l2ptr`; when that is nonzero, the level-2 slot `l2ptr[pc &&& 255]` holds `entry`. A zero in
    either slot means the pc has no published entry. -/
structure LazyTableAt (feat : Features) (s : State) (table : UInt64) (l1 l2 : HostSpan)
    (pc : UInt32) (l2ptr entry : BitVec 64) : Prop where
  l1base : l1.base = table.toBitVec
  l1in   : 8 * (pc.toNat / 256) + 8 ≤ l1.len
  l1perm : X86SpanPerm feat s l1 .read
  l1val  : ZellicX86.ofBytesLE 64
             (readBytes s.proc.mm.mem (Addr.add l1.base (8 * (pc.toNat / 256))) 8) = l2ptr
  l2base : l2ptr ≠ 0#64 → l2.base = l2ptr
  l2in   : l2ptr ≠ 0#64 → 8 * (pc.toNat % 256) + 8 ≤ l2.len
  l2perm : l2ptr ≠ 0#64 → X86SpanPerm feat s l2 .read
  l2val  : l2ptr ≠ 0#64 → ZellicX86.ofBytesLE 64
             (readBytes s.proc.mm.mem (Addr.add l2.base (8 * (pc.toNat % 256))) 8) = entry

/-- The whole table as the runtime sees it: every pc below `n` has a readable pair of slots,
    the second holding `entryOf pc` (0 when unpublished). -/
def LazyTable (feat : Features) (s : State) (table : UInt64) (l1 : HostSpan) (n : Nat)
    (entryOf : UInt32 → BitVec 64) : Prop :=
  ∀ pc : UInt32, pc.toNat < n →
    ∃ (l2 : HostSpan) (l2ptr : BitVec 64), LazyTableAt feat s table l1 l2 pc l2ptr (entryOf pc)

private theorem resolverFast_first (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat)
    (l1 l2 : HostSpan) (pc : UInt32) (l2ptr entry : BitVec 64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : ResolverFastLoaded buf base prof.feat b table miss off j1 j2 missOff)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc l2ptr entry) :
    ExecSteps prof 5 s (fun s5 =>
      RegStep s s5 (Addr.add base (off + ((resolverFastA table b).bytes.size - b.bytes.size)))
        ((s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat / 256))).set rax l2ptr) ∧
      ({ s5.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = (l2ptr == 0#64)) := by
  obtain ⟨hB, hsz⟩ := hL.segA.to_bytesAt hload (resolverFastA_bytes table b)
  have hB1 := hB.next (n := 10) rfl
  have hB2 := hB1.next (n := 2) rfl
  have hB3 := hB2.next (n := 3) rfl
  have hB4 := hB3.next (n := 4) rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (rstep_mov64ri prof s rax table htf (by rw [hrip]; exact hB.append_left)) fun s1 h1 => ?_
  have hrip1 := rip_next (n := 10) h1.rip hrip rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_mov32rr prof s1 rcx rdx h1.tf (by rw [hrip1]; exact h1.bytesAt hB1.append_left))
    fun s2 h2 => ?_
  have h12 := h1.trans h2
  have hrip2 := rip_next (n := 2) h12.rip hrip1 rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_shift32imm prof s2 .shr rcx 8 h12.tf (by rw [hrip2]; exact h12.bytesAt hB2.append_left))
    fun s3 h3 => ?_
  have h13 := h12.trans h3
  have hrip3 := rip_next (n := 3) h13.rip hrip2 rfl
  have hrdx1 : s1.cpu.gpr.get rdx = pc.toBitVec.setWidth 64 := by
    rw [h1.gpr, gprs_get_set_ne _ (by decide), hedx]
  have hrcx2 : s2.cpu.gpr.get rcx = pc.toBitVec.setWidth 64 := by
    rw [h12.gpr, gprs_get_set_self, hrdx1, zext32_trunc]
  have hg3 : s3.cpu.gpr =
      (s.cpu.gpr.set rax table.toBitVec).set rcx (BitVec.ofNat 64 (pc.toNat / 256)) := by
    rw [h13.gpr, hrcx2, zext32_trunc, h12.gpr, gprs_set_set_self, h1.gpr]
    exact congrArg _ (zext_shr8 pc.toBitVec)
  have hrax3 : s3.cpu.gpr.get rax = table.toBitVec := by
    rw [hg3, gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hrcx3 : s3.cpu.gpr.get rcx = BitVec.ofNat 64 (pc.toNat / 256) := by
    rw [hg3, gprs_get_set_self]
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov64rmSib prof s3 rax rax rcx ⟨3, by decide⟩ 0 (by decide) l1 (8 * (pc.toNat / 256))
      h13.tf (by rw [h13.ac]; exact hac) (h13.spanPerm hT.l1perm) hT.l1in
      (by rw [hrax3, hrcx3, ← hT.l1base]; exact sib8_ea _ _)
      (by rw [hrip3]; exact h13.bytesAt hB3.append_left)) fun s4 h4 => ?_
  have h14 := h13.trans h4
  have hrip4 := rip_next (n := 4) h14.rip hrip3 rfl
  have hg4 : s4.cpu.gpr = (s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat / 256))).set rax l2ptr := by
    rw [h14.gpr, h13.proc, hT.l1val, hg3]
    gprs_eq
  refine (rstep_test64rr prof s4 rax rax h14.tf (by rw [hrip4]; exact h14.bytesAt hB4)).mono
    fun s5 ⟨h5, af, hfl5⟩ => ?_
  have h15 := h14.trans h5
  refine ⟨(h15.rip_eq (by rw [hrip4, addr_add_add, hsz]; rfl)).gpr_eq hg4, ?_⟩
  rw [rflags_cond_rf_false, hfl5]
  change (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, BitVec.and_self, hg4, gprs_get_set_self]

/-- **Miss at level 1.** `table[pc >>> 8] = 0`: control reaches the miss label with `edx`
    (the pc) and every register but `rax`, `rcx` untouched. -/
theorem resolver_fast_miss1 (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat)
    (l1 l2 : HostSpan) (pc : UInt32) (entry : BitVec 64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : ResolverFastLoaded buf base prof.feat b table miss off j1 j2 missOff)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc 0#64 entry) :
    ExecSteps prof 6 s (fun s' =>
      RegStep s s' (Addr.add base missOff)
        ((s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat / 256))).set rax 0#64)) := by
  refine ExecSteps.trans (n1 := 5) (n2 := 1)
    (resolverFast_first prof s buf base b table miss off j1 j2 missOff l1 l2 pc 0#64 entry
      hload hL htf hac hrip hedx hT) fun s5 ⟨h5, hcond⟩ => ?_
  have he : ({ s5.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = true := by
    rw [hcond]; rfl
  refine (rstep_jccResolved prof s5 buf base _ j1 missOff .e (h5.loaded hload) h5.tf h5.rip
    hL.jcc1).mono fun s6 h6 => ?_
  have h6' : RegStep s5 s6 (Addr.add base missOff) s5.cpu.gpr := by
    simpa only [he, ↓reduceIte] using h6
  exact (h5.trans h6').gpr_eq h5.gpr

private theorem resolverFast_second (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat)
    (l1 l2 : HostSpan) (pc : UInt32) (l2ptr entry : BitVec 64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : ResolverFastLoaded buf base prof.feat b table miss off j1 j2 missOff)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc l2ptr entry)
    (hl2 : l2ptr ≠ 0#64) :
    ExecSteps prof 10 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1 +
          ((resolverFastB (emitJccFixup (resolverFastA table b) .e miss)).bytes.size -
            (emitJccFixup (resolverFastA table b) .e miss).bytes.size)))
        ((s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat % 256))).set rax entry) ∧
      ({ s'.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = (entry == 0#64)) := by
  refine ExecSteps.trans (n1 := 5) (n2 := 5)
    (resolverFast_first prof s buf base b table miss off j1 j2 missOff l1 l2 pc l2ptr entry
      hload hL htf hac hrip hedx hT) fun s5 ⟨h5, hcond⟩ => ?_
  have he : ({ s5.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = false := by
    rw [hcond]; exact beq_eq_false_iff_ne.mpr hl2
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (rstep_jccResolved prof s5 buf base _ j1 missOff .e (h5.loaded hload) h5.tf h5.rip hL.jcc1)
    fun s6 h6 => ?_
  have h6' : RegStep s5 s6
      (Addr.add base (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1))
      s5.cpu.gpr := by
    simpa only [he, Bool.false_eq_true, ↓reduceIte] using h6
  have h16 := h5.trans h6'
  have hload6 := h16.loaded hload
  obtain ⟨hB, hsz⟩ := hL.segB.to_bytesAt hload6
    (resolverFastB_bytes (emitJccFixup (resolverFastA table b) .e miss))
  have hB1 := hB.next (n := 2) rfl
  have hB2 := hB1.next (n := 6) rfl
  have hB3 := hB2.next (n := 4) rfl
  have hg6 : s6.cpu.gpr = (s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat / 256))).set rax l2ptr := by
    rw [h16.gpr, h5.gpr]
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_mov32rr prof s6 rcx rdx h16.tf (by rw [h16.rip]; exact hB.append_left)) fun s7 h7 => ?_
  have hrip7 := rip_next (n := 2) h7.rip h16.rip rfl
  have hrdx6 : s6.cpu.gpr.get rdx = pc.toBitVec.setWidth 64 := by
    rw [hg6, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hedx]
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_alu32ri32 prof s7 .and (by decide) rcx 255 h7.tf
      (by rw [hrip7]; exact h7.bytesAt hB1.append_left)) fun s8 h8 => ?_
  have h78 := h7.trans h8
  have hrip8 := rip_next (n := 6) h78.rip hrip7 rfl
  have hrcx7 : s7.cpu.gpr.get rcx = pc.toBitVec.setWidth 64 := by
    rw [h7.gpr, gprs_get_set_self, hrdx6, zext32_trunc]
  have hg8 : s8.cpu.gpr = (s.cpu.gpr.set rax l2ptr).set rcx (BitVec.ofNat 64 (pc.toNat % 256)) := by
    rw [h78.gpr, hrcx7, zext32_trunc, h7.gpr, gprs_set_set_self, hg6]
    have hv : (evalX64Alu X64AluOp.and pc.toBitVec (255 : Int32).toBitVec).setWidth 64 =
        BitVec.ofNat 64 (pc.toNat % 256) := zext_and255 pc.toBitVec
    rw [hv]
    gprs_eq
  have hrax8 : s8.cpu.gpr.get rax = l2ptr := by
    rw [hg8, gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hrcx8 : s8.cpu.gpr.get rcx = BitVec.ofNat 64 (pc.toNat % 256) := by
    rw [hg8, gprs_get_set_self]
  have h68 := h16.trans h78
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov64rmSib prof s8 rax rax rcx ⟨3, by decide⟩ 0 (by decide) l2 (8 * (pc.toNat % 256))
      h78.tf (by rw [h68.ac]; exact hac) (h68.spanPerm (hT.l2perm hl2)) (hT.l2in hl2)
      (by rw [hrax8, hrcx8, ← hT.l2base hl2]; exact sib8_ea _ _)
      (by rw [hrip8]; exact h78.bytesAt hB2.append_left)) fun s9 h9 => ?_
  have h69 := h68.trans h9
  have hrip9 := rip_next (n := 4) h9.rip hrip8 rfl
  have hg9 : s9.cpu.gpr = (s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat % 256))).set rax entry := by
    rw [h9.gpr, h68.proc, hT.l2val hl2, hg8]
    gprs_eq
  refine (rstep_test64rr prof s9 rax rax h9.tf
    (by rw [hrip9]; exact (h78.trans h9).bytesAt hB3)).mono fun s10 ⟨h10, af, hfl10⟩ => ?_
  refine ⟨((h69.trans h10).rip_eq (by rw [hrip9, addr_add_add, hsz]; rfl)).gpr_eq hg9, ?_⟩
  rw [rflags_cond_rf_false, hfl10]
  change (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, BitVec.and_self, hg9, gprs_get_set_self]

/-- **Miss at level 2.** The level-1 slot is populated but `l2[pc &&& 255] = 0`: control
    reaches the miss label with the pc still in `edx`. -/
theorem resolver_fast_miss2 (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat)
    (l1 l2 : HostSpan) (pc : UInt32) (l2ptr : BitVec 64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : ResolverFastLoaded buf base prof.feat b table miss off j1 j2 missOff)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc l2ptr 0#64)
    (hl2 : l2ptr ≠ 0#64) :
    ExecSteps prof 11 s (fun s' =>
      RegStep s s' (Addr.add base missOff)
        ((s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat % 256))).set rax 0#64)) := by
  refine ExecSteps.trans (n1 := 10) (n2 := 1)
    (resolverFast_second prof s buf base b table miss off j1 j2 missOff l1 l2 pc l2ptr 0#64
      hload hL htf hac hrip hedx hT hl2) fun s10 ⟨h10, hcond⟩ => ?_
  have he : ({ s10.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = true := by
    rw [hcond]; rfl
  refine (rstep_jccResolved prof s10 buf base _ j2 missOff .e (h10.loaded hload) h10.tf h10.rip
    hL.jcc2).mono fun s11 h11 => ?_
  have h11' : RegStep s10 s11 (Addr.add base missOff) s10.cpu.gpr := by
    simpa only [he, ↓reduceIte] using h11
  exact (h10.trans h11').gpr_eq h10.gpr

/-- **Hit.** Both slots populated: twelve instructions land on exactly the published entry.
    Memory, `rsp`, `rbp`, `r15`, `edx` (the pc) and every guest register are untouched; only
    `rax` (the entry) and `rcx` (the level-2 index) change. -/
theorem resolver_fast_hit (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (b : CodeBuf) (table : UInt64) (miss : UInt32) (off j1 j2 missOff : Nat)
    (l1 l2 : HostSpan) (pc : UInt32) (l2ptr entry : BitVec 64)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : ResolverFastLoaded buf base prof.feat b table miss off j1 j2 missOff)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc l2ptr entry)
    (hl2 : l2ptr ≠ 0#64) (hentry : entry ≠ 0#64)
    (hcan : Addr.canonical prof.feat.la57 entry = true) :
    ExecSteps prof 12 s (fun s' =>
      RegStep s s' entry
        ((s.cpu.gpr.set rcx (BitVec.ofNat 64 (pc.toNat % 256))).set rax entry)) := by
  refine ExecSteps.trans (n1 := 10) (n2 := 2)
    (resolverFast_second prof s buf base b table miss off j1 j2 missOff l1 l2 pc l2ptr entry
      hload hL htf hac hrip hedx hT hl2) fun s10 ⟨h10, hcond⟩ => ?_
  have he : ({ s10.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = false := by
    rw [hcond]; exact beq_eq_false_iff_ne.mpr hentry
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_jccResolved prof s10 buf base _ j2 missOff .e (h10.loaded hload) h10.tf h10.rip
      hL.jcc2) fun s11 h11 => ?_
  have h11' : RegStep s10 s11
      (Addr.add base (off + ((resolverFastA table b).bytes.size - b.bytes.size) + j1 +
        ((resolverFastB (emitJccFixup (resolverFastA table b) .e miss)).bytes.size -
          (emitJccFixup (resolverFastA table b) .e miss).bytes.size) + j2))
      s10.cpu.gpr := by
    simpa only [he, Bool.false_eq_true, ↓reduceIte] using h11
  have h1_11 := h10.trans h11'
  obtain ⟨hBj, -⟩ := hL.jmp.to_bytesAt (h1_11.loaded hload)
    (by rw [resolverFastEmit_eq]; exact emitJmpReg_bytes _ rax)
  have hrax11 : s11.cpu.gpr.get rax = entry := by
    rw [h1_11.gpr, h10.gpr, gprs_get_set_self]
  refine (rstep_jmpReg prof s11 rax h1_11.tf (by rw [hrax11]; exact hcan)
    (by rw [h1_11.rip]; exact hBj)).mono fun s12 h12 => ?_
  exact ((h1_11.trans h12).rip_eq hrax11).gpr_eq (by rw [h1_11.gpr, h10.gpr])

/-- The hit keeps the guest register relation: no guest register lives in `rax` or `rcx`. -/
theorem regStep_simRel_of_rax_rcx {vm : VmState} {s s' : State} {rip : Addr}
    {vc va : BitVec 64}
    (h : RegStep s s' rip ((s.cpu.gpr.set rcx vc).set rax va)) (hrel : X64SimRel vm s) :
    X64SimRel vm s' :=
  ⟨h.tf, hrel.2.1, fun i => by
    rw [h.gpr, gprs_get_set_ne _ (hostReg_ne_rax i).symm, gprs_get_set_ne _ (hostReg_ne_rcx i).symm]
    exact hrel.2.2 i⟩

#trjitt_verify_axioms resolver_fast_miss1
#trjitt_verify_axioms resolver_fast_miss2
#trjitt_verify_axioms resolver_fast_hit
#trjitt_verify_axioms regStep_simRel_of_rax_rcx

end Trjitt.Backend.X64Lazy
