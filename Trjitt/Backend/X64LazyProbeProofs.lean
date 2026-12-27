import Trjitt.Backend.X64LazyProbeTable
import Trjitt.Backend.X64LazyStageProofs

/-!
# The window probes honour `ProbeContract` on a hit

`emitSingleton` (one access) and `emitRunProbe` (a coalesced run) look the guest address up in
the frame's region table and return the host address in `rdx`. For a program whose regions sit at
their canonical addresses every valid window hits, and the emitted instructions, executed over
`ZellicX86`, satisfy `ProbeContract`: this discharges the hypothesis the call-site theorems of
`X64LazyAccessProofs` carry.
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

/-! ## Walking the probe's straight-line code -/

/-- A register the probe may clobber. -/
def ProbeScratch (r : X64Reg) : Prop := r = rdx ∨ r = rcx ∨ r = rax

/-- Position inside a probe: `off` bytes into the image, memory and stack pointer as in `s0`,
    only `rdx`, `rcx`, `rax` changed since. -/
structure Cur (feat : Features) (code sp : HostSpan) (buf : ByteArray) (spOff : Nat) (s0 s : State)
    (off : Nat) : Prop where
  ctx  : StackCtx feat s code sp buf spOff
  rip  : s.cpu.rip = Addr.add code.base off
  proc : s.proc = s0.proc
  pkru : s.cpu.pkru = s0.cpu.pkru
  keep : ∀ r, ¬ ProbeScratch r → s.cpu.gpr.get r = s0.cpu.gpr.get r

theorem Cur.step {feat : Features} {code sp : HostSpan} {buf : ByteArray} {spOff : Nat}
    {s0 s s' : State} {off n : Nat} {g : Gprs} (h : Cur feat code sp buf spOff s0 s off)
    (hs : RegStep s s' (Addr.add s.cpu.rip n) g)
    (hg : ∀ r, ¬ ProbeScratch r → g.get r = s.cpu.gpr.get r) :
    Cur feat code sp buf spOff s0 s' (off + n) where
  ctx := h.ctx.regStep hs (by rw [hg rsp (by unfold ProbeScratch; decide)]; exact h.ctx.rspAt)
    h.ctx.spHi
  rip := by rw [hs.rip, h.rip, addr_add_add]
  proc := hs.proc.trans h.proc
  pkru := hs.pkru.trans h.pkru
  keep r hr := by rw [hs.gpr, hg r hr, h.keep r hr]

theorem Cur.flags {feat : Features} {code sp : HostSpan} {buf : ByteArray} {spOff : Nat}
    {s0 s s' : State} {off n : Nat} (h : Cur feat code sp buf spOff s0 s off)
    (hs : RegStep s s' (Addr.add s.cpu.rip n) s.cpu.gpr) :
    Cur feat code sp buf spOff s0 s' (off + n) := h.step hs fun _ _ => rfl

theorem set_scratch {g : Gprs} {d : X64Reg} {v : BitVec 64} (hd : ProbeScratch d) (r : X64Reg)
    (hr : ¬ ProbeScratch r) : (g.set d v).get r = g.get r :=
  gprs_get_set_ne g (fun h : d = r => hr (by rw [← h]; exact hd)) v

/-- A linked branch that is not taken. -/
theorem Cur.jccFalls {prof : Profile} {code sp : HostSpan} {buf : ByteArray} {spOff : Nat}
    {s0 s : State} {off jl missOff : Nat} {cc : X64Cond}
    (h : Cur prof.feat code sp buf spOff s0 s off)
    (hj : X64JccResolved buf code.base prof.feat off jl missOff cc)
    (hc : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = false) :
    ExecReach prof s (fun s' => Cur prof.feat code sp buf spOff s0 s' (off + jl) ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecReach.of_steps ((rstep_jccResolved prof s buf code.base off jl missOff cc h.ctx.loaded
    h.ctx.tf h.rip hj).mono fun s' hs => ?_)
  have hs' : RegStep s s' (Addr.add s.cpu.rip jl) s.cpu.gpr := by
    simpa only [hc, Bool.false_eq_true, ↓reduceIte, h.rip, addr_add_add] using hs
  exact ⟨h.flags hs', hs'.gpr⟩

/-- The region tables of the frame, as the runtime's entry code fills them, seen from `rsp` after
    the probe has saved `rcx`. -/
structure TablesAt (ver : Version) (cfg : AgaveConfig) (arena : NativeArena) (m : GuestMem)
    (mem : ZellicX86.Memory) (spOff entryOff : Nat) : Prop where
  slotIn : spOff + 72 ≤ arena.hostSpSpan.len
  slot : ZellicX86.ofBytesLE 64 (readBytes mem (Addr.add arena.hostSpSpan.base (spOff + 64)) 8) =
    Addr.add arena.hostSpSpan.base entryOff
  tblIn : entryOff + 216 ≤ arena.hostSpSpan.len
  ro : X64IndexedTableLoaded ver cfg arena m false entryOff 56 mem
  wr : X64IndexedTableLoaded ver cfg arena m true entryOff 136 mem

/-- Byte offset of the read or write table in the entry frame. -/
def tblOff (wr : Bool) : Nat := if wr then 136 else 56

theorem TablesAt.table {ver : Version} {cfg : AgaveConfig} {arena : NativeArena} {m : GuestMem}
    {mem : ZellicX86.Memory} {spOff entryOff : Nat} (h : TablesAt ver cfg arena m mem spOff entryOff)
    (wr : Bool) : X64IndexedTableLoaded ver cfg arena m wr entryOff (tblOff wr) mem := by
  cases wr
  · exact h.ro
  · exact h.wr

/-- `mov rcx, rdx; shr rcx, 32; cmp ecx, 4; ja`: `rcx` holds the table index, and for a hit the
    branch falls through. -/
theorem probe_tag (prof : Profile) (code sp : HostSpan) (buf : ByteArray) (spOff : Nat)
    (s0 s : State) (off jl missOff : Nat) (v : UInt64) (tag hostOff span size : Nat)
    (hit : TableHit v tag hostOff span size) (h : Cur prof.feat code sp buf spOff s0 s off)
    (hrdx : s.cpu.gpr.get rdx = v.toBitVec)
    (hcode : BytesAt prof.feat s (Addr.add code.base off)
      (mov64rr rcx rdx ++ (shift64imm .shr rcx 32 ++ alu32ri32 .cmp rcx 4)))
    (hj : X64JccResolved buf code.base prof.feat (off + 10) jl missOff .a) :
    ExecReach prof s (fun s' => Cur prof.feat code sp buf spOff s0 s' (off + 10 + jl) ∧
      s'.cpu.gpr.get rcx = BitVec.ofNat 64 tag ∧ s'.cpu.gpr.get rdx = v.toBitVec ∧
      s'.cpu.gpr.get rax = s.cpu.gpr.get rax) := by
  have hB1 := hcode.next (n := 3) rfl
  have hB2 := hB1.next (n := 4) rfl
  have htagv : v.toBitVec >>> 32 = BitVec.ofNat 64 tag := by
    apply BitVec.eq_of_toNat_eq
    have h1 := hit.addr; have h2 := hit.tagLe; have h3 := hit.fits; have h4 := hit.small
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, h1,
      Nat.shiftRight_eq_div_pow]
    omega
  refine (ExecReach.of_steps (step_mov64rr_ac prof s rcx rdx h.ctx.tf
    (by rw [h.rip]; exact hcode.append_left))).trans fun s1 ⟨hs1, _⟩ => ?_
  have c1 : Cur prof.feat code sp buf spOff s0 s1 (off + 3) :=
    h.step hs1.regStep (set_scratch (Or.inr (Or.inl rfl)))
  refine (ExecReach.of_steps (step_shift64imm prof s1 .shr rcx 32 c1.ctx.tf
    (by rw [c1.rip]; exact hs1.regStep.bytesAt hB1.append_left))).trans fun s2 hs2 => ?_
  have c2 : Cur prof.feat code sp buf spOff s0 s2 (off + 3 + 4) :=
    c1.step hs2.regStep (set_scratch (Or.inr (Or.inl rfl)))
  have hrcx2 : s2.cpu.gpr.get rcx = BitVec.ofNat 64 tag := by
    rw [hs2.gprs_eq, gprs_get_set_self, hs1.gprs_eq, gprs_get_set_self, hrdx]
    exact htagv
  have hk2 : ∀ r, r ≠ rcx → s2.cpu.gpr.get r = s.cpu.gpr.get r := fun r hr => by
    rw [hs2.gprs_eq, gprs_get_set_ne _ (Ne.symm hr), hs1.gprs_eq, gprs_get_set_ne _ (Ne.symm hr)]
  refine (ExecReach.of_steps (step_cmp32ri32 prof s2 rcx 4 c2.ctx.tf
    (by rw [c2.rip]; exact hs2.regStep.bytesAt (hs1.regStep.bytesAt hB2)))).trans
    fun s3 ⟨hs3, hfl3⟩ => ?_
  have c3 : Cur prof.feat code sp buf spOff s0 s3 (off + 10) := c2.flags hs3.regStep
  refine (c3.jccFalls hj ?_).mono fun s4 ⟨c4, hg4⟩ => ⟨c4, ?_, ?_, ?_⟩
  · rw [hfl3, cond_a_sub, hrcx2]
    have := hit.tagLe
    simp only [decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change ¬ 4 < _
    omega
  · rw [hg4, hs3.gprs_eq, hrcx2]
  · rw [hg4, hs3.gprs_eq, hk2 _ (by decide), hrdx]
  · rw [hg4, hs3.gprs_eq, hk2 _ (by decide)]

/-- Add the address of the entry frame to a scaled region tag. -/
private theorem probe_row (prof : Profile) (arena : NativeArena) (buf : ByteArray) (spOff entryOff : Nat)
    (ver : Version) (cfg : AgaveConfig) (m : GuestMem) (s0 s1 : State) (off tag : Nat)
    (hT : TablesAt ver cfg arena m s0.proc.mm.mem spOff entryOff)
    (c1 : Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s1 off)
    (hrcx1 : s1.cpu.gpr.get rcx = BitVec.ofNat 64 (tag * 16))
    (hcode : BytesAt prof.feat s1 (Addr.add arena.codeSpan.base off)
      (add64rm rcx rsp (frameOffEntryRsp + 16))) :
    ExecReach prof s1 (fun s' =>
      Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s' (off + 5) ∧
      s'.cpu.gpr.get rcx = Addr.add arena.hostSpSpan.base (entryOff + tag * 16) ∧
      s'.cpu.gpr.get rdx = s1.cpu.gpr.get rdx ∧ s'.cpu.gpr.get rax = s1.cpu.gpr.get rax) := by
  have hea : s1.cpu.gpr.get rsp + (frameOffEntryRsp + 16 : Int32).toBitVec.signExtend 64 =
      Addr.add arena.hostSpSpan.base (spOff + 64) := by
    rw [c1.ctx.rspAt, show (frameOffEntryRsp + 16 : Int32).toBitVec.signExtend 64 =
      BitVec.ofNat 64 64 by decide, addr_add_bv]
  refine (ExecReach.of_steps (step_add64rm_ac prof s1 rcx rsp (frameOffEntryRsp + 16)
    arena.hostSpSpan (spOff + 64) c1.ctx.tf c1.ctx.ac c1.ctx.permR (by have := hT.slotIn; omega) hea
    (by rw [c1.rip]; exact hcode))).mono fun s2 ⟨hs2, _⟩ => ?_
  refine ⟨c1.step hs2.regStep (set_scratch (Or.inr (Or.inl rfl))), ?_, ?_, ?_⟩
  · rw [hs2.gprs_eq, gprs_get_set_self, hrcx1, c1.proc, hT.slot, BitVec.add_comm, addr_add_bv]
  · rw [hs2.gprs_eq, gprs_get_set_ne _ (by decide)]
  · rw [hs2.gprs_eq, gprs_get_set_ne _ (by decide)]

/-- `shl ecx, 4; add rcx, [rsp + 64]`: `rcx` points at the frame's tables, `tag` entries in. -/
theorem probe_entry (prof : Profile) (arena : NativeArena) (buf : ByteArray) (spOff entryOff : Nat)
    (ver : Version) (cfg : AgaveConfig) (m : GuestMem) (s0 s : State) (off tag : Nat)
    (hT : TablesAt ver cfg arena m s0.proc.mm.mem spOff entryOff)
    (h : Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s off) (htag : tag ≤ 4)
    (hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 tag)
    (hcode : BytesAt prof.feat s (Addr.add arena.codeSpan.base off)
      (shift32imm .shl rcx 4 ++ add64rm rcx rsp (frameOffEntryRsp + 16))) :
    ExecReach prof s (fun s' =>
      Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s' (off + 8) ∧
      s'.cpu.gpr.get rcx = Addr.add arena.hostSpSpan.base (entryOff + tag * 16) ∧
      s'.cpu.gpr.get rdx = s.cpu.gpr.get rdx ∧ s'.cpu.gpr.get rax = s.cpu.gpr.get rax) := by
  have hB1 := hcode.next (n := 3) rfl
  refine (ExecReach.of_steps (rstep_shift32imm prof s .shl rcx 4 h.ctx.tf
    (by rw [h.rip]; exact hcode.append_left))).trans fun s1 hs1 => ?_
  have c1 : Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s1 (off + 3) :=
    h.step hs1 (set_scratch (Or.inr (Or.inl rfl)))
  have hrcx1 : s1.cpu.gpr.get rcx = BitVec.ofNat 64 (tag * 16) := by
    rw [hs1.gpr, gprs_get_set_self, hrcx]
    have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> decide
  refine (probe_row prof arena buf _ entryOff ver cfg m s0 s1 _ tag hT c1 hrcx1
    (hs1.bytesAt hB1)).mono fun s2 ⟨c2, hr, hd, ha⟩ => ?_
  exact ⟨c2, hr, by rw [hd, hs1.gpr, gprs_get_set_ne _ (by decide)],
    by rw [ha, hs1.gpr, gprs_get_set_ne _ (by decide)]⟩

/-- The displacement of a table field, as the emitter writes it. -/
theorem tbl_ea (arena : NativeArena) (entryOff tag : Nat) (d : Int32) (n : Nat)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 n) :
    Addr.add arena.hostSpSpan.base (entryOff + tag * 16) + d.toBitVec.signExtend 64 =
      Addr.add arena.hostSpSpan.base (entryOff + n + tag * 16) := by
  rw [hd, addr_add_bv]; congr 1; omega

/-- `add rdx, [rcx + tbl]; pop rcx; ret`: back at the call site with the host address in `rdx`. -/
theorem probe_return (prof : Profile) (arena : NativeArena) (buf : ByteArray) (spOff entryOff : Nat)
    (ver : Version) (cfg : AgaveConfig) (m : GuestMem) (s0 s : State) (off tag : Nat) (wr : Bool)
    (d : Int32) (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 (tblOff wr)) (retAddr : Addr)
    (hT : TablesAt ver cfg arena m s0.proc.mm.mem spOff entryOff)
    (h : Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s off) (htag : tag ≤ 4)
    (hrcx : s.cpu.gpr.get rcx = Addr.add arena.hostSpSpan.base (entryOff + tag * 16))
    (hret : ZellicX86.ofBytesLE 64
      (readBytes s0.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 8)) 8) = retAddr)
    (hcan : Addr.canonical prof.feat.la57 retAddr = true)
    (hcode : BytesAt prof.feat s (Addr.add arena.codeSpan.base off)
      (add64rm rdx rcx d ++ (Trjitt.Emit.X64Encoder.pop64 rcx ++ ret))) :
    ExecReach prof s (fun s' =>
      StackCtx prof.feat s' arena.codeSpan arena.hostSpSpan buf (spOff + 16) ∧
      s'.cpu.rip = retAddr ∧ s'.proc = s0.proc ∧ s'.cpu.pkru = s0.cpu.pkru ∧
      s'.cpu.gpr.get rdx = s.cpu.gpr.get rdx + (mkRegionTableEntry ver cfg arena m wr tag).adjBase ∧
      ∀ r, ¬ ProbeScratch r → r ≠ rsp → s'.cpu.gpr.get r = s0.cpu.gpr.get r) := by
  have hslot := hT.slotIn
  have htbl := hT.tblIn
  have hwle : tblOff wr ≤ 136 := by cases wr <;> decide
  have hB1 := hcode.next rfl
  have hB2 := hB1.next (n := 1) rfl
  refine (ExecReach.of_steps (step_add64rm_ac prof s rdx rcx d arena.hostSpSpan
    (entryOff + tblOff wr + tag * 16) h.ctx.tf h.ctx.ac h.ctx.permR (by omega)
    (by rw [hrcx]; exact tbl_ea arena entryOff tag d _ hd)
    (by rw [h.rip]; exact hcode.append_left))).trans fun s1 ⟨hs1, _⟩ => ?_
  have c1 := h.step hs1.regStep (set_scratch (Or.inl rfl))
  have hrdx1 : s1.cpu.gpr.get rdx =
      s.cpu.gpr.get rdx + (mkRegionTableEntry ver cfg arena m wr tag).adjBase := by
    rw [hs1.gprs_eq, gprs_get_set_self, h.proc, (hT.table wr tag htag).1]
  refine (ExecReach.of_steps (rstep_pop64 prof s1 rcx arena.hostSpSpan spOff c1.ctx.tf c1.ctx.ac
    c1.ctx.permR (by omega) c1.ctx.rspAt
    (by rw [c1.rip]; exact hs1.regStep.bytesAt hB1.append_left))).trans fun s2 hs2 => ?_
  have hctx2 := c1.ctx.regStep hs2 (spOff' := spOff + 8)
    (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (by omega)
  have hproc2 : s2.proc = s0.proc := hs2.proc.trans c1.proc
  have hrip2 := rip_next (n := 1) hs2.rip c1.rip rfl
  refine (ExecReach.of_steps (rstep_ret prof s2 arena.hostSpSpan (spOff + 8) hctx2.tf hctx2.ac
    hctx2.shstk hctx2.permR (by omega) hctx2.rspAt (by rw [hproc2, hret]; exact hcan)
    (by rw [hrip2]; exact hs2.bytesAt (hs1.regStep.bytesAt hB2)))).mono fun s3 hs3 => ?_
  refine ⟨hctx2.regStep hs3 (by rw [gprs_get_set_self]) (by omega), by rw [hs3.rip, hproc2, hret],
    hs3.proc.trans hproc2, hs3.pkru.trans (hs2.pkru.trans c1.pkru), ?_, fun r hr hrsp => ?_⟩
  · rw [hs3.gpr, gprs_get_set_ne _ (by decide), hs2.gpr, gprs_get_set_ne _ (by decide),
      gprs_get_set_ne _ (by decide), hrdx1]
  · have hrc : r ≠ rcx := fun h => hr (Or.inr (Or.inl h))
    rw [hs3.gpr, gprs_get_set_ne _ (Ne.symm hrsp), hs2.gpr, gprs_get_set_ne _ (Ne.symm hrc),
      gprs_get_set_ne _ (Ne.symm hrsp), c1.keep r hr]

/-! ## Entering a probe and returning from it -/

/-- What a probe needs of the host frame beyond `ProbeEntry`: canonical regions, an accessible
    host stack, and, above the return address, the frame slot holding the entry frame's address,
    whose region tables describe the current guest memory. The runtime's entry code establishes
    the tables; every guest frame copies the slot. -/
def ProbeExtra (ver : Version) (cfg : AgaveConfig) (arena : NativeArena) (feat : Features)
    (vm : VmState) (s : State) : Prop :=
  RegionsCanonical ver vm.mem ∧ X86SpanPerm feat s arena.hostSpSpan .write ∧
  X86SpanPerm feat s arena.hostSpSpan .read ∧
  ∃ sp0 entryOff, s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base sp0 ∧ 8 ≤ sp0 ∧
    sp0 + 64 ≤ arena.hostSpSpan.len ∧ sp0 + 8 ≤ entryOff ∧
    ZellicX86.ofBytesLE 64
      (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (sp0 + 56)) 8) =
      Addr.add arena.hostSpSpan.base entryOff ∧
    entryOff + 216 ≤ arena.hostSpSpan.len ∧
    X64IndexedTableLoaded ver cfg arena vm.mem false entryOff 56 s.proc.mm.mem ∧
    X64IndexedTableLoaded ver cfg arena vm.mem true entryOff 136 s.proc.mm.mem

theorem span_add_inj {sp : HostSpan} (hcan : sp.canonicalLa48) {a b : Nat} (ha : a ≤ sp.len)
    (hb : b ≤ sp.len) (h : Addr.add sp.base a = Addr.add sp.base b) : a = b := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have h1 := congrArg BitVec.toNat h
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- The state right after the probe's `push rcx`. -/
structure Pushed (prof : Profile) (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (buf : ByteArray) (vm : VmState) (s1 s0 : State) (retAddr : Addr) (spOff off : Nat) : Prop where
  cur : Cur prof.feat arena.codeSpan arena.hostSpSpan buf spOff s0 s0 off
  tables : ∃ entryOff, TablesAt ver cfg arena vm.mem s0.proc.mm.mem spOff entryOff
  ret : ZellicX86.ofBytesLE 64
    (readBytes s0.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 8)) 8) = retAddr
  mapped : X86GuestMemMapped arena vm.mem s0.proc.mm.mem
  regs : ∀ r, r ≠ rsp → s0.cpu.gpr.get r = s1.cpu.gpr.get r
  perm : ∀ (sp : HostSpan) (acc : Access), X86SpanPerm prof.feat s1 sp acc →
    X86SpanPerm prof.feat s0 sp acc

theorem probe_push (prof : Profile) (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (buf : ByteArray) (vm : VmState) (s1 : State) (off spOff : Nat) (retAddr : Addr)
    (vaddr : UInt64) (spanArg : Option UInt32) (args : UInt32)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hE : ProbeEntry prof arena buf vm s1 (Addr.add arena.codeSpan.base off) retAddr vaddr spanArg
      args spOff)
    (hX : ProbeExtra ver cfg arena prof.feat vm s1)
    (hcode : BytesAt prof.feat s1 (Addr.add arena.codeSpan.base off)
      (Trjitt.Emit.X64Encoder.push64 rcx)) :
    16 ≤ spOff ∧ ExecReach prof s1 (fun s0 =>
      Pushed prof ver cfg arena buf vm s1 s0 retAddr (spOff - 16) (off + 1)) := by
  obtain ⟨-, hpW, hpR, sp0, entryOff, hrsp, h8, hin, hle, hslot, htblIn, hro, hwr⟩ := hX
  have hspCan := hdisj.hostSp_canonical
  have hsp0 : sp0 = spOff - 8 := span_add_inj hspCan (by omega) (by have := hE.spHi; omega)
    (hrsp.symm.trans hE.spReg)
  subst hsp0
  have hhi := hE.spHi
  refine ⟨by omega, ?_⟩
  have hctx : StackCtx prof.feat s1 arena.codeSpan arena.hostSpSpan buf (spOff - 8) :=
    { loaded := hE.loaded, bufLen := hbufLen, codeCan := hdisj.code_canonical, spCan := hspCan,
      disj := hdisj.hostSp_disjoint_code, noAlias := hE.noAlias, permW := hpW, permR := hpR,
      shstk := hE.shstk, tf := hE.rel.1, ac := hE.ac, rspAt := hE.spReg, spHi := by omega }
  refine ExecReach.of_steps ((rstep_push64 prof s1 rcx arena.hostSpSpan (spOff - 8) hctx.tf hctx.ac
    hpW h8 (by omega) hE.spReg (by rw [hE.rip]; exact hcode)).mono
    fun s0 ⟨hproc, hthr, hpkru, hrip, htf, hac, hgpr⟩ => ?_)
  have hlen : (ZellicX86.toBytesLE (s1.cpu.gpr.get rcx) 8).length = 8 := zellicX86_toBytesLE_length _ _
  have hmem : s0.proc.mm.mem = writeBytes s1.proc.mm.mem
      (Addr.add arena.hostSpSpan.base (spOff - 8 - 8))
      (ZellicX86.toBytesLE (s1.cpu.gpr.get rcx) 8) := by rw [hproc]; rfl
  generalize ZellicX86.toBytesLE (s1.cpu.gpr.get rcx) 8 = bs at hproc hlen hmem
  have hw := StackWrites.of_write s1.proc.mm.mem arena.hostSpSpan (spOff - 8 - 8) bs hE.noAlias
    hspCan (by omega)
  rw [← hmem, hlen] at hw
  have hrd : ∀ k, spOff - 8 ≤ k → k + 8 ≤ arena.hostSpSpan.len →
      readBytes s0.proc.mm.mem (Addr.add arena.hostSpSpan.base k) 8 =
        readBytes s1.proc.mm.mem (Addr.add arena.hostSpSpan.base k) 8 := fun k h1 h2 =>
    hw.inside k 8 (Or.inr (by omega)) h2
  have hctx0 : StackCtx prof.feat s0 arena.codeSpan arena.hostSpSpan buf (spOff - 16) :=
    hctx.write hproc (by omega) hthr hpkru htf hac
      (by rw [hgpr, gprs_get_set_self]; congr 1) (by omega)
  have htab : ∀ (wr : Bool) (n : Nat), n ≤ 136 →
      X64IndexedTableLoaded ver cfg arena vm.mem wr entryOff n s1.proc.mm.mem →
      X64IndexedTableLoaded ver cfg arena vm.mem wr entryOff n s0.proc.mm.mem := by
    intro wr n hn h tag htag
    obtain ⟨h1, h2⟩ := h tag htag
    exact ⟨by rw [hrd _ (by omega) (by omega)]; exact h1,
      by rw [hrd _ (by omega) (by omega)]; exact h2⟩
  exact {
    cur := ⟨hctx0, by rw [hrip, hE.rip, addr_add_add]; rfl, rfl, rfl, fun _ _ => rfl⟩
    tables := ⟨entryOff, by omega, by
        rw [show spOff - 16 + 64 = spOff - 8 + 56 by omega, hrd _ (by omega) (by omega)]
        exact hslot, htblIn, htab _ _ (by omega) hro, htab _ _ (by omega) hwr⟩
    ret := by
      rw [show spOff - 16 + 8 = spOff - 8 by omega, hrd _ (by omega) (by omega)]; exact hE.ret
    mapped := by
      rw [hmem]
      exact x86_guestMemMapped_writeHostSp arena vm.mem _ _ _ hdisj hE.noAlias hE.mapped (by omega)
    regs := fun r hr => by rw [hgpr, gprs_get_set_ne _ (Ne.symm hr)]
    perm := fun sp acc hp i hi => by
      obtain ⟨hcan, hchk⟩ := hp i hi
      refine ⟨hcan, ?_⟩
      rw [hmem, hpkru, x86_writeBytes_preserves_check _ prof.feat _ acc _ _ _ hE.noAlias]
      exact hchk }

theorem hostReg_not_scratch (i : Fin 10) : ¬ ProbeScratch (hostReg i) := by
  unfold ProbeScratch
  rintro (h | h | h)
  · exact hostReg_ne_rdx i h
  · exact hostReg_ne_rcx i h
  · exact hostReg_ne_rax i h

/-- Back at the call site: everything `ProbeReturn` asks for. -/
theorem probe_done {prof : Profile} {ver : Version} {cfg : AgaveConfig} {arena : NativeArena}
    {buf : ByteArray} {vm : VmState} {s1 s0 s' : State} {retAddr : Addr} {spOff off : Nat}
    {lw : LiveWindow} {spanArg : Option UInt32} {args : UInt32} {vaddr : UInt64} {probeAddr : Addr}
    (hE : ProbeEntry prof arena buf vm s1 probeAddr retAddr vaddr spanArg args spOff)
    (h16 : 16 ≤ spOff)
    (hP : Pushed prof ver cfg arena buf vm s1 s0 retAddr (spOff - 16) off)
    (hctx : StackCtx prof.feat s' arena.codeSpan arena.hostSpSpan buf (spOff - 16 + 16))
    (hrip : s'.cpu.rip = retAddr) (hproc : s'.proc = s0.proc) (hpkru : s'.cpu.pkru = s0.cpu.pkru)
    (hptr : s'.cpu.gpr.get rdx = Addr.add (arena.regionPtr lw.region) lw.hostOff)
    (hkeep : ∀ r, ¬ ProbeScratch r → r ≠ rsp → s'.cpu.gpr.get r = s0.cpu.gpr.get r) :
    ProbeReturn prof arena buf vm s1 s' retAddr lw spOff where
  rip := hrip
  loaded := hctx.loaded
  rel := ⟨hctx.tf, hE.rel.2.1, fun i => by
    rw [hkeep _ (hostReg_not_scratch i) (X64IsaLemmas.hostReg_ne_rsp i),
      hP.regs _ (X64IsaLemmas.hostReg_ne_rsp i)]
    exact hE.rel.2.2 i⟩
  ac := hctx.ac
  noAlias := hctx.noAlias
  mapped := by rw [hproc]; exact hP.mapped
  ptr := hptr
  spReg := by rw [hctx.rspAt, Nat.sub_add_cancel h16]
  keep r h1 h2 h3 h4 := by
    rw [hkeep r (by unfold ProbeScratch; rintro (h | h | h) <;> contradiction) h4, hP.regs r h4]
  perm sp acc hp :=
    x86_spanPerm_of_same_mem_pkru (hP.perm sp acc hp) (by rw [hproc]) hpkru

#trjitt_verify_axioms probe_tag
#trjitt_verify_axioms probe_entry
#trjitt_verify_axioms probe_return
#trjitt_verify_axioms probe_push
#trjitt_verify_axioms probe_done

/-! ## The single-access probe -/

private theorem cond_ae_sub {w : Nat} (f : Rflags) (x y : BitVec w) (ovf af : Bool) :
    ({ f.arith (x - y) (borrowSub x y false) ovf af with rf := false } : Rflags).cond X64Cond.ae.code =
      !decide (x.toNat < y.toNat) := by
  simp [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub]

/-- Placement of `singletonHit` in a linked image: three fixup-free runs and two linked
    branches to the miss path. `d` is the table's displacement, `c` the access width. -/
structure SingletonHitLoaded (buf : ByteArray) (base : Addr) (feat : Features) (d c : Int32)
    (off j1 j2 missOff : Nat) : Prop where
  A : CodeBuf.SliceAt buf off ((Trjitt.Emit.X64Encoder.push64 rcx ++ (mov64rr rcx rdx ++
    (shift64imm .shr rcx 32 ++ alu32ri32 .cmp rcx 4))).map byteToU8)
  jccA : X64JccResolved buf base feat (off + 1 + 10) j1 missOff .a
  B : CodeBuf.SliceAt buf (off + 1 + 10 + j1) ((mov32rr rax rdx ++ (shift32imm .shl rcx 4 ++
    ((if c == 1 then [] else alu64ri32 .add rax c) ++ (add64rm rcx rsp (frameOffEntryRsp + 16) ++
      cmp64rm rax rcx (d + 8))))).map byteToU8)
  jccB : X64JccResolved buf base feat (off + 1 + 10 + j1 + 5 +
    (if c == 1 then [] else alu64ri32 .add rax c).length +
    5 + (cmp64rm rax rcx (d + 8)).length) j2 missOff (if c == 1 then .ae else .a)
  D : CodeBuf.SliceAt buf (off + 1 + 10 + j1 + 5 +
    (if c == 1 then [] else alu64ri32 .add rax c).length +
    5 + (cmp64rm rax rcx (d + 8)).length + j2) ((add64rm rdx rcx d ++
      (Trjitt.Emit.X64Encoder.pop64 rcx ++ ret)).map byteToU8)

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- **The single-access probe honours its contract.** Placed in a linked image, `emitSingleton`'s
    code returns the host address of any valid window of its width and mode, for a machine with
    canonical regions, no stack-frame gaps, and a frame whose region tables are current. -/
theorem singleton_hit_contract (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (buf : ByteArray) (wr : Bool) (span : UInt32) (d c : Int32)
    (off j1 j2 missOff : Nat)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hg : cfg.enableStackFrameGaps = false) (hpos : 0 < span.toNat)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 (tblOff wr))
    (hd8 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 (tblOff wr + 8))
    (hc : c.toBitVec.signExtend 64 = BitVec.ofNat 64 span.toNat)
    (hL : SingletonHitLoaded buf arena.codeSpan.base prof.feat d c off j1 j2 missOff) :
    ProbeContract prof arena buf (Addr.add arena.codeSpan.base off) wr
      (fun spanArg lw => spanArg = none ∧ lw.span = span.toNat)
      (ProbeExtra ver cfg arena prof.feat) := by
  intro vm s1 retAddr spanArg args spOff lw hE hX hv hwr ⟨hsa, hsp⟩
  obtain ⟨hit, hent⟩ := winValid_tableHit ver cfg arena vm lw hX.1 hg hv (by omega)
  have hentW := hent wr (fun h => by rw [hwr]; exact h)
  have hitTag := hit.tagLe
  have hfits := hit.fits
  have hsmall := hit.small
  have haddr := hit.addr
  generalize hvE : lw.baseVal + sextInt64 lw.minOff = v at hE hit haddr
  generalize htagE : regionTag ver lw.region = tag at hentW hit hitTag haddr
  generalize hszE : (getRegion vm.mem lw.region).data.size = size at hentW hit hfits hsmall
  have hwle : tblOff wr ≤ 136 := by cases wr <;> decide
  have hA := bytesAt_of_sliceAt_x64 hE.loaded hL.A
  obtain ⟨h16, hpush⟩ := probe_push prof ver cfg arena buf vm s1 off spOff retAddr v spanArg args
    hdisj hbufLen hE hX hA.append_left
  refine hpush.trans fun s0 hP => ?_
  obtain ⟨entryOff, hT⟩ := hP.tables
  have htIn := hT.tblIn
  have hrdx0 : s0.cpu.gpr.get rdx = v.toBitVec := by rw [hP.regs _ (by decide)]; exact hE.addrReg
  have hB0 := (bytesAt_of_sliceAt_x64 hP.cur.ctx.loaded hL.A).next (n := 1) rfl
  refine (probe_tag prof _ _ buf _ s0 s0 (off + 1) j1 missOff v _ _ _ _ hit hP.cur hrdx0 hB0
    hL.jccA).trans fun s2 ⟨c2, hrcx2, hrdx2, _⟩ => ?_
  have hB := bytesAt_of_sliceAt_x64 c2.ctx.loaded hL.B
  refine (ExecReach.of_steps (rstep_mov32rr prof s2 rax rdx c2.ctx.tf
    (by rw [c2.rip]; exact hB.append_left))).trans fun s3 hs3 => ?_
  have c3 := c2.step (n := 2) hs3 (set_scratch (Or.inr (Or.inr rfl)))
  have hB3 := hs3.bytesAt (hB.next (n := 2) rfl)
  have hrax3 : s3.cpu.gpr.get rax = BitVec.ofNat 64 lw.hostOff := by
    rw [hs3.gpr, gprs_get_set_self, hrdx2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, haddr,
      ofNat_toNat_lt (by omega)]
    omega
  refine (ExecReach.of_steps (rstep_shift32imm prof s3 .shl rcx 4 c3.ctx.tf
    (by rw [c3.rip]; exact hB3.append_left))).trans fun s4 hs4 => ?_
  have c4 := c3.step (n := 3) hs4 (set_scratch (Or.inr (Or.inl rfl)))
  have hB4 := hs4.bytesAt (hB3.next (n := 3) rfl)
  have hrcx4 : s4.cpu.gpr.get rcx = BitVec.ofNat 64 (tag * 16) := by
    rw [hs4.gpr, gprs_get_set_self, hs3.gpr, gprs_get_set_ne _ (by decide), hrcx2]
    have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> decide
  have hrax4 : s4.cpu.gpr.get rax = BitVec.ofNat 64 lw.hostOff := by
    rw [hs4.gpr, gprs_get_set_ne _ (by decide), hrax3]
  have hrdx4 : s4.cpu.gpr.get rdx = v.toBitVec := by
    rw [hs4.gpr, gprs_get_set_ne _ (by decide), hs3.gpr, gprs_get_set_ne _ (by decide), hrdx2]
  have hlenW : ZellicX86.ofBytesLE 64 (readBytes s0.proc.mm.mem
      (Addr.add arena.hostSpSpan.base (entryOff + (tblOff wr + 8) + tag * 16)) 8) =
      BitVec.ofNat 64 size := by
    rw [show entryOff + (tblOff wr + 8) + tag * 16 = entryOff + tblOff wr + tag * 16 + 8 by omega,
      (hT.table wr tag hitTag).2, hentW]
    rfl
  by_cases hc1 : (c == 1) = true
  · have hsp1 : span.toNat = 1 := by
      have hcEq : c = 1 := eq_of_beq hc1
      subst hcEq
      have h1 : ((1 : Int32).toBitVec.signExtend 64).toNat = 1 := by decide
      rw [hc, ofNat_toNat_lt (by omega)] at h1
      exact h1
    have hL_B := hL.B
    have hL_jccB := hL.jccB
    have hL_D := hL.D
    simp only [hc1, ↓reduceIte, List.nil_append, List.length_nil, Nat.add_zero] at hB4 hL_B hL_jccB hL_D
    refine (probe_row prof arena buf _ entryOff ver cfg vm.mem s0 s4 _ tag hT c4 hrcx4
      hB4.append_left).trans fun s6 ⟨c6, hrcx6, hrdx6, hrax6⟩ => ?_
    have hB6 := bytesAt_of_sliceAt_x64 c6.ctx.loaded hL_B
    have hcmp := ((hB6.next (n := 2) rfl).next (n := 3) rfl).next (n := 5) rfl
    refine (ExecReach.of_steps (step_cmp64rm_ac prof s6 rax rcx (d + 8) arena.hostSpSpan
      (entryOff + (tblOff wr + 8) + tag * 16) c6.ctx.tf c6.ctx.ac c6.ctx.permR (by omega)
      (by rw [hrcx6]; exact tbl_ea arena entryOff tag (d + 8) _ hd8)
      (by rw [c6.rip]; exact hcmp))).trans fun s7 ⟨hs7, hf7⟩ => ?_
    have c7 := c6.flags hs7.regStep
    refine (c7.jccFalls hL_jccB (by
      rw [hf7, cond_ae_sub, c6.proc, hlenW, hrax6, hrax4, ofNat_toNat_lt (by omega),
        ofNat_toNat_lt (by omega)]
      simp only [Bool.not_eq_false', decide_eq_true_eq]
      omega)).trans fun s8 ⟨c8, hg8⟩ => ?_
    refine (probe_return prof arena buf _ entryOff ver cfg vm.mem s0 s8 _ tag wr d hd retAddr hT c8
      hitTag (by rw [hg8, hs7.gprs_eq, hrcx6]) hP.ret hE.retCan
      (bytesAt_of_sliceAt_x64 c8.ctx.loaded hL_D)).mono
      fun s9 ⟨hctx, hrip, hproc, hpkru, hrdx, hkeep⟩ => ?_
    refine probe_done hE h16 hP hctx hrip hproc hpkru ?_ hkeep
    rw [hrdx, hg8, hs7.gprs_eq, hrdx6, hrdx4, hentW]
    exact tableHit_hostPtr hit _
  · have hcf : (c == 1) = false := Bool.eq_false_iff.mpr hc1
    have hL_B := hL.B
    have hL_jccB := hL.jccB
    have hL_D := hL.D
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hB4 hL_B hL_jccB hL_D
    refine (ExecReach.of_steps (rstep_alu64ri32 prof s4 .add (by decide) rax c c4.ctx.tf
      (by rw [c4.rip]; exact hB4.append_left))).trans fun s5 hs5 => ?_
    have c5 := c4.step hs5 (set_scratch (Or.inr (Or.inr rfl)))
    have hB5 := hs5.bytesAt (hB4.next (n := (alu64ri32 .add rax c).length) rfl)
    have hrax5 : s5.cpu.gpr.get rax = BitVec.ofNat 64 (lw.hostOff + span.toNat) := by
      rw [hs5.gpr, gprs_get_set_self, evalX64Alu, hrax4, hc, BitVec.ofNat_add]
    have hrdx5 : s5.cpu.gpr.get rdx = v.toBitVec := by
      rw [hs5.gpr, gprs_get_set_ne _ (by decide), hrdx4]
    refine (probe_row prof arena buf _ entryOff ver cfg vm.mem s0 s5 _ tag hT c5
      (by rw [hs5.gpr, gprs_get_set_ne _ (by decide), hrcx4]) hB5.append_left).trans
      fun s6 ⟨c6, hrcx6, hrdx6, hrax6⟩ => ?_
    have hB6 := bytesAt_of_sliceAt_x64 c6.ctx.loaded hL_B
    have hcmp := (((hB6.next (n := 2) rfl).next (n := 3) rfl).next
      (n := (alu64ri32 .add rax c).length) rfl).next (n := 5) rfl
    refine (ExecReach.of_steps (step_cmp64rm_ac prof s6 rax rcx (d + 8) arena.hostSpSpan
      (entryOff + (tblOff wr + 8) + tag * 16) c6.ctx.tf c6.ctx.ac c6.ctx.permR (by omega)
      (by rw [hrcx6]; exact tbl_ea arena entryOff tag (d + 8) _ hd8)
      (by rw [c6.rip]; exact hcmp))).trans fun s7 ⟨hs7, hf7⟩ => ?_
    have c7 := c6.flags hs7.regStep
    refine (c7.jccFalls hL_jccB (by
      rw [hf7, cond_a_sub, c6.proc, hlenW, hrax6, hrax5, ofNat_toNat_lt (by omega),
        ofNat_toNat_lt (by omega)]
      simp only [decide_eq_false_iff_not]
      omega)).trans fun s8 ⟨c8, hg8⟩ => ?_
    refine (probe_return prof arena buf _ entryOff ver cfg vm.mem s0 s8 _ tag wr d hd retAddr hT c8
      hitTag (by rw [hg8, hs7.gprs_eq, hrcx6]) hP.ret hE.retCan
      (bytesAt_of_sliceAt_x64 c8.ctx.loaded hL_D)).mono
      fun s9 ⟨hctx, hrip, hproc, hpkru, hrdx, hkeep⟩ => ?_
    refine probe_done hE h16 hP hctx hrip hproc hpkru ?_ hkeep
    rw [hrdx, hg8, hs7.gprs_eq, hrdx6, hrdx5, hentW]
    exact tableHit_hostPtr hit _

#trjitt_verify_axioms singleton_hit_contract

/-! ## The run probe -/

/-- Placement of `runProbeHit`. `both` is access mode 3: the read table is checked as well, and
    must map the region where the write table does. -/
structure RunHitLoaded (buf : ByteArray) (base : Addr) (feat : Features) (d : Int32) (both : Bool)
    (off j1 j2 j3 j4 j5 missOff extOff offF : Nat) : Prop where
  A : CodeBuf.SliceAt buf off ((Trjitt.Emit.X64Encoder.push64 rcx ++ alu32rr .add rax rdx).map
    byteToU8)
  jccA : X64JccResolved buf base feat (off + 1 + 2) j1 extOff .b
  B : CodeBuf.SliceAt buf (off + 1 + 2 + j1) ((mov64rr rcx rdx ++
    (shift64imm .shr rcx 32 ++ alu32ri32 .cmp rcx 4)).map byteToU8)
  jccB : X64JccResolved buf base feat (off + 1 + 2 + j1 + 10) j2 extOff .a
  C : CodeBuf.SliceAt buf (off + 1 + 2 + j1 + 10 + j2) ((shift32imm .shl rcx 4 ++
    (add64rm rcx rsp (frameOffEntryRsp + 16) ++ cmp64rm rax rcx (d + 8))).map byteToU8)
  jccC : X64JccResolved buf base feat
    (off + 1 + 2 + j1 + 10 + j2 + 8 + (cmp64rm rax rcx (d + 8)).length) j3 extOff .a
  mid : both = true →
    CodeBuf.SliceAt buf (off + 1 + 2 + j1 + 10 + j2 + 8 + (cmp64rm rax rcx (d + 8)).length + j3)
      ((cmp64rm rax rcx (frameOffRoWinTbl + 8)).map byteToU8) ∧
    X64JccResolved buf base feat (off + 1 + 2 + j1 + 10 + j2 + 8 +
      (cmp64rm rax rcx (d + 8)).length + j3 + 4) j4 missOff .a ∧
    CodeBuf.SliceAt buf (off + 1 + 2 + j1 + 10 + j2 + 8 + (cmp64rm rax rcx (d + 8)).length + j3 +
      4 + j4) ((mov64rm rax rcx frameOffRoWinTbl ++ cmp64rm rax rcx frameOffWrWinTbl).map byteToU8) ∧
    X64JccResolved buf base feat (off + 1 + 2 + j1 + 10 + j2 + 8 +
      (cmp64rm rax rcx (d + 8)).length + j3 + 4 + j4 + 11) j5 missOff .ne
  hF : offF = off + 1 + 2 + j1 + 10 + j2 + 8 + (cmp64rm rax rcx (d + 8)).length + j3 +
    (if both then 4 + j4 + 11 + j5 else 0)
  F : CodeBuf.SliceAt buf offF ((add64rm rdx rcx d ++
    (Trjitt.Emit.X64Encoder.pop64 rcx ++ ret)).map byteToU8)

/-- **The run probe honours its contract**, for each of the three access modes (`wr` for modes 2
    and 3, `both` for mode 3). -/
theorem run_hit_contract (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (buf : ByteArray) (wr both : Bool) (hbw : both = true → wr = true)
    (d : Int32) (off j1 j2 j3 j4 j5 missOff extOff offF : Nat)
    (hdisj : NativeArenaDisjoint arena) (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hg : cfg.enableStackFrameGaps = false)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 (tblOff wr))
    (hd8 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 (tblOff wr + 8))
    (hL : RunHitLoaded buf arena.codeSpan.base prof.feat d both off j1 j2 j3 j4 j5 missOff extOff
      offF) :
    ProbeContract prof arena buf (Addr.add arena.codeSpan.base off) wr
      (fun spanArg lw => ∃ sp, spanArg = some sp ∧ lw.span = sp.toNat ∧ 0 < lw.span)
      (ProbeExtra ver cfg arena prof.feat) := by
  intro vm s1 retAddr spanArg args spOff lw hE hX hv hwr ⟨span, hsa, hsp, hpos⟩
  obtain ⟨hit, hent⟩ := winValid_tableHit ver cfg arena vm lw hX.1 hg hv hpos
  have hentW := hent wr (fun h => by rw [hwr]; exact h)
  have hentR := hent false (fun h => by cases h)
  have hitTag := hit.tagLe
  have hfits := hit.fits
  have hsmall := hit.small
  have haddr := hit.addr
  generalize hvE : lw.baseVal + sextInt64 lw.minOff = v at hE hit haddr
  generalize htagE : regionTag ver lw.region = tag at hentW hentR hit hitTag haddr
  generalize hszE : (getRegion vm.mem lw.region).data.size = size at hentW hentR hit hfits hsmall
  have hwle : tblOff wr ≤ 136 := by cases wr <;> decide
  have hA := bytesAt_of_sliceAt_x64 hE.loaded hL.A
  obtain ⟨h16, hpush⟩ := probe_push prof ver cfg arena buf vm s1 off spOff retAddr v spanArg args
    hdisj hbufLen hE hX hA.append_left
  refine hpush.trans fun s0 hP => ?_
  obtain ⟨entryOff, hT⟩ := hP.tables
  have htIn := hT.tblIn
  have hrdx0 : s0.cpu.gpr.get rdx = v.toBitVec := by rw [hP.regs _ (by decide)]; exact hE.addrReg
  have hrax0 : s0.cpu.gpr.get rax = span.toBitVec.setWidth 64 := by
    rw [hP.regs _ (by decide)]; exact hE.spanReg span hsa
  have hx : ((s0.cpu.gpr.get rax).setWidth 32).toNat = lw.span := by
    rw [hrax0, zext32_trunc, hsp]; rfl
  have hy : ((s0.cpu.gpr.get rdx).setWidth 32).toNat = lw.hostOff := by
    rw [hrdx0, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, haddr]; omega
  -- add eax, edx; jb external
  refine (ExecReach.of_steps (rstep_add32rr_flags prof s0 rax rdx hP.cur.ctx.tf
    (by rw [hP.cur.rip]
        exact (bytesAt_of_sliceAt_x64 hP.cur.ctx.loaded hL.A).next (n := 1) rfl))).trans
    fun sa ⟨hsA, hfA⟩ => ?_
  have ca := hP.cur.step (n := 2) hsA (set_scratch (Or.inr (Or.inr rfl)))
  refine (ca.jccFalls hL.jccA (by
    change ({ sa.cpu.rflags with rf := false } : Rflags).cf = false
    change sa.cpu.rflags.cf = false
    rw [hfA, hx, hy]; simp only [decide_eq_false_iff_not]; omega)).trans fun sb ⟨cb, hgb⟩ => ?_
  have hraxb : sb.cpu.gpr.get rax = BitVec.ofNat 64 (lw.span + lw.hostOff) := by
    rw [hgb, hsA.gpr, gprs_get_set_self]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, hx, hy, ofNat_toNat_lt (by omega)]
    omega
  have hrdxb : sb.cpu.gpr.get rdx = v.toBitVec := by
    rw [hgb, hsA.gpr, gprs_get_set_ne _ (by decide), hrdx0]
  refine (probe_tag prof _ _ buf _ s0 sb _ j2 extOff v _ _ _ _ hit cb hrdxb
    (bytesAt_of_sliceAt_x64 cb.ctx.loaded hL.B) hL.jccB).trans
    fun s2 ⟨c2, hrcx2, hrdx2, hrax2⟩ => ?_
  have hC := bytesAt_of_sliceAt_x64 c2.ctx.loaded hL.C
  rw [← List.append_assoc] at hC
  refine (probe_entry prof arena buf _ entryOff ver cfg vm.mem s0 s2 _ tag hT c2 hitTag hrcx2
    hC.append_left).trans fun s3 ⟨c3, hrcx3, hrdx3, hrax3⟩ => ?_
  have hC3 := bytesAt_of_sliceAt_x64 c3.ctx.loaded hL.C
  rw [← List.append_assoc] at hC3
  have hrax3' : s3.cpu.gpr.get rax = BitVec.ofNat 64 (lw.span + lw.hostOff) := by
    rw [hrax3, hrax2, hraxb]
  -- one table's length check
  have lenOk : ∀ w : Bool, (w = false ∨ w = wr) →
      ZellicX86.ofBytesLE 64 (readBytes s0.proc.mm.mem
        (Addr.add arena.hostSpSpan.base (entryOff + (tblOff w + 8) + tag * 16)) 8) =
        BitVec.ofNat 64 size := by
    intro w hw
    rw [show entryOff + (tblOff w + 8) + tag * 16 = entryOff + tblOff w + tag * 16 + 8 by omega,
      (hT.table w tag hitTag).2]
    rcases hw with rfl | rfl
    · rw [hentR]; rfl
    · rw [hentW]; rfl
  refine (ExecReach.of_steps (step_cmp64rm_ac prof s3 rax rcx (d + 8) arena.hostSpSpan
    (entryOff + (tblOff wr + 8) + tag * 16) c3.ctx.tf c3.ctx.ac c3.ctx.permR (by omega)
    (by rw [hrcx3]; exact tbl_ea arena entryOff tag (d + 8) _ hd8)
    (by rw [c3.rip]; exact hC3.next (n := 8) rfl))).trans fun s4 ⟨hs4, hf4⟩ => ?_
  have c4 := c3.flags hs4.regStep
  refine (c4.jccFalls hL.jccC (by
    rw [hf4, cond_a_sub, c3.proc, lenOk wr (Or.inr rfl), hrax3', ofNat_toNat_lt (by omega),
      ofNat_toNat_lt (by omega)]
    simp only [decide_eq_false_iff_not]; omega)).trans fun s5 ⟨c5, hg5⟩ => ?_
  have hg53 : s5.cpu.gpr = s3.cpu.gpr := hg5.trans hs4.gprs_eq
  -- the read-table check of mode 3
  have hmid : ExecReach prof s5 (fun s8 =>
      Cur prof.feat arena.codeSpan arena.hostSpSpan buf (spOff - 16) s0 s8 offF ∧
      s8.cpu.gpr.get rcx = s3.cpu.gpr.get rcx ∧ s8.cpu.gpr.get rdx = s3.cpu.gpr.get rdx) := by
    have hF := hL.hF
    cases hb : both with
    | false =>
      rw [hb] at hF
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hF
      exact ExecReach.refl ⟨by rw [hF]; exact c5, by rw [hg53], by rw [hg53]⟩
    | true =>
      rw [hb] at hF
      simp only [↓reduceIte] at hF
      have hwt : wr = true := hbw hb
      obtain ⟨m1, m2, m3, m4⟩ := hL.mid hb
      refine (ExecReach.of_steps (step_cmp64rm_ac prof s5 rax rcx (frameOffRoWinTbl + 8)
        arena.hostSpSpan (entryOff + (tblOff false + 8) + tag * 16) c5.ctx.tf c5.ctx.ac c5.ctx.permR
        (by have : tblOff false = 56 := rfl; omega)
        (by rw [hg53, hrcx3]; exact tbl_ea arena entryOff tag _ _ (by decide))
        (by rw [c5.rip]; exact bytesAt_of_sliceAt_x64 c5.ctx.loaded m1))).trans
        fun s6 ⟨hs6, hf6⟩ => ?_
      have c6 := c5.flags (n := 4) hs6.regStep
      refine (c6.jccFalls m2 (by
        rw [hf6, cond_a_sub, c5.proc, lenOk false (Or.inl rfl), hg53, hrax3',
          ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
        simp only [decide_eq_false_iff_not]; omega)).trans fun s7 ⟨c7, hg7⟩ => ?_
      have hg73 : s7.cpu.gpr = s3.cpu.gpr := by rw [hg7, hs6.gprs_eq, hg53]
      have hM := bytesAt_of_sliceAt_x64 c7.ctx.loaded m3
      refine (ExecReach.of_steps (rstep_mov64rm prof s7 rax rcx frameOffRoWinTbl arena.hostSpSpan
        (entryOff + tblOff false + tag * 16) c7.ctx.tf c7.ctx.ac c7.ctx.permR
        (by have : tblOff false = 56 := rfl; omega)
        (by rw [hg73, hrcx3]; exact tbl_ea arena entryOff tag _ _ (by decide))
        (by rw [c7.rip]; exact hM.append_left))).trans fun s9 hs9 => ?_
      have c9 := c7.step (n := 4) hs9 (set_scratch (Or.inr (Or.inr rfl)))
      have hrcx9 : s9.cpu.gpr.get rcx = s3.cpu.gpr.get rcx := by
        rw [hs9.gpr, gprs_get_set_ne _ (by decide), hg73]
      refine (ExecReach.of_steps (step_cmp64rm_ac prof s9 rax rcx frameOffWrWinTbl
        arena.hostSpSpan (entryOff + tblOff true + tag * 16) c9.ctx.tf c9.ctx.ac c9.ctx.permR
        (by have : tblOff true = 136 := rfl; omega)
        (by rw [hrcx9, hrcx3]; exact tbl_ea arena entryOff tag _ _ (by decide))
        (by rw [c9.rip]; exact hs9.bytesAt (hM.next (n := 4) rfl)))).trans fun s10 ⟨hs10, hf10⟩ => ?_
      have c10 := c9.flags (n := 7) hs10.regStep
      refine (c10.jccFalls m4 (by
        rw [hf10, cond_ne_sub, hs9.gpr, gprs_get_set_self, c7.proc, c9.proc,
          (hT.table false tag hitTag).1, (hT.table true tag hitTag).1, hentR, ← hwt, hentW]
        simp)).mono fun s11 ⟨c11, hg11⟩ => ⟨by
          rw [show offF = off + 1 + 2 + j1 + 10 + j2 + 8 + (cmp64rm rax rcx (d + 8)).length + j3 +
            4 + j4 + 4 + 7 + j5 by omega]
          exact c11, ?_, ?_⟩
      · rw [hg11, hs10.gprs_eq, hrcx9]
      · rw [hg11, hs10.gprs_eq, hs9.gpr, gprs_get_set_ne _ (by decide), hg73]
  refine hmid.trans fun s8 ⟨c8, hrcx8, hrdx8⟩ => ?_
  refine (probe_return prof arena buf _ entryOff ver cfg vm.mem s0 s8 _ tag wr d hd retAddr hT c8
    hitTag (by rw [hrcx8, hrcx3]) hP.ret hE.retCan
    (bytesAt_of_sliceAt_x64 c8.ctx.loaded hL.F)).mono
    fun s9 ⟨hctx, hrip, hproc, hpkru, hrdx, hkeep⟩ => ?_
  refine probe_done hE h16 hP hctx hrip hproc hpkru ?_ hkeep
  rw [hrdx, hrdx8, hrdx3, hrdx2, hentW]
  exact tableHit_hostPtr hit _

#trjitt_verify_axioms run_hit_contract

end Trjitt.Backend.X64Lazy
