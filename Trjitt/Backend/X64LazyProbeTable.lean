import Trjitt.Backend.X64LazyAccessProofs
import Trjitt.Backend.X64LazyStackProofs

/-!
# What a window probe looks up

The region table a probe indexes by the upper half of the guest address, and the fact that every
valid window of a program whose regions sit at their canonical addresses hits it; plus the
one-instruction rules the probe's code needs beyond those of `X64LazySteps`.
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

/-! ## Regions at their canonical addresses -/

/-- The table index of a region. -/
def regionTag (ver : Version) : MemRegionId → Nat
  | .rodata => if ver.lowerRodataVaddr then 0 else 1
  | .stack => 2
  | .heap => 3
  | .input => 4

theorem tagToRegion_regionTag (ver : Version) (rid : MemRegionId) :
    tagToRegion? ver (regionTag ver rid) = some rid := by
  cases rid <;> simp only [regionTag, tagToRegion?]
  cases ver.lowerRodataVaddr <;> rfl

theorem regionTag_le (ver : Version) (rid : MemRegionId) : regionTag ver rid ≤ 4 := by
  cases rid <;> simp only [regionTag] <;> first | omega | (split <;> omega)

/-- Every region starts at its canonical address and is shorter than 4 GiB: the layout every
    loader-produced machine has. -/
def RegionsCanonical (ver : Version) (m : GuestMem) : Prop :=
  ∀ rid, (getRegion m rid).vaddr = canonicalTagVaddr (regionTag ver rid) ∧
    (getRegion m rid).data.size < 2 ^ 32

/-- The table's answer for a window: its tag, its offset in the region, and the region's size. -/
structure TableHit (v : UInt64) (tag hostOff span size : Nat) : Prop where
  addr : v.toNat = tag * 2 ^ 32 + hostOff
  fits : hostOff + span ≤ size
  small : size < 2 ^ 32
  tagLe : tag ≤ 4
  pos : 0 < span

theorem region_bne_rodata {r : MemRegionId} (h : r ≠ .rodata) : (r != .rodata) = true := by
  cases r <;> first | rfl | exact absurd rfl h

/-- **A valid window hits the region table.** With canonical regions and no stack-frame gaps,
    the guest address of a nonempty valid window indexes the entry of its own region, that entry
    is enabled (for writes, when the window is writable), and the window fits its length. -/
theorem winValid_tableHit (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (vm : VmState) (lw : LiveWindow) (hc : RegionsCanonical ver vm.mem)
    (hg : cfg.enableStackFrameGaps = false) (hv : WinValid vm lw) (hpos : 0 < lw.span) :
    TableHit (lw.baseVal + sextInt64 lw.minOff) (regionTag ver lw.region) lw.hostOff lw.span
      (getRegion vm.mem lw.region).data.size ∧
    ∀ wr : Bool, (wr = true → lw.writable = true) →
      mkRegionTableEntry ver cfg arena vm.mem wr (regionTag ver lw.region) =
        { adjBase := arena.regionPtr lw.region -
            (canonicalTagVaddr (regionTag ver lw.region)).toBitVec
          effLen := UInt64.ofNat (getRegion vm.mem lw.region).data.size } := by
  obtain ⟨-, hspan, hend, hoff, hw, -⟩ := hv
  obtain ⟨hva, hsz⟩ := hc lw.region
  have htag := regionTag_le ver lw.region
  have hvn := canonicalTagVaddr_toNat (regionTag ver lw.region) htag
  generalize lw.baseVal + sextInt64 lw.minOff = v at hend hoff ⊢
  unfold MemRegion.offsetOf at hoff
  split at hoff
  · rename_i hge
    dsimp only at hoff
    split at hoff
    · rename_i hle
      have hoff' := Option.some.inj hoff
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)] at hle
      have hsub : (v - (getRegion vm.mem lw.region).vaddr).toNat =
          v.toNat - (getRegion vm.mem lw.region).vaddr.toNat :=
        UInt64.toNat_sub_of_le _ _ hge
      have hgeN : (getRegion vm.mem lw.region).vaddr.toNat ≤ v.toNat := hge
      rw [hva, hvn] at hsub hgeN
      refine ⟨⟨by rw [← hoff', hva] at *; omega, by omega, hsz, htag, hpos⟩, fun wr hwr => ?_⟩
      unfold mkRegionTableEntry
      rw [tagToRegion_regionTag]
      dsimp only
      have h1 : (!wr || ((getRegion vm.mem lw.region).writable && lw.region != .rodata)) = true := by
        cases wr with
        | false => rfl
        | true =>
          obtain ⟨h1, h2⟩ := hw (hwr rfl)
          simp only [h1, Bool.not_true, Bool.false_or, Bool.true_and]
          exact region_bne_rodata h2
      have h2 : (lw.region != .stack || !cfg.enableStackFrameGaps) = true := by simp [hg]
      have h3 : ((getRegion vm.mem lw.region).vaddr == canonicalTagVaddr (regionTag ver lw.region)) =
          true := by simp [hva]
      have h4 : decide ((getRegion vm.mem lw.region).data.size ≤ 0x100000000) = true := by
        simp only [decide_eq_true_eq]; omega
      rw [h1, h2, h3, h4]
      rfl
    · cases hoff
  · cases hoff

/-- Adding the entry's base to the guest address gives the host address. -/
theorem tableHit_hostPtr {v : UInt64} {tag hostOff span size : Nat}
    (h : TableHit v tag hostOff span size) (p : BitVec 64) :
    v.toBitVec + (p - (canonicalTagVaddr tag).toBitVec) = Addr.add p hostOff := by
  have hv : v.toBitVec = (canonicalTagVaddr tag).toBitVec + BitVec.ofNat 64 hostOff := by
    apply BitVec.eq_of_toNat_eq
    have h1 := canonicalTagVaddr_toNat tag h.tagLe
    have h2 := h.addr
    have h3 := h.tagLe
    have h4 := h.fits
    have h5 := h.small
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, h1, h2]
    omega
  rw [hv]
  simp only [Addr.add]
  rw [BitVec.add_comm (canonicalTagVaddr tag).toBitVec, BitVec.add_assoc,
    BitVec.add_comm (canonicalTagVaddr tag).toBitVec, BitVec.sub_add_cancel, BitVec.add_comm]

/-! ## One-instruction rules -/

theorem _root_.Trjitt.Emit.X64Step.StateAt.regStep {s s' : State} {rip : Addr} {g : Gprs}
    (h : StateAt s s' rip g) : RegStep s s' rip g :=
  ⟨h.proc_eq, h.thread_eq, h.pkru_eq, h.rip_eq, h.tf_false, h.ac_eq, h.gprs_eq⟩

/-- `ADD r32, r32` with the carry flag the following `JB` reads. -/
theorem rstep_add32rr_flags (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr .add dst src)) :
    ExecSteps prof 1 s (fun s' =>
      let x := (s.cpu.gpr.get dst).setWidth 32
      let y := (s.cpu.gpr.get src).setWidth 32
      RegStep s s' (s.cpu.rip.add (alu32rr .add dst src).length)
        (s.cpu.gpr.set dst ((x + y).setWidth 64)) ∧
      s'.cpu.rflags.cf = decide (2 ^ 32 ≤ x.toNat + y.toNat)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f .add dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith], ?_⟩, ?_⟩⟩
  · simp
  · simp [Rflags.arith, carryAdd]

/-- After `CMP`/`SUB x, y`, `JB` reads `x < y`. -/
theorem cond_b_sub {w : Nat} (f : Rflags) (x y : BitVec w) (ovf af : Bool) :
    ({ f.arith (x - y) (borrowSub x y false) ovf af with rf := false } : Rflags).cond X64Cond.b.code =
      decide (x.toNat < y.toNat) := by
  simp [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub]

/-- After `CMP x, y`, `JA` reads `y < x`. -/
theorem cond_a_sub {w : Nat} (f : Rflags) (x y : BitVec w) (ovf af : Bool) :
    ({ f.arith (x - y) (borrowSub x y false) ovf af with rf := false } : Rflags).cond X64Cond.a.code =
      decide (y.toNat < x.toNat) := by
  simp only [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub, Bool.toNat_false, Nat.add_zero]
  by_cases hlt : x.toNat < y.toNat
  · have h1 : ¬ y.toNat < x.toNat := by omega
    simp [hlt, h1]
  · by_cases heq : x.toNat = y.toNat
    · have : x = y := BitVec.eq_of_toNat_eq heq
      subst this; simp
    · have hne : (x - y == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        exact heq (by
          have : x = y := by rw [← BitVec.sub_add_cancel x y, h]; simp
          rw [this])
      have h1 : y.toNat < x.toNat := by omega
      simp only [hlt, h1, hne, decide_true, decide_false, Bool.or_false, Bool.not_false]

/-- After `CMP x, y`, `JNE` reads `x ≠ y`. -/
theorem cond_ne_sub {w : Nat} (f : Rflags) (x y : BitVec w) (c ovf af : Bool) :
    ({ f.arith (x - y) c ovf af with rf := false } : Rflags).cond X64Cond.ne.code =
      decide (x ≠ y) := by
  simp only [X64Cond.code, Rflags.cond, Rflags.arith]
  by_cases h : x = y
  · subst h; simp
  · have hne : ¬ x - y = 0#w := fun h0 => h (by rw [← BitVec.sub_add_cancel x y, h0]; simp)
    simp [h, hne]

#trjitt_verify_axioms winValid_tableHit
#trjitt_verify_axioms tableHit_hostPtr
#trjitt_verify_axioms rstep_add32rr_flags

end Trjitt.Backend.X64Lazy
