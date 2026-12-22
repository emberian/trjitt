import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Tactics.Core
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step
import Trjitt.Backend.BitVecBridges

/-!
# Zen 5 x86-64 Register ABI & Pure `ZellicX86` Hardware-Idiom Lemmas (`Trjitt.Backend.X64IsaLemmas`)

Upgraded Zen 5 register allocation eliminating `[rdi+80]` `r10` memory traffic and freeing `rcx`/`rdx`:
- All 10 general guest registers `r0..r9` permanently pinned in dedicated GPRs:
  `r0 -> rbx`, `r1 -> rdi`, `r2 -> rsi`, `r3 -> r8`, `r4 -> r9`,
  `r5 -> r10`, `r6 -> r11`, `r7 -> r12`, `r8 -> r13`, `r9 -> r14`.
- `xFrameTop := rbp` (permanently pinned host pointer to top of current sBPF stack frame `[r10 - frameSize, r10)`!).
- `xCu := r15` (permanently pinned compute-unit counter).
- `xWin0 := rdx`, `xWin1 := rcx` (live host window pointers inside 1-branch `WindowSlice`s; `rax` general scratch;
  `[rsp + 0]` holds `ctx` pointer, reloaded only on cold paths/syscalls/epilogue).
- Pure `ZellicX86` hardware-idiom encoders & step theorems (`CMOVcc`, `ADC`/`SBB`, `satSub64`, `uMin64`/`uMax64`,
  `MOVSXD` / 32-bit zero-ext, and 256-bit branchless `Pubkey` equality).
-/

namespace Trjitt.Backend.X64IsaLemmas

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Backend.BitVecBridges

/-- Zen 5 host GPR assignment for guest `r0..r9` (`rcx`, `rdx`, `rax`, `rsp`, `rbp`, `r15` are free!). -/
def hostReg : Fin 10 → X64Reg
  | ⟨0, _⟩ => rbx
  | ⟨1, _⟩ => rdi
  | ⟨2, _⟩ => rsi
  | ⟨3, _⟩ => r8
  | ⟨4, _⟩ => r9
  | ⟨5, _⟩ => r10
  | ⟨6, _⟩ => r11
  | ⟨7, _⟩ => r12
  | ⟨8, _⟩ => r13
  | ⟨9, _⟩ => r14

/-- Pinned host registers for stack frame top (`rbp`), CU counter (`r15`), and 2 live windows (`rdx`, `rcx`). -/
abbrev x64FrameTop : X64Reg := rbp
abbrev x64Cu       : X64Reg := r15
abbrev x64Win0     : X64Reg := rdx
abbrev x64Win1     : X64Reg := rcx

def hostRegOf (r : Sbpf.Reg) : X64Reg :=
  if h : r.toNat < 10 then hostReg ⟨r.toNat, h⟩ else rbp

/-- The same map as one shift of a nibble table, `r0` lowest. -/
def hostRegOfFast (r : Sbpf.Reg) : X64Reg :=
  if r < 10 then
    ⟨((0xEDCBA98673 >>> (r.toUInt64 * 4)) &&& 15 : UInt64).toNat, by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
  else rbp

@[csimp] theorem hostRegOf_eq_fast : hostRegOf = hostRegOfFast := by
  funext r
  by_cases h : r.toNat < 10
  · have cases10 : ∀ i : Fin 10, hostRegOf i.val.toUInt8 = hostRegOfFast i.val.toUInt8 := by decide
    have hr : (⟨r.toNat, h⟩ : Fin 10).val.toUInt8 = r := by simp
    have := cases10 ⟨r.toNat, h⟩
    rwa [hr] at this
  · have h' : ¬ r < 10 := h
    rw [hostRegOf, hostRegOfFast, dite_eq_right h, ite_eq_right h']

#trjitt_verify_axioms hostRegOf_eq_fast

theorem hostReg_injective {i j : Fin 10} (h : hostReg i = hostReg j) : i = j := by
  revert i j; decide

theorem hostReg_ne_rax (i : Fin 10) : hostReg i ≠ rax := by revert i; decide
theorem hostReg_ne_rcx (i : Fin 10) : hostReg i ≠ rcx := by revert i; decide
theorem hostReg_ne_rdx (i : Fin 10) : hostReg i ≠ rdx := by revert i; decide
theorem hostReg_ne_rsp (i : Fin 10) : hostReg i ≠ rsp := by revert i; decide
theorem hostReg_ne_rbp (i : Fin 10) : hostReg i ≠ rbp := by revert i; decide
theorem hostReg_ne_r15 (i : Fin 10) : hostReg i ≠ r15 := by revert i; decide

theorem hostReg_ne_of_ne {i j : Fin 10} (h : i ≠ j) : hostReg i ≠ hostReg j :=
  fun heq => h (hostReg_injective heq)

/-- Register simulation relation between `Sbpf.VmState` (`r0..r9`) and `ZellicX86.State`. -/
def X64SimRel (vm : Sbpf.VmState) (s : ZellicX86.State) : Prop :=
  s.cpu.rflags.tf = false ∧
  11 ≤ vm.regs.size ∧
  ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec

theorem x64SimRel_read {vm : Sbpf.VmState} {s : ZellicX86.State}
    (h : X64SimRel vm s) {reg : Sbpf.Reg} (hreg : reg.toNat < 10) :
    s.cpu.gpr.get (hostReg ⟨reg.toNat, hreg⟩) = (vm.getReg reg).toBitVec := by
  have h1 := h.2.2 ⟨reg.toNat, hreg⟩
  have hcast : reg.toNat.toUInt8 = reg := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change reg.toNat.toUInt8.toNat = reg.toNat
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hcast] using h1

theorem x64SimRel_setReg {vm : Sbpf.VmState} {s s' : ZellicX86.State}
    (h : X64SimRel vm s) {dst : Sbpf.Reg} (hdst : dst.toNat < 10) (v : UInt64)
    (h_tf : s'.cpu.rflags.tf = false)
    (h_dst : s'.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) = v.toBitVec)
    (h_other : ∀ i : Fin 10, i.val ≠ dst.toNat →
      s'.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i)) :
    X64SimRel (vm.setReg dst v) s' := by
  refine ⟨h_tf, setReg_preserves_regsWf vm dst v h.2.1, fun i => ?_⟩
  have hi_u8 : i.val.toUInt8.toNat = i.val := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases heq : i.val = dst.toNat
  · have hfin : i = ⟨dst.toNat, hdst⟩ := Fin.ext heq
    have hget : (vm.setReg dst v).getReg i.val.toUInt8 = v := by
      unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
      rw [hi_u8, heq]
      have hlt : dst.toNat < vm.regs.size := by have := h.2.1; omega
      simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, hlt]
    rw [hget, hfin, h_dst]
  · rw [h_other i heq, h.2.2 i]
    have hget : (vm.setReg dst v).getReg i.val.toUInt8 = vm.getReg i.val.toUInt8 := by
      unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
      rw [hi_u8]
      have hlt : i.val < vm.regs.size := by have := h.2.1; omega
      have hlt2 : dst.toNat < vm.regs.size := by have := h.2.1; omega
      have hne' : dst.toNat ≠ i.val := fun hc => heq hc.symm
      simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, hlt, hlt2, hne']
    rw [hget]

/-- Map sBPF jump condition (`≠ .set`) to x86-64 `X64Cond`. -/
def jmpCondToX64 : JmpCond → X64Cond
  | .eq  => .e
  | .ne  => .ne
  | .gt  => .a
  | .ge  => .ae
  | .lt  => .b
  | .le  => .be
  | .sgt => .g
  | .sge => .ge
  | .slt => .l
  | .sle => .le
  | .set => .ne

/-! ## 2. Multi-Step Chaining Combinators Over `ZellicX86.run` -/

theorem execSteps_seq_stateAt {prof : Profile} {n1 n2 : Nat} {s : ZellicX86.State}
    {rip1 : Addr} {g1 : Gprs} {P2 : ZellicX86.State → Prop}
    (h1 : ExecSteps prof n1 s (fun s1 => StateAt s s1 rip1 g1))
    (h2 : ∀ s1, StateAt s s1 rip1 g1 → ExecSteps prof n2 s1 P2) :
    ExecSteps prof (n1 + n2) s P2 :=
  ExecSteps.trans h1 h2

theorem execSteps_seq_stateAtFlags {prof : Profile} {n1 n2 : Nat} {s : ZellicX86.State}
    {rip1 : Addr} {g1 : Gprs} {Pf : Rflags → Prop} {P2 : ZellicX86.State → Prop}
    (h1 : ExecSteps prof n1 s (fun s1 => StateAtFlags s s1 rip1 g1 Pf))
    (h2 : ∀ s1, StateAtFlags s s1 rip1 g1 Pf → ExecSteps prof n2 s1 P2) :
    ExecSteps prof (n1 + n2) s P2 :=
  ExecSteps.trans h1 h2

theorem execReach_of_steps {prof : Profile} {n : Nat} {s : ZellicX86.State} {P : ZellicX86.State → Prop}
    (h : ExecSteps prof n s P) : ExecReach prof s P := by
  intro o ho t
  obtain ⟨s', t', hrun, hp⟩ := h o ho t
  exact ⟨n, s', t', hrun, hp⟩

theorem execReach_trans_step {prof : Profile} {n1 : Nat} {s : ZellicX86.State}
    {P1 P2 : ZellicX86.State → Prop}
    (h1 : ExecSteps prof n1 s P1)
    (h2 : ∀ s1, P1 s1 → ExecReach prof s1 P2) :
    ExecReach prof s P2 :=
  ExecReach.trans (execReach_of_steps h1) h2

/-- Transport `BytesAt` across `StateAt` onto the tail slice `c2` after `c1`. -/
theorem bytesAt_tail_of_stateAt {feat : Features} {s s1 : ZellicX86.State}
    {c1 c2 : List Byte} {g1 : Gprs}
    (hcode : BytesAt feat s s.cpu.rip (c1 ++ c2))
    (hst : StateAt s s1 (s.cpu.rip.add c1.length) g1) :
    BytesAt feat s1 s1.cpu.rip c2 := by
  rw [hst.rip_eq]
  exact BytesAt.of_same_mem_pkru (BytesAt.append_right hcode) (by rw [hst.proc_eq]) hst.pkru_eq

theorem bytesAt_tail_of_stateAtFlags {feat : Features} {s s1 : ZellicX86.State}
    {c1 c2 : List Byte} {g1 : Gprs} {Pf : Rflags → Prop}
    (hcode : BytesAt feat s s.cpu.rip (c1 ++ c2))
    (hst : StateAtFlags s s1 (s.cpu.rip.add c1.length) g1 Pf) :
    BytesAt feat s1 s1.cpu.rip c2 :=
  bytesAt_tail_of_stateAt hcode hst.base

theorem addr_add_signExtend_add (rip : Addr) (a k : Nat) (off k32 : Int32)
    (hk : k32.toInt = (k : Int))
    (hnoOvf : off.toInt + (k : Int) < 2 ^ 31) :
    (rip.add a) + (off + k32).toBitVec.signExtend 64 =
      (rip.add (a + k)) + off.toBitVec.signExtend 64 := by
  have hoff_lo : -(2 ^ 31 : Int) ≤ off.toInt :=
    (bitvec_toInt_bounds (w := 32) (by omega) off.toBitVec).1
  have hsum : (off + k32).toInt = off.toInt + (k : Int) := by
    have h1 : (off + k32).toInt = (off.toInt + k32.toInt).bmod (2 ^ 32) := by
      simp [Int32.toInt_add]
    rw [h1, hk]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsext : (off + k32).toBitVec.signExtend 64 =
      off.toBitVec.signExtend 64 + BitVec.ofNat 64 k := by
    have hL : (off + k32).toBitVec.signExtend 64 =
        BitVec.ofInt 64 (off + k32).toInt := by
      rw [← BitVec.ofInt_toInt (x := (off + k32).toBitVec.signExtend 64),
          BitVec.toInt_signExtend_of_le (by omega)]
      rfl
    have hR : off.toBitVec.signExtend 64 = BitVec.ofInt 64 off.toInt := by
      rw [← BitVec.ofInt_toInt (x := off.toBitVec.signExtend 64),
          BitVec.toInt_signExtend_of_le (by omega)]
      rfl
    rw [hL, hR, hsum, BitVec.ofInt_add, BitVec.ofInt_natCast]
  rw [hsext, Addr.add, Addr.add, BitVec.ofNat_add]
  ac_rfl

private theorem addr_add_ofNat (a : Addr) (n : Nat) : a + BitVec.ofNat 64 n = a.add n := rfl

private theorem gprs_get_set_rdx_rax (g : Gprs) (v : BitVec 64) : (g.set rdx v).get rax = g.get rax :=
  gprs_get_set_ne g (by decide) v

private theorem gprs_get_set_rdx_rcx (g : Gprs) (v : BitVec 64) : (g.set rdx v).get rcx = g.get rcx :=
  gprs_get_set_ne g (by decide) v

private theorem gprs_get_set_rax_rcx (g : Gprs) (v : BitVec 64) : (g.set rax v).get rcx = g.get rcx :=
  gprs_get_set_ne g (by decide) v


/-! ### 1.4 Unmodified `ZellicX86` Branchless 256-Bit `Pubkey` Equality (`x64_pubkey_eq_branchless`) -/

private theorem addr_add_add (a : ZellicX86.Addr) (n m : Nat) :
    (a.add n).add m = a.add (n + m) := by
  simp only [ZellicX86.Addr.add, BitVec.add_assoc]
  congr 1
  exact (BitVec.ofNat_add n m).symm

/-- **Unmodified `ZellicX86` Branchless 256-Bit (`4 × u64` Solana `Pubkey`) Equality:**
    Executing 7 in-place x86-64 instructions
      `XOR a0, b0; XOR a1, b1; OR a0, a1; XOR a2, b2; OR a0, a2; XOR a3, b3; OR a0, a3`
    under `ZellicX86.run` produces `a0 = 0#64 ↔ (a0_0 = b0_0 ∧ a1_0 = b1_0 ∧ a2_0 = b2_0 ∧ a3_0 = b3_0)`. -/
theorem x64_pubkey_eq_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (a0 b0 a1 b1 a2 b2 a3 b3 : X64Reg)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha03 : a0 ≠ a3)
    (ha0b1 : a0 ≠ b1) (ha0b2 : a0 ≠ b2) (ha0b3 : a0 ≠ b3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha1b2 : a1 ≠ b2) (ha1b3 : a1 ≠ b3)
    (ha23 : a2 ≠ a3) (ha2b3 : a2 ≠ b3)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (alu64rr .xor a0 b0 ++ alu64rr .xor a1 b1 ++ alu64rr .or a0 a1 ++
       alu64rr .xor a2 b2 ++ alu64rr .or a0 a2 ++ alu64rr .xor a3 b3 ++
       alu64rr .or a0 a3)) :
    ExecSteps prof 7 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 21 ∧
      (s'.cpu.gpr.get a0 = 0#64 ↔
        (s.cpu.gpr.get a0 = s.cpu.gpr.get b0 ∧
         s.cpu.gpr.get a1 = s.cpu.gpr.get b1 ∧
         s.cpu.gpr.get a2 = s.cpu.gpr.get b2 ∧
         s.cpu.gpr.get a3 = s.cpu.gpr.get b3))) := by
  have h1 := BytesAt.append_left hcode
  have h234567 := BytesAt.append_right hcode
  have hc1 := BytesAt.append_left h1
  have h6 := BytesAt.append_right h1
  have hc2 := BytesAt.append_left hc1
  have h5 := BytesAt.append_right hc1
  have hc3 := BytesAt.append_left hc2
  have h4 := BytesAt.append_right hc2
  have hc4 := BytesAt.append_left hc3
  have h3 := BytesAt.append_right hc3
  have h_0 := BytesAt.append_left hc4
  have h_1 := BytesAt.append_right hc4
  have hlen3 : ∀ op r1 r2, (alu64rr op r1 r2).length = 3 := fun _ _ _ => rfl
  simp only [List.length_append, hlen3] at h_1 h3 h4 h5 h6 h234567
  have hs1 := step_alu64rr prof s .xor (by decide) a0 b0 htf h_0
  refine ExecSteps.trans (n1 := 1) (n2 := 6) hs1 ?_
  intro s1 hst1
  have hs2 := step_alu64rr prof s1 .xor (by decide) a1 b1 hst1.tf_false
    (by rw [hst1.rip_eq]; exact hst1.bytesAt h_1)
  refine ExecSteps.trans (n1 := 1) (n2 := 5) hs2 ?_
  intro s2 hst2
  have hs3 := step_alu64rr prof s2 .or (by decide) a0 a1 hst2.tf_false
    (by rw [hst2.rip_eq, hst1.rip_eq, addr_add_add]; exact (hst1.trans hst2).bytesAt h3)
  refine ExecSteps.trans (n1 := 1) (n2 := 4) hs3 ?_
  intro s3 hst3
  have hs4 := step_alu64rr prof s3 .xor (by decide) a2 b2 hst3.tf_false
    (by rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add]; exact ((hst1.trans hst2).trans hst3).bytesAt h4)
  refine ExecSteps.trans (n1 := 1) (n2 := 3) hs4 ?_
  intro s4 hst4
  have hs5 := step_alu64rr prof s4 .or (by decide) a0 a2 hst4.tf_false
    (by rw [hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add]; exact (((hst1.trans hst2).trans hst3).trans hst4).bytesAt h5)
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs5 ?_
  intro s5 hst5
  have hs6 := step_alu64rr prof s5 .xor (by decide) a3 b3 hst5.tf_false
    (by rw [hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add]; exact ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).bytesAt h6)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs6 ?_
  intro s6 hst6
  have hs7 := step_alu64rr prof s6 .or (by decide) a0 a3 hst6.tf_false
    (by rw [hst6.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add]; exact (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).bytesAt h234567)
  refine ExecSteps.mono hs7 ?_
  intro s7 hst7
  constructor
  · rw [hst7.rip_eq, hst6.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq]
    simp only [addr_add_add]
  · rw [hst7.gprs_eq, hst6.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, hst1.gprs_eq]
    simp only [evalX64Alu, gprs_get_set_self,
               gprs_get_set_ne _ ha01, gprs_get_set_ne _ ha01.symm,
               gprs_get_set_ne _ ha02, gprs_get_set_ne _ ha02.symm,
               gprs_get_set_ne _ ha03, gprs_get_set_ne _ ha03.symm,
               gprs_get_set_ne _ ha0b1, gprs_get_set_ne _ ha0b1.symm,
               gprs_get_set_ne _ ha0b2, gprs_get_set_ne _ ha0b2.symm,
               gprs_get_set_ne _ ha0b3, gprs_get_set_ne _ ha0b3.symm,
               gprs_get_set_ne _ ha12, gprs_get_set_ne _ ha12.symm,
               gprs_get_set_ne _ ha13, gprs_get_set_ne _ ha13.symm,
               gprs_get_set_ne _ ha1b2, gprs_get_set_ne _ ha1b2.symm,
               gprs_get_set_ne _ ha1b3, gprs_get_set_ne _ ha1b3.symm,
               gprs_get_set_ne _ ha23, gprs_get_set_ne _ ha23.symm,
               gprs_get_set_ne _ ha2b3, gprs_get_set_ne _ ha2b3.symm]
    exact pubkey_eq_iff_xor_or_zero ..



/-! ### 2.3 Unmodified `ZellicX86` Certified `CMOVcc`, `saturating_sub`, `uMin64`, `uMax64` -/

/-- Exact x86-64 `CMOVcc r64, r64` byte encoder (`REX.W 0F (0x40 + cc) /r`, 4 bytes). -/
def cmovcc64rr (cc : X64Cond) (dst src : X64Reg) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8),
   0x0F#8,
   BitVec.ofNat 8 (0x40 + cc.code),
   modrmByte 3 dst.val src.val]

/-- Universal decode certification of `CMOVcc r64, r64` against unmodified `ZellicX86.Decode.decode`. -/
theorem decode_cmovcc64rr (feat : ZellicX86.Features) (fetch : Nat → Option ZellicX86.Byte)
    (cc : X64Cond) (dst src : X64Reg)
    (hf : FetchMatches fetch (cmovcc64rr cc dst src)) :
    ZellicX86.Decode.decode feat fetch =
      .ok ⟨.cmovcc cc.code, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩],
           4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cmovcc64rr]); have hb1 := hf 1 (by simp [cmovcc64rr])
  have hb2 := hf 2 (by simp [cmovcc64rr]); have hb3 := hf 3 (by simp [cmovcc64rr])
  simp only [cmovcc64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  cases cc <;> (
    simp only [X64Cond.code] at hb2 ⊢
    trjitt_x86_decode)

/-- Universal single-step execution of `CMOVcc r64, r64` over unmodified `ZellicX86.step`. -/
theorem step_cmovcc64rr (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (cc : X64Cond) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmovcc64rr cc dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (if s.cpu.rflags.cond cc.code then s.cpu.gpr.set dst (s.cpu.gpr.get src) else s.cpu.gpr)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmovcc64rr prof.feat f cc dst src) ?_
  simp only [ZellicX86.exec, ZellicX86.Sem.cmovcc]
  trjitt_x86_req
  by_cases hc : ({ s.cpu.rflags with rf := false } : ZellicX86.Rflags).cond cc.code = true
  · have hc' : s.cpu.rflags.cond cc.code = true := by
      cases cc <;> simpa [ZellicX86.Rflags.cond, X64Cond.code] using hc
    simp only [hc, hc', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], by simp [setWidth_64_self], rfl, rfl, rfl⟩⟩
  · have hc' : s.cpu.rflags.cond cc.code = false := by
      cases cc <;> simpa [ZellicX86.Rflags.cond, X64Cond.code] using hc
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], rfl, rfl, rfl, rfl⟩⟩

/-- Flag-preserving single-step theorem for `SUB r64, r64` (`alu64rr .sub dst rhs`) over `ZellicX86.step`. -/
theorem step_sub64rr_flags (prof : ZellicX86.Profile) (s : ZellicX86.State) (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .sub dst rhs)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get rhs))
        (fun f' =>
          let x := s.cpu.gpr.get dst
          let y := s.cpu.gpr.get rhs
          f' = { s.cpu.rflags with rf := false }.arith (x - y)
                 (ZellicX86.borrowSub x y false) (ZellicX86.overflowSub x y (x - y))
                 (ZellicX86.auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .sub dst rhs) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [ZellicX86.Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp [setWidth_64_self, bitvec_sub_zero_bool]
  · simp [setWidth_64_self, bitvec_sub_zero_bool]

/-- **Unmodified `ZellicX86` Branchless `saturating_sub` (`XOR z, z; SUB dst, rhs; CMOVB dst, z`):**
    3 branchless x86-64 instructions computing exact `satSub64 a b` over unmodified `ZellicX86.run`! -/
theorem x64_satSub64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs zeroReg : X64Reg) (hz_dst : zeroReg ≠ dst) (hz_rhs : zeroReg ≠ rhs)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (alu64rr .xor zeroReg zeroReg ++ alu64rr .sub dst rhs ++ cmovcc64rr .b dst zeroReg)) :
    ExecSteps prof 3 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 10 ∧
      s'.cpu.gpr.get dst = satSub64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h12 := BytesAt.append_left hcode
  have h3 := BytesAt.append_right hcode
  have h1 := BytesAt.append_left h12
  have h2 := BytesAt.append_right h12
  have hlen3 : ∀ op r1 r2, (alu64rr op r1 r2).length = 3 := fun _ _ _ => rfl
  simp only [List.length_append, hlen3] at h2 h3
  have hs1 := step_alu64rr prof s .xor (by decide) zeroReg zeroReg htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs1 ?_
  intro s1 hst1
  have hs2 := step_sub64rr_flags prof s1 dst rhs hst1.tf_false
    (by rw [hst1.rip_eq]; exact hst1.bytesAt h2)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs2 ?_
  intro s2 hst2
  have hs3 := step_cmovcc64rr prof s2 .b dst zeroReg hst2.base.tf_false
    (by rw [hst2.base.rip_eq, hst1.rip_eq, addr_add_add]; exact (hst1.trans hst2.base).bytesAt h3)
  refine ExecSteps.mono hs3 ?_
  intro s3 hst3
  constructor
  · rw [hst3.rip_eq, hst2.base.rip_eq, hst1.rip_eq]; simp only [addr_add_add]
  · have hcf : s2.cpu.rflags.cond X64Cond.b.code = decide (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
      rw [hst2.flags, hst1.gprs_eq]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, gprs_get_set_ne _ hz_dst, gprs_get_set_ne _ hz_dst.symm,
                 gprs_get_set_ne _ hz_rhs, gprs_get_set_ne _ hz_rhs.symm, BitVec.lt_def]
    rw [hst3.gprs_eq, hcf, hst2.base.gprs_eq, hst1.gprs_eq]
    simp only [evalX64Alu, BitVec.xor_self, gprs_get_set_ne _ hz_dst, gprs_get_set_ne _ hz_dst.symm,
               gprs_get_set_ne _ hz_rhs, gprs_get_set_ne _ hz_rhs.symm, gprs_get_set_self]
    unfold satSub64
    by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
    · have hnle : ¬ (s.cpu.gpr.get rhs ≤ s.cpu.gpr.get dst) := by
        rw [BitVec.lt_def] at hlt; rw [BitVec.le_def]; omega
      simp [hlt, hnle, gprs_get_set_self]
    · have hle : s.cpu.gpr.get rhs ≤ s.cpu.gpr.get dst := by
        have := mt BitVec.lt_def.mpr hlt; exact BitVec.le_def.mpr (by omega)
      simp [hlt, hle, gprs_get_set_self]

/-- **Unmodified `ZellicX86` Branchless `uMin64` (`CMP dst, rhs; CMOVA dst, rhs`):**
    2 branchless x86-64 instructions computing exact `uMin64 dst rhs` over unmodified `ZellicX86.run`! -/
theorem x64_uMin64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .cmp dst rhs ++ cmovcc64rr .a dst rhs)) :
    ExecSteps prof 2 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 7 ∧
      s'.cpu.gpr.get dst = uMin64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h1 := BytesAt.append_left hcode
  have h2 := BytesAt.append_right hcode
  have hs1 := step_cmp64rr prof s dst rhs htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs1 ?_
  intro s1 hst1
  have hs2 := step_cmovcc64rr prof s1 .a dst rhs hst1.base.tf_false
    (by rw [hst1.base.rip_eq]; exact hst1.base.bytesAt h2)
  refine ExecSteps.mono hs2 ?_
  intro s2 hst2
  constructor
  · rw [hst2.rip_eq, hst1.base.rip_eq]; simp only [addr_add_add]
  · have hcond : s1.cpu.rflags.cond X64Cond.a.code = decide (s.cpu.gpr.get rhs < s.cpu.gpr.get dst) := by
      rw [hst1.flags]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, BitVec.lt_def]
      by_cases hgt : (s.cpu.gpr.get rhs).toNat < (s.cpu.gpr.get dst).toNat
      · have hnotlt : ¬ ((s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get rhs).toNat) := by omega
        have hne0 : (s.cpu.gpr.get dst - s.cpu.gpr.get rhs == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h0
          have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
            have := congrArg (· + s.cpu.gpr.get rhs) h0
            simpa [BitVec.sub_add_cancel] using this
          rw [heq] at hgt; omega
        simp [hgt, hnotlt, hne0]
      · by_cases heq : (s.cpu.gpr.get dst).toNat = (s.cpu.gpr.get rhs).toNat
        · have hbv : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := BitVec.eq_of_toNat_eq heq
          simp [hgt, hbv, BitVec.sub_self]
        · have hlt : (s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get rhs).toNat := by omega
          simp [hgt, hlt]
    rw [hst2.gprs_eq, hcond, hst1.base.gprs_eq]
    unfold uMin64
    by_cases hgt : s.cpu.gpr.get rhs < s.cpu.gpr.get dst
    · have hnotlt : ¬ (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
        rw [BitVec.lt_def] at hgt ⊢; omega
      simp [hgt, hnotlt, gprs_get_set_self]
    · by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
      · simp [hgt, hlt]
      · have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
          rw [BitVec.lt_def] at hgt hlt
          exact BitVec.eq_of_toNat_eq (by omega)
        simp [hgt, hlt, heq]

/-- **Unmodified `ZellicX86` Branchless `uMax64` (`CMP dst, rhs; CMOVB dst, rhs`):**
    2 branchless x86-64 instructions computing exact `uMax64 dst rhs` over unmodified `ZellicX86.run`! -/
theorem x64_uMax64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .cmp dst rhs ++ cmovcc64rr .b dst rhs)) :
    ExecSteps prof 2 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 7 ∧
      s'.cpu.gpr.get dst = uMax64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h1 := BytesAt.append_left hcode
  have h2 := BytesAt.append_right hcode
  have hs1 := step_cmp64rr prof s dst rhs htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs1 ?_
  intro s1 hst1
  have hs2 := step_cmovcc64rr prof s1 .b dst rhs hst1.base.tf_false
    (by rw [hst1.base.rip_eq]; exact hst1.base.bytesAt h2)
  refine ExecSteps.mono hs2 ?_
  intro s2 hst2
  constructor
  · rw [hst2.rip_eq, hst1.base.rip_eq]; simp only [addr_add_add]
  · have hcond : s1.cpu.rflags.cond X64Cond.b.code = decide (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
      rw [hst1.flags]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, BitVec.lt_def]
    rw [hst2.gprs_eq, hcond, hst1.base.gprs_eq]
    unfold uMax64
    by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
    · have hnotgt : ¬ (s.cpu.gpr.get rhs < s.cpu.gpr.get dst) := by
        rw [BitVec.lt_def] at hlt ⊢; omega
      simp [hlt, hnotgt, gprs_get_set_self]
    · by_cases hgt : s.cpu.gpr.get rhs < s.cpu.gpr.get dst
      · simp [hlt, hgt]
      · have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
          rw [BitVec.lt_def] at hlt hgt
          exact BitVec.eq_of_toNat_eq (by omega)
        simp [hgt, heq]



/-! ### 3.3 Unmodified `ZellicX86` 1-Instruction `MOV r32, r32` & `MOVSXD r64, r32` Theorems -/

/-- Over unmodified `ZellicX86.run`, 1-instruction `MOV r32, r32` equals `(x <<< 32) >>> 32`. -/
theorem x64_mov32_zero_extend_eq_shl32_shr32 (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add (mov32rr dst src).length ∧
      s'.cpu.gpr.get dst = ((s.cpu.gpr.get src <<< 32) >>> 32)) := by
  refine ExecSteps.mono (step_mov32rr prof s dst src htf hcode) ?_
  intro s' hst
  refine ⟨hst.rip_eq, ?_⟩
  rw [hst.gprs_eq, gprs_get_set_self]
  have h := bv64_shl_shr_eq_zext (s.cpu.gpr.get src) 32 (by omega) (by omega)
  rw [bv_extractLsb'_zero_eq_setWidth] at h
  exact h.symm

/-- Over unmodified `ZellicX86.run`, 1-instruction `MOVSXD r64, r32` equals `sshiftRight (x <<< 32) 32`. -/
theorem x64_movsxd_sign_extend_eq_shl32_arsh32 (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movsxd dst src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 3 ∧
      s'.cpu.gpr.get dst = BitVec.sshiftRight (s.cpu.gpr.get src <<< 32) 32) := by
  refine ExecSteps.mono (step_movsxd prof s dst src htf hcode) ?_
  intro s' hst
  refine ⟨hst.rip_eq, ?_⟩
  rw [hst.gprs_eq, gprs_get_set_self]
  have h := bv64_shl_ashr_eq_sext (s.cpu.gpr.get src) 32 (by omega) (by omega)
  rw [bv_extractLsb'_zero_eq_setWidth] at h
  exact h.symm



/-! ### 5.1 Certified x86-64 `ADC`, `SBB`, and `CMOVB` Byte Encoders (`ZellicX86.Decode.decode`) -/

/-- `ADC r64, r64` (`REX.W 0x11 /r`: `dst := dst + src + CF`). -/
def adc64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x11#8, modrmByte 3 src.val dst.val]

/-- `SBB r64, r64` (`REX.W 0x19 /r`: `dst := dst - src - CF`). -/
def sbb64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x19#8, modrmByte 3 src.val dst.val]

/-- `CMOVB r64, r64` (`REX.W 0x0F 0x42 /r`: `if CF then dst := src`, preserves `RFLAGS`!). -/
def cmovb64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0x42#8, modrmByte 3 dst.val src.val]

/-- Universal prefix-free streaming decode certification for `ADC r64, r64`. -/
theorem decode_adc64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (adc64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.adc, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [adc64rr]); have hb1 := hf 1 (by simp [adc64rr]); have hb2 := hf 2 (by simp [adc64rr])
  simp only [adc64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal prefix-free streaming decode certification for `SBB r64, r64`. -/
theorem decode_sbb64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (sbb64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.sbb, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [sbb64rr]); have hb1 := hf 1 (by simp [sbb64rr]); have hb2 := hf 2 (by simp [sbb64rr])
  simp only [sbb64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal prefix-free streaming decode certification for `CMOVB r64, r64` (`0x0F 0x42`). -/
theorem decode_cmovb64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (cmovb64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.cmovcc 0x2, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cmovb64rr]); have hb1 := hf 1 (by simp [cmovb64rr])
  have hb2 := hf 2 (by simp [cmovb64rr]); have hb3 := hf 3 (by simp [cmovb64rr])
  simp only [cmovb64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-! ### 5.2 Single-Step `ZellicX86.step` Theorems Exposing Exact `RFLAGS.CF` -/

private theorem ofBool_setWidth64 (b : Bool) :
    (BitVec.ofBool b).setWidth 64 = if b then 1#64 else 0#64 := by
  cases b <;> decide

/-- `ADD r64, r64` exposing exact `RFLAGS.CF = decide (2^64 ≤ x.toNat + y.toNat)`. -/
theorem step_add64rr_cf (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .add dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + s.cpu.gpr.get src))
        (fun f' => f'.cf = decide (2 ^ 64 ≤ (s.cpu.gpr.get dst).toNat + (s.cpu.gpr.get src).toNat))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .add dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp
  · simp [Rflags.arith, carryAdd, Bool.toNat]

/-- `SUB r64, r64` exposing exact `RFLAGS.CF = decide (x.toNat < y.toNat)`. -/
theorem step_sub64rr_cf (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .sub dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get src))
        (fun f' => f'.cf = decide ((s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get src).toNat))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .sub dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp
  · simp [Rflags.arith, borrowSub, Bool.toNat]

/-- `ADC r64, r64` (`dst := dst + src + CF`) universal over ALL `QuietOracle`s. -/
theorem step_adc64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (adc64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + s.cpu.gpr.get src +
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_adc64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.adc]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [ofBool_setWidth64]

/-- `SBB r64, r64` (`dst := dst - src - CF`) universal over ALL `QuietOracle`s. -/
theorem step_sbb64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (sbb64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get src -
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_sbb64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.sbb]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [ofBool_setWidth64]

/-- `CMOVB r64, r64` (`if CF then dst := src`, preserving `RFLAGS.CF` untouched!) universal over ALL `QuietOracle`s. -/
theorem step_cmovb64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmovb64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 4)
        (if s.cpu.rflags.cf then s.cpu.gpr.set dst (s.cpu.gpr.get src) else s.cpu.gpr)
        (fun f' => f'.cf = s.cpu.rflags.cf)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmovb64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.cmovcc]
  cases hcf : s.cpu.rflags.cf with
  | false =>
    simp only [Prog.readFlags, Prog.bind, Bind.bind, Pure.pure,
               Rflags.cond, hcf, Bool.false_eq_true, ↓reduceIte, done, State.modCpu]
    exact ReqAll.pure ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  | true =>
    simp only [Prog.readFlags, Prog.bind, Bind.bind, Pure.pure,
               Rflags.cond, hcf, ↓reduceIte, done, State.modCpu]
    refine ReqAll.pure ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    simp [State.modCpu, regOf_val]


end Trjitt.Backend.X64IsaLemmas
