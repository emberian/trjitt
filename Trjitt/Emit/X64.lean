import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step
import Std.Data.HashMap

/-!
# Pure-Lean Certified x86-64 sBPF JIT Compiler Over `ZellicX86` (`Trjitt.Emit.X64`)

Compiles Solana sBPF `v0..v3` programs (`Trjitt.Sbpf.VerifiedProgram`) and universally verified
meter-exact optimization IR (`Trjitt.Pass.Ir.IrProg`) to native SysV Linux x86-64 machine code
conforming directly to `ffi/trjitt_ffi.c`'s `void (*)(TrjittNativeCtx *ctx)` ABI (`rdi = ctx`),
with **universally quantified (`∀`) forward-simulation proofs directly over `ZellicX86.run`**:

1. **Host Register Pinning (SysV x86-64 ABI):**
   - `r0..r9` ↔ `r8, r9, r10, r11, r12, r13, r14, rbx, rbp, rsi` (zero memory traffic inside blocks).
   - `r10` (sBPF frame pointer): `[rdi + 80]`.
   - `rdi`: `TrjittNativeCtx *ctx` (preserved across the entire compiled body).
   - `r15`: pinned remaining Solana compute units (`int64_t cu`).
   - `rax, rcx, rdx`: disjoint scratch temporaries (also architectural `MUL`/`DIV`/`IDIV`/`CL`).
   - `[rsp + 0/8/16]`: per-frame `call_depth`, cached `LiveWindow` host pointer, cached `LiveStackWindow`
     host pointer (uniform 72-byte internal call frames with O(1) depth-based fault unwind).

2. **Single-Source Emitters & Universal (`∀`) `ZellicX86` Soundness (ZERO Runtime Validator):**
   - `emitAluX64_zellic_sound`: universal forward simulation over `ZellicX86.run` for ALL total
     64-bit/32-bit ALU reg & imm instructions across sBPF `v0..v3`, `LDDW`, and endianness ops,
     holding for EVERY nondeterministic undefined-flag oracle choice (`QuietOracle`).
   - `emitGuardedDiv64_zellic_sound`, `emitGuardedDiv32_zellic_sound`, `emitGuardedDivX64_zellic_sound`:
     universal `#DE`-free guarded `DIV`/`IDIV` forward simulation proving hardware `#DE` NEVER fires
     on `divisor == 0` or signed `INT_MIN / -1`, branching cleanly to the fault epilogue and computing
     exact quotient/remainder on all valid inputs across all 6 undefined flags.
   - `compileJccX64_zellic_sound`: universal conditional branch forward simulation covering all 11
     `Sbpf.JmpCond` predicates × 64/32-bit × reg/imm.
   - `compileAluBlockX64_zellic_sound`: universal arbitrary straight-line basic-block forward
     simulation (`∀ (blk : List Sbpf.Insn) ...`) directly over `ZellicX86.run`.

3. **Full Native SysV x86-64 Codegen (`compileSbpfX64`, `compileIrX64`):**
   - Exact 2-pass label/fixup assembler using the certified `X64Encoder` primitives, per-block fast-path
     CU metering with exact early-fault refund and cold slow-path fallback for bit-exact mid-block OOC,
     overflow-safe 4-region memory translation (`stack → input → heap → rodata`), `WindowedRce` &
     `DynamicFrame` cached host-pointer fast paths, `Peephole` fused dead-temp compare-and-branch,
     internal calls (`callImm` / `callReg`, depth 64), and `exit`.

Strictly `[propext, Classical.choice, Quot.sound]` (`#trjitt_verify_axioms`);
ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Emit.X64

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step

/-! ## 1. Host x86-64 Register Allocation & Simulation Relation (`X64SimRel`) -/

/-- Dedicated SysV x86-64 host GPR for sBPF guest registers `r0..r9`. -/
def hostReg : Fin 10 → X64Reg
  | ⟨0, _⟩ => r8
  | ⟨1, _⟩ => r9
  | ⟨2, _⟩ => r10
  | ⟨3, _⟩ => r11
  | ⟨4, _⟩ => r12
  | ⟨5, _⟩ => r13
  | ⟨6, _⟩ => r14
  | ⟨7, _⟩ => rbx
  | ⟨8, _⟩ => rbp
  | ⟨9, _⟩ => rsi

/-- Runtime host GPR lookup for `Sbpf.Reg` (`r0..r9`; `r10` lives at `[rdi + 80]`). -/
def hostRegOf (r : Sbpf.Reg) : X64Reg :=
  if h : r.toNat < 10 then hostReg ⟨r.toNat, h⟩ else rax

theorem hostReg_injective {i j : Fin 10} (h : hostReg i = hostReg j) : i = j := by
  revert i j h
  decide

theorem hostReg_ne_rax (i : Fin 10) : hostReg i ≠ rax := by
  revert i; decide

theorem hostReg_ne_rcx (i : Fin 10) : hostReg i ≠ rcx := by
  revert i; decide

theorem hostReg_ne_rdx (i : Fin 10) : hostReg i ≠ rdx := by
  revert i; decide

theorem hostReg_ne_rsp (i : Fin 10) : hostReg i ≠ rsp := by
  revert i; decide

theorem hostReg_ne_rdi (i : Fin 10) : hostReg i ≠ rdi := by
  revert i; decide

theorem hostReg_ne_r15 (i : Fin 10) : hostReg i ≠ r15 := by
  revert i; decide

theorem hostReg_ne_of_ne {i j : Fin 10} (h : i ≠ j) : hostReg i ≠ hostReg j :=
  fun heq => h (hostReg_injective heq)

/-- Canonical register-pinned forward-simulation relation between an sBPF VM state `vm`
    and an authoritative `ZellicX86.State` `s`:
    - Single-step trap flag `TF = false`.
    - `vm.regs` has full 11-register architectural backing (`11 ≤ vm.regs.size`).
    - Every guest register `r0..r9` matches its pinned x86-64 host GPR bit-for-bit.
    - Context pointer `rdi`, stack pointer `rsp`, and CU register `r15` are preserved
      across every register-only instruction sequence. -/
def X64SimRel (vm : Sbpf.VmState) (s : ZellicX86.State) : Prop :=
  s.cpu.rflags.tf = false ∧
  11 ≤ vm.regs.size ∧
  (∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec)

theorem x64SimRel_read {vm : Sbpf.VmState} {s : ZellicX86.State}
    (h : X64SimRel vm s) {r : Sbpf.Reg} (hr : r.toNat < 10) :
    s.cpu.gpr.get (hostReg ⟨r.toNat, hr⟩) = (vm.getReg r).toBitVec := by
  have h1 := h.2.2 ⟨r.toNat, hr⟩
  have hcast : r.toNat.toUInt8 = r := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change r.toNat.toUInt8.toNat = r.toNat
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hcast] using h1

theorem x64SimRel_setReg {vm : Sbpf.VmState} {s s' : ZellicX86.State}
    (h : X64SimRel vm s) {dst : Sbpf.Reg} (hdst : dst.toNat < 10) (v : UInt64)
    (htf : s'.cpu.rflags.tf = false)
    (hd : s'.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) = v.toBitVec)
    (hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
      s'.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i)) :
    X64SimRel (vm.setReg dst v) s' := by
  have hsz : 11 ≤ vm.regs.size := h.2.1
  refine ⟨htf, ?_, ?_⟩
  · simp [Sbpf.VmState.setReg, hsz]
  · intro i
    have hi_u8 : i.val.toUInt8.toNat = i.val := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases heq : i.val = dst.toNat
    · have hget : (vm.setReg dst v).getReg i.val.toUInt8 = v := by
        unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
        rw [hi_u8, heq]
        have hlt : dst.toNat < vm.regs.size := by omega
        simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, hlt]
      have hfin : i = ⟨dst.toNat, hdst⟩ := Fin.ext heq
      rw [hget, hfin, hd]
    · have hget : (vm.setReg dst v).getReg i.val.toUInt8 = vm.getReg i.val.toUInt8 := by
        unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
        rw [hi_u8]
        have hlt1 : i.val < vm.regs.size := by omega
        have hlt2 : dst.toNat < vm.regs.size := by omega
        simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds,
              hlt1, hlt2, Ne.symm heq]
      rw [hget, hother i heq, h.2.2 i]

/-- Postcondition for a register-only x86-64 instruction sequence starting at `s`:
    preserves process memory, `PKRU`, `rdi` (`ctx`), `rsp`, `r15` (`cu`), advances `rip` to `rip'`,
    and maintains `X64SimRel vm' s'`. -/
def X64Post (s : ZellicX86.State) (rip' : Addr) (vm' : Sbpf.VmState) (s' : ZellicX86.State) : Prop :=
  s'.proc = s.proc ∧
  s'.cpu.pkru = s.cpu.pkru ∧
  s'.cpu.rip = rip' ∧
  s'.cpu.gpr.get rdi = s.cpu.gpr.get rdi ∧
  s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
  s'.cpu.gpr.get r15 = s.cpu.gpr.get r15 ∧
  X64SimRel vm' s'

/-- Helper: `StateAt` with a single write to `hostReg dst` (and optional scratch writes to
    `rax`/`rcx`/`rdx`) satisfies `X64Post`. -/
theorem x64Post_of_stateAt {vm : Sbpf.VmState} {s s' : ZellicX86.State} {rip' : Addr}
    {dst : Sbpf.Reg} (hdst : dst.toNat < 10) (v : UInt64)
    (hrel : X64SimRel vm s)
    {g' : Gprs} (hst : StateAt s s' rip' g')
    (hd : g'.get (hostReg ⟨dst.toNat, hdst⟩) = v.toBitVec)
    (hother : ∀ i : Fin 10, i.val ≠ dst.toNat → g'.get (hostReg i) = s.cpu.gpr.get (hostReg i))
    (hrdi : g'.get rdi = s.cpu.gpr.get rdi)
    (hrsp : g'.get rsp = s.cpu.gpr.get rsp)
    (hr15 : g'.get r15 = s.cpu.gpr.get r15) :
    X64Post s rip' (vm.setReg dst v) s' := by
  refine ⟨hst.proc_eq, hst.pkru_eq, hst.rip_eq, ?_, ?_, ?_, ?_⟩
  · rw [hst.gprs_eq]; exact hrdi
  · rw [hst.gprs_eq]; exact hrsp
  · rw [hst.gprs_eq]; exact hr15
  · exact x64SimRel_setReg hrel hdst v hst.tf_false (by rw [hst.gprs_eq]; exact hd)
      (fun i hi => by rw [hst.gprs_eq]; exact hother i hi)

theorem x64Post_of_stateAt_unchanged {vm : Sbpf.VmState} {s s' : ZellicX86.State} {rip' : Addr}
    (hrel : X64SimRel vm s) {g' : Gprs} (hst : StateAt s s' rip' g')
    (hguest : ∀ i : Fin 10, g'.get (hostReg i) = s.cpu.gpr.get (hostReg i))
    (hrdi : g'.get rdi = s.cpu.gpr.get rdi)
    (hrsp : g'.get rsp = s.cpu.gpr.get rsp)
    (hr15 : g'.get r15 = s.cpu.gpr.get r15) :
    X64Post s rip' vm s' := by
  refine ⟨hst.proc_eq, hst.pkru_eq, hst.rip_eq, ?_, ?_, ?_, hst.tf_false, hrel.2.1, ?_⟩
  · rw [hst.gprs_eq]; exact hrdi
  · rw [hst.gprs_eq]; exact hrsp
  · rw [hst.gprs_eq]; exact hr15
  · intro i; rw [hst.gprs_eq, hguest i, hrel.2.2 i]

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

/-! ## 3. Pure-Kernel sBPF ↔ `BitVec` Semantic Bridge Lemmas (ZERO `bv_decide`) -/

section SemanticBridges

theorem sext32To64_toBitVec (imm : Int32) :
    (sext32To64 imm).toBitVec = imm.toBitVec.signExtend 64 := by
  unfold sext32To64
  change BitVec.ofInt 64 imm.toInt = imm.toBitVec.signExtend 64
  rw [← BitVec.ofInt_toInt (x := imm.toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega)]
  rfl

theorem zext32_toBitVec (x : UInt64) :
    (zext32 x).toBitVec = (x.toBitVec.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext32, BitVec.toNat_setWidth]
  have hmod : (x.toBitVec.toNat % 2 ^ 32) % 2 ^ 64 = x.toBitVec.toNat % 2 ^ 32 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega))
  rw [hmod]
  have hmask : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
  change (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32
  rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

theorem uint32_toUInt64_toBitVec (x : UInt32) :
    x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toUInt64.toNat = x.toBitVec.toNat % 2 ^ 64
  rw [UInt32.toNat_toUInt64]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by omega))).symm

theorem uint64_toUInt32_toBitVec (x : UInt64) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toUInt32.toNat = x.toBitVec.toNat % 2 ^ 32
  rw [UInt64.toNat_toUInt32]
  rfl

theorem sext32_ofUInt32_toBitVec (x : UInt32) :
    (sext32To64 (Int32.ofUInt32 x)).toBitVec = x.toBitVec.signExtend 64 := by
  rw [sext32To64_toBitVec]; rfl

theorem uint64_and63_eq_cl_mod64 (b : UInt64) :
    (b &&& 63).toNat = ((b.toBitVec.setWidth 8).toNat % 64) := by
  have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := by decide
  rw [UInt64.toNat_and, h63, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  change b.toNat % 64 = (b.toNat % 256) % 64
  have hdvd : 64 ∣ 256 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]

theorem uint64_and31_eq_cl_mod32 (b : UInt64) :
    (b &&& 31).toNat = ((b.toBitVec.setWidth 8).toNat % 32) := by
  have h31 : (31 : UInt64).toNat = 2 ^ 5 - 1 := by decide
  rw [UInt64.toNat_and, h31, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  change b.toNat % 32 = (b.toNat % 256) % 32
  have hdvd : 32 ∣ 256 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]

theorem uint32_and31_eq_cl_mod32 (b : UInt64) :
    (b.toUInt32 &&& 31).toNat = ((b.toBitVec.setWidth 8).toNat % 32) := by
  have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := by decide
  rw [UInt32.toNat_and, h31, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_toUInt32, BitVec.toNat_setWidth]
  change (b.toNat % 2 ^ 32) % 32 = (b.toNat % 2 ^ 8) % 32
  have h1 : 32 ∣ 2 ^ 32 := by decide
  have h2 : 32 ∣ 2 ^ 8 := by decide
  rw [Nat.mod_mod_of_dvd _ h1, Nat.mod_mod_of_dvd _ h2]

theorem sext32_and63_eq_u8_mod64 (imm : Int32) :
    ((sext32To64 imm) &&& 63).toNat = imm.toUInt32.toUInt8.toNat % 64 := by
  rw [uint64_and63_eq_cl_mod64, sext32To64_toBitVec]
  have h8 : (imm.toBitVec.signExtend 64).setWidth 8 = imm.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega, show i < 64 by omega]
  rw [h8]
  have hu8 : imm.toUInt32.toUInt8.toNat = (imm.toBitVec.setWidth 8).toNat := by
    rw [UInt32.toNat_toUInt8, BitVec.toNat_setWidth]; rfl
  rw [hu8]

theorem sext32_and31_eq_u8_mod32 (imm : Int32) :
    ((sext32To64 imm).toUInt32 &&& 31).toNat = imm.toUInt32.toUInt8.toNat % 32 := by
  rw [uint32_and31_eq_cl_mod32, sext32To64_toBitVec]
  have h8 : (imm.toBitVec.signExtend 64).setWidth 8 = imm.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega, show i < 64 by omega]
  rw [h8]
  have hu8 : imm.toUInt32.toUInt8.toNat = (imm.toBitVec.setWidth 8).toNat := by
    rw [UInt32.toNat_toUInt8, BitVec.toNat_setWidth]; rfl
  rw [hu8]

theorem uint64_shl_and63_toBitVec (a b : UInt64) :
    (a <<< (b &&& 63)).toBitVec = a.toBitVec <<< ((b.toBitVec.setWidth 8).toNat % 64) := by
  rw [UInt64.toBitVec_shiftLeft]
  have hlt : (b &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  have hmod : (b &&& 63).toBitVec.toNat % 64 = ((b.toBitVec.setWidth 8).toNat % 64) := by
    change (b &&& 63).toNat % 64 = _
    rw [Nat.mod_eq_of_lt hlt, uint64_and63_eq_cl_mod64]
  change a.toBitVec <<< ((b &&& 63).toBitVec.toNat % 64) = _
  rw [hmod]

theorem uint64_shr_and63_toBitVec (a b : UInt64) :
    (a >>> (b &&& 63)).toBitVec = a.toBitVec >>> ((b.toBitVec.setWidth 8).toNat % 64) := by
  rw [UInt64.toBitVec_shiftRight]
  have hlt : (b &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  have hmod : (b &&& 63).toBitVec.toNat % 64 = ((b.toBitVec.setWidth 8).toNat % 64) := by
    change (b &&& 63).toNat % 64 = _
    rw [Nat.mod_eq_of_lt hlt, uint64_and63_eq_cl_mod64]
  change a.toBitVec >>> ((b &&& 63).toBitVec.toNat % 64) = _
  rw [hmod]

theorem uint32_shl_and31_toBitVec (a b : UInt64) :
    ((a.toUInt32 <<< (b.toUInt32 &&& 31)).toUInt64).toBitVec =
      ((a.toBitVec.setWidth 32) <<< ((b.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_shiftLeft, uint64_toUInt32_toBitVec]
  have hlt : (b.toUInt32 &&& 31).toNat < 32 := by
    rw [uint32_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  have hmod : (b.toUInt32 &&& 31).toBitVec.toNat % 32 = ((b.toBitVec.setWidth 8).toNat % 32) := by
    change (b.toUInt32 &&& 31).toNat % 32 = _
    rw [Nat.mod_eq_of_lt hlt, uint32_and31_eq_cl_mod32]
  change ((a.toBitVec.setWidth 32) <<< ((b.toUInt32 &&& 31).toBitVec.toNat % 32)).setWidth 64 = _
  rw [hmod]

theorem uint32_shr_and31_toBitVec (a b : UInt64) :
    ((a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64).toBitVec =
      ((a.toBitVec.setWidth 32) >>> ((b.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_shiftRight, uint64_toUInt32_toBitVec]
  have hlt : (b.toUInt32 &&& 31).toNat < 32 := by
    rw [uint32_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  have hmod : (b.toUInt32 &&& 31).toBitVec.toNat % 32 = ((b.toBitVec.setWidth 8).toNat % 32) := by
    change (b.toUInt32 &&& 31).toNat % 32 = _
    rw [Nat.mod_eq_of_lt hlt, uint32_and31_eq_cl_mod32]
  change ((a.toBitVec.setWidth 32) >>> ((b.toUInt32 &&& 31).toBitVec.toNat % 32)).setWidth 64 = _
  rw [hmod]

/-- Pure-kernel bit-by-bit proof that `Sbpf.arsh64` equals `BitVec.sshiftRight` by `cl % 64`. -/
theorem arsh64_toBitVec (x sh : UInt64) :
    (arsh64 x sh).toBitVec = x.toBitVec.sshiftRight ((sh.toBitVec.setWidth 8).toNat % 64) := by
  unfold arsh64
  dsimp only
  rw [← uint64_and63_eq_cl_mod64 sh]
  have hsLt : (sh &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  generalize (sh &&& 63).toNat = s at hsLt ⊢
  have hsign : ((x &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    cases hbit : x.toBitVec.getLsbD 63 with
    | false =>
      have h0 : x &&& 0x8000000000000000 = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
        by_cases h63 : i = 63
        · subst h63; rw [hbit]; rfl
        · have hm : (0x8000000000000000 : UInt64).toBitVec.getLsbD i = false := by
            have : (0x8000000000000000 : UInt64).toBitVec = (1#64 <<< 63) := by decide
            rw [this, BitVec.getLsbD_shiftLeft]
            simp [hi, show ¬ (63 ≤ i) by omega]
          rw [hm]; simp
      simp [h0]
    | true =>
      have hne : x &&& 0x8000000000000000 ≠ 0 := by
        intro h0
        have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 63) h0
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hbit] at this
        have hm : (0x8000000000000000 : UInt64).toBitVec.getLsbD 63 = true := by decide
        rw [hm] at this
        simp at this
      simp [bne, beq_eq_false_iff_ne.mpr hne]
  have hsMod : s.toUInt64.toNat % 64 = s := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt hsLt]
  have hhi_bv : (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
    rw [UInt64.toBitVec_shiftRight]
    change x.toBitVec >>> (s.toUInt64.toNat % 64) = _
    rw [hsMod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, hsign]
  by_cases hcond : x.toBitVec.msb = true ∧ 0 < s
  · obtain ⟨hmsb, hsPos⟩ := hcond
    have h64s : (64 - s).toUInt64.toNat % 64 = 64 - s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat,
            Nat.mod_eq_of_lt (show 64 - s < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 64 - s < 64 by omega)]
    have hcondB : (x.toBitVec.msb && decide (s > 0)) = true := by simp [hmsb, hsPos]
    simp only [hcondB, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or, hhi_bv,
               UInt64.toBitVec_shiftLeft, BitVec.getLsbD_ushiftRight]
    change (x.toBitVec.getLsbD (s + i) ||
            ((0xFFFFFFFFFFFFFFFF : UInt64).toBitVec <<< ((64 - s).toUInt64.toNat % 64)).getLsbD i) = _
    rw [h64s, BitVec.getLsbD_shiftLeft]
    have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
    rw [hall, BitVec.getLsbD_allOnes]
    by_cases hlt : i + s < 64
    · have hnotge : ¬ (64 - s ≤ i) := by omega
      simp [hlt, hnotge, show s + i < 64 by omega, show ¬ (64 ≤ i) by omega, Nat.add_comm]
    · have hge : 64 - s ≤ i := by omega
      have hsub : i - (64 - s) < 64 := by omega
      simp [hlt, hge, hsub, hi, hmsb, show ¬ (64 ≤ i) by omega, show ¬ (s + i < 64) by omega]
  · have hcondB : (x.toBitVec.msb && decide (s > 0)) = false := by
      cases hm : x.toBitVec.msb with
      | false => rfl
      | true =>
        have hs0 : s = 0 := by
          cases hsz : s with
          | zero => rfl
          | succ k => exfalso; exact hcond ⟨hm, by omega⟩
        simp [hs0]
    simp only [hcondB, Bool.false_eq_true, ↓reduceIte, hhi_bv, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + i < 64
    · simp [hlt, show ¬ (64 ≤ i) by omega]
    · have hm : x.toBitVec.msb = false := by
        cases hm : x.toBitVec.msb with
        | false => rfl
        | true =>
          have hs0 : s = 0 := by
            cases hsz : s with
            | zero => rfl
            | succ k => exfalso; exact hcond ⟨hm, by omega⟩
          omega
      have hge64 : 64 ≤ s + i := by omega
      simp [hlt, hm, show ¬ (64 ≤ i) by omega, BitVec.getLsbD_of_ge _ _ hge64]

/-- Pure-kernel bit-by-bit proof that `Sbpf.arsh32` equals zero-extended 32-bit `sshiftRight`. -/
theorem arsh32_toBitVec (x sh : UInt64) :
    (arsh32 x sh).toBitVec =
      ((x.toBitVec.setWidth 32).sshiftRight ((sh.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  unfold arsh32
  dsimp only
  rw [← uint64_and31_eq_cl_mod32 sh, uint32_toUInt64_toBitVec]
  congr 1
  have hsLt : (sh &&& 31).toNat < 32 := by
    rw [uint64_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  generalize (sh &&& 31).toNat = s at hsLt ⊢
  rw [← uint64_toUInt32_toBitVec x]
  generalize x.toUInt32 = x32
  have hsign : ((x32 &&& 0x80000000) != 0) = x32.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    cases hbit : x32.toBitVec.getLsbD 31 with
    | false =>
      have h0 : x32 &&& 0x80000000 = 0 := by
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
        by_cases h31 : i = 31
        · subst h31; rw [hbit]; rfl
        · have hm : (0x80000000 : UInt32).toBitVec.getLsbD i = false := by
            have : (0x80000000 : UInt32).toBitVec = (1#32 <<< 31) := by decide
            rw [this, BitVec.getLsbD_shiftLeft]
            simp [hi, show ¬ (31 ≤ i) by omega]
          rw [hm]; simp
      simp [h0]
    | true =>
      have hne : x32 &&& 0x80000000 ≠ 0 := by
        intro h0
        have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 31) h0
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hbit] at this
        have hm : (0x80000000 : UInt32).toBitVec.getLsbD 31 = true := by decide
        rw [hm] at this
        simp at this
      simp [bne, beq_eq_false_iff_ne.mpr hne]
  have hsMod : s.toUInt32.toNat % 32 = s := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt hsLt]
  have hhi_bv : (x32 >>> s.toUInt32).toBitVec = x32.toBitVec >>> s := by
    rw [UInt32.toBitVec_shiftRight]
    change x32.toBitVec >>> (s.toUInt32.toNat % 32) = _
    rw [hsMod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, hsign]
  by_cases hcond : x32.toBitVec.msb = true ∧ 0 < s
  · obtain ⟨hmsb, hsPos⟩ := hcond
    have h32s : (32 - s).toUInt32.toNat % 32 = 32 - s := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat,
            Nat.mod_eq_of_lt (show 32 - s < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show 32 - s < 32 by omega)]
    have hcondB : (x32.toBitVec.msb && decide (s > 0)) = true := by simp [hmsb, hsPos]
    simp only [hcondB, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, hhi_bv,
               UInt32.toBitVec_shiftLeft, BitVec.getLsbD_ushiftRight]
    change (x32.toBitVec.getLsbD (s + i) ||
            ((0xFFFFFFFF : UInt32).toBitVec <<< ((32 - s).toUInt32.toNat % 32)).getLsbD i) = _
    rw [h32s, BitVec.getLsbD_shiftLeft]
    have hall : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
    rw [hall, BitVec.getLsbD_allOnes]
    by_cases hlt : i + s < 32
    · have hnotge : ¬ (32 - s ≤ i) := by omega
      simp [hlt, hnotge, show s + i < 32 by omega, show ¬ (32 ≤ i) by omega, Nat.add_comm]
    · have hge : 32 - s ≤ i := by omega
      have hsub : i - (32 - s) < 32 := by omega
      simp [hlt, hge, hsub, hi, hmsb, show ¬ (32 ≤ i) by omega, show ¬ (s + i < 32) by omega]
  · have hcondB : (x32.toBitVec.msb && decide (s > 0)) = false := by
      cases hm : x32.toBitVec.msb with
      | false => rfl
      | true =>
        have hs0 : s = 0 := by
          cases hsz : s with
          | zero => rfl
          | succ k => exfalso; exact hcond ⟨hm, by omega⟩
        simp [hs0]
    simp only [hcondB, Bool.false_eq_true, ↓reduceIte, hhi_bv, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + i < 32
    · simp [hlt, show ¬ (32 ≤ i) by omega]
    · have hm : x32.toBitVec.msb = false := by
        cases hm : x32.toBitVec.msb with
        | false => rfl
        | true =>
          have hs0 : s = 0 := by
            cases hsz : s with
            | zero => rfl
            | succ k => exfalso; exact hcond ⟨hm, by omega⟩
          omega
      have hge32 : 32 ≤ s + i := by omega
      simp [hlt, hm, show ¬ (32 ≤ i) by omega, BitVec.getLsbD_of_ge _ _ hge32]

/-- Pure-kernel proof that `uhmul` matches the high 64 bits of unsigned 128-bit `MUL r64`. -/
theorem uhmul_toBitVec (a b : UInt64) :
    (UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)).toBitVec =
      (a.toBitVec.setWidth 128 * b.toBitVec.setWidth 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have haLt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hbLt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have h1 : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  change (a.toNat * b.toNat / 2 ^ 64) % 2 ^ 64 =
    (a.toNat % 2 ^ 128 * (b.toNat % 2 ^ 128) % 2 ^ 128) / 2 ^ 64 % 2 ^ 64
  rw [h1, h2]
  have hprodLt : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
    simpa [show (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 by decide] using this
  rw [Nat.mod_eq_of_lt hprodLt]

/-- Pure-kernel proof that `shmul` matches the high 64 bits of 1-operand signed `IMUL r64`. -/
theorem shmul_toBitVec (a b : UInt64) :
    (Int64.toUInt64 (Int64.ofInt ((Int64.ofUInt64 a).toInt * (Int64.ofUInt64 b).toInt / (2 ^ 64 : Int)))).toBitVec =
      (a.toBitVec.signExtend 128 * b.toBitVec.signExtend 128).extractLsb' 64 64 := by
  have hsa : (Int64.ofUInt64 a).toInt = a.toBitVec.toInt := rfl
  have hsb : (Int64.ofUInt64 b).toInt = b.toBitVec.toInt := rfl
  rw [hsa, hsb]
  have hprod : a.toBitVec.signExtend 128 * b.toBitVec.signExtend 128 =
      BitVec.ofInt 128 (a.toBitVec.toInt * b.toBitVec.toInt) := by
    have h1 : a.toBitVec.signExtend 128 = BitVec.ofInt 128 a.toBitVec.toInt := by
      rw [← BitVec.ofInt_toInt (x := a.toBitVec.signExtend 128),
          BitVec.toInt_signExtend_of_le (by omega)]
    have h2 : b.toBitVec.signExtend 128 = BitVec.ofInt 128 b.toBitVec.toInt := by
      rw [← BitVec.ofInt_toInt (x := b.toBitVec.signExtend 128),
          BitVec.toInt_signExtend_of_le (by omega)]
    rw [h1, h2, ← BitVec.ofInt_mul]
  rw [hprod]
  generalize a.toBitVec.toInt * b.toBitVec.toInt = z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  change (BitVec.ofInt 64 (z / (2 ^ 64 : Int))).toNat =
    (BitVec.ofInt 128 z).toNat / 2 ^ 64 % 2 ^ 64
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hM64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have hM128 : ((2 ^ 128 : Nat) : Int) = (2 ^ 64 : Int) * (2 ^ 64 : Int) := by decide
  have hge0 : 0 ≤ z % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg z (by decide)
  have hgeL : 0 ≤ (z / (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  apply Int.ofNat.inj
  change (((z / (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int)).toNat : Int) =
    (((z % ((2 ^ 128 : Nat) : Int)).toNat / 2 ^ 64 % 2 ^ 64 : Nat) : Int)
  rw [Int.toNat_of_nonneg hgeL, Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg hge0, hM64, hM128]
  omega

/-- Pure-kernel proof that `hor64` matches `or dst, (zext32(imm) <<< 32)`. -/
theorem hor64_toBitVec (a b : UInt64) :
    (a ||| ((zext32 b) <<< 32)).toBitVec =
      a.toBitVec ||| (((b.toBitVec.setWidth 32).setWidth 64) <<< 32) := by
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, zext32_toBitVec]
  rfl

/-- Pure-kernel bit-by-bit proof that `Sbpf.bswap16` matches `AND dst32, 0xFFFF` + `ROR dst16, 8`. -/
theorem bswap16_toBitVec (x : UInt64) :
    (Sbpf.bswap16 x).toBitVec =
      ((((x.toBitVec.setWidth 32 &&& (BitVec.ofNat 32 0xFFFF)).setWidth 64) &&&
        BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((((x.toBitVec.setWidth 32 &&& (BitVec.ofNat 32 0xFFFF)).setWidth 64).setWidth 16).rotateRight 8).setWidth 64) := by
  unfold Sbpf.bswap16
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm0 : (0x00FF : UInt64).toBitVec.getLsbD i = decide (i < 8) := by
    have : (0x00FF : UInt64).toBitVec = BitVec.ofNat 64 0xFF := rfl
    rw [this]; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 => simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                     Nat.div_eq_of_lt (show 0xFF < 2 ^ (n + 8) by
                       have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ n + 8 by omega)
                       omega)]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
             UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  have hclear : (x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64 &&&
      BitVec.ofNat 64 0xFFFFFFFFFFFF0000 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
    by_cases h16 : j < 16
    · have : (BitVec.ofNat 64 0xFFFFFFFFFFFF0000).getLsbD j = false := by
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
        | n + 16 => omega
      simp [this]
    · have : (BitVec.ofNat 32 0xFFFF).getLsbD j = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFFFF < 2 ^ j by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ j by omega)
                omega)]
      simp [this]
  -- Simplify RHS directly using `hclear`
  have hrhs : ∀ k (hk : k < 64),
      (((((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64) &&&
        BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64).setWidth 16).rotateRight 8).setWidth 64).getLsbD k) =
      if k < 8 then x.toBitVec.getLsbD (k + 8)
      else if k < 16 then x.toBitVec.getLsbD (k - 8)
      else false := by
    intro k hk
    rw [hclear, BitVec.zero_or, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases h16 : k < 16
    · have hm16 : ∀ m, m < 16 → (65535#16 : BitVec 16).getLsbD m = true := by
        intro m hm
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
        | n + 16 => omega
      have hm16e : ∀ m (hm : m < 16), (65535#16 : BitVec 16)[m] = true := fun m hm => by
        rw [← BitVec.getLsbD_eq_getElem hm]
        exact hm16 m hm
      rw [BitVec.getLsbD_rotateRight]
      by_cases h8 : k < 8
      · have hlt : k < 16 - 8 % 16 := by omega
        have hk8 : k + 8 < 16 := by omega
        simp [h8, hlt, h16, hk8, show 8 % 16 + k < 32 by omega, show 8 % 16 + k < 64 by omega,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_and, Nat.add_comm, hm16 (k + 8) hk8]
      · have hnotlt : ¬ (k < 16 - 8 % 16) := by omega
        have hksub : k - 8 < 16 := by omega
        have heq : k - (16 - 8 % 16) = k - 8 := by omega
        simp [h8, hnotlt, h16, hksub, show k - (16 - 8 % 16) < 32 by omega, show k - (16 - 8 % 16) < 64 by omega,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_and, heq, hm16e (k - 8) hksub]
    · simp [h16, show ¬ (k < 8) by omega]
  have hr := hrhs i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and] at hr
  rw [hr]
  -- Simplify LHS for `i < 8`, `8 ≤ i < 16`, `16 ≤ i < 64`
  change (((((x.toBitVec &&& (0x00FF : UInt64).toBitVec) <<< 8).getLsbD i) ||
          (((x.toBitVec &&& (0xFF00 : UInt64).toBitVec) >>> 8).getLsbD i))) = _
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases h8 : i < 8
  · have hnot8 : ¬ (8 ≤ i) := by omega
    have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = true := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      | n + 8 => omega
    rw [hff00]
    simp [h8, hnot8, hi, Nat.add_comm]
  · by_cases h16 : i < 16
    · have hge8 : 8 ≤ i := by omega
      have hsub8 : i - 8 < 8 := by omega
      have h00ff : (0x00FF : UInt64).toBitVec.getLsbD (i - 8) = true := by
        generalize i - 8 = m at hsub8
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
        | n + 8 => omega
      have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = false := by
        simp [show (0xFF00 : UInt64).toBitVec = BitVec.ofNat 64 0xFF00 from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFF00 < 2 ^ (8 + i) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ 8 + i by omega)
                omega)]
      rw [h00ff, hff00]
      simp [h8, h16, hge8, hi]
    · have h00ff : (0x00FF : UInt64).toBitVec.getLsbD (i - 8) = false := by
        simp [show (0x00FF : UInt64).toBitVec = BitVec.ofNat 64 0x00FF from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0x00FF < 2 ^ (i - 8) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ i - 8 by omega)
                omega)]
      have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = false := by
        simp [show (0xFF00 : UInt64).toBitVec = BitVec.ofNat 64 0xFF00 from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFF00 < 2 ^ (8 + i) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ 8 + i by omega)
                omega)]
      rw [h00ff, hff00]
      simp [h8, h16, hi]

/-- Helper: bit `i < 32` of `ZellicX86.bswap (v : BitVec 32)`. -/
private theorem zellic_bswap32_getLsbD (v : BitVec 32) (i : Nat) (hi : i < 32) :
    (ZellicX86.bswap v).getLsbD i =
      if i < 8 then v.getLsbD (24 + i)
      else if i < 16 then v.getLsbD (16 + (i - 8))
      else if i < 24 then v.getLsbD (8 + (i - 16))
      else v.getLsbD (i - 24) := by
  unfold ZellicX86.bswap toBytesLE
  simp only [show 32 / 8 = 4 by rfl, List.range_succ, List.range_zero, List.map_append,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.reverse_cons, List.reverse_nil, ofBytesLE]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.or_false,
             hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega, Nat.add_comm]
  · by_cases h16 : i < 16
    · have h1 : ¬ (i < 8) := h8
      have h2 : 8 ≤ i := by omega
      have h3 : i - 8 < 8 := by omega
      have h4 : ¬ (8 ≤ i - 8) := by omega
      simp [h1, h16, h2, h3, h4, show i - 8 < 32 by omega, Nat.add_comm]
    · by_cases h24 : i < 24
      · have h1 : ¬ (i < 8) := h8
        have h2 : ¬ (i < 16) := h16
        have h3 : 8 ≤ i := by omega
        have h4 : 8 ≤ i - 8 := by omega
        have h5 : i - 8 - 8 < 8 := by omega
        have h6 : ¬ (8 ≤ i - 8 - 8) := by omega
        have hsub : i - 8 - 8 = i - 16 := by omega
        simp [h1, h2, h24, h3, h4, h5, h6, hsub, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
              show i - 16 < 8 by omega, show ¬ (8 ≤ i - 16) by omega,
              show ¬ (i - 8 < 8) by omega, show 8 + (i - 16) = i - 8 by omega, Nat.add_comm]
      · have h1 : ¬ (i < 8) := h8
        have h2 : ¬ (i < 16) := h16
        have h3 : ¬ (i < 24) := h24
        have h4 : 8 ≤ i := by omega
        have h5 : 8 ≤ i - 8 := by omega
        have h6 : 8 ≤ i - 8 - 8 := by omega
        have h7 : i - 8 - 8 - 8 < 8 := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, hsub,
              show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
              show i - 8 < 32 by omega, show i - 8 - 8 < 32 by omega, show i - 24 < 32 by omega]
        try (congr 1; omega)

/-- Helper: bit `i < 64` of `Sbpf.bswap32 x`. -/
private theorem sbpf_bswap32_getLsbD (x : UInt64) (i : Nat) (hi : i < 64) :
    (Sbpf.bswap32 x).toBitVec.getLsbD i =
      if i < 8 then x.toBitVec.getLsbD (24 + i)
      else if i < 16 then x.toBitVec.getLsbD (16 + (i - 8))
      else if i < 24 then x.toBitVec.getLsbD (8 + (i - 16))
      else if i < 32 then x.toBitVec.getLsbD (i - 24)
      else false := by
  unfold Sbpf.bswap32
  have hbyte : ∀ (lo : Nat) (m : UInt64) (hm : m.toBitVec = (BitVec.ofNat 64 0xFF) <<< lo) (k : Nat),
      m.toBitVec.getLsbD k = decide (lo ≤ k ∧ k < lo + 8 ∧ k < 64) := by
    intro lo m hm k
    rw [hm, BitVec.getLsbD_shiftLeft]
    by_cases h1 : k < 64
    · by_cases h2 : lo ≤ k
      · by_cases h3 : k - lo < 8
        · have : (BitVec.ofNat 64 0xFF).getLsbD (k - lo) = true := by
            generalize k - lo = d at h3
            match d with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            | n + 8 => omega
          simp [h1, h2, this, show k < lo + 8 by omega]
        · have : (BitVec.ofNat 64 0xFF).getLsbD (k - lo) = false := by
            simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                  Nat.div_eq_of_lt (show 0xFF < 2 ^ (k - lo) by
                    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ k - lo by omega)
                    omega)]
          simp [h1, h2, this, show ¬ (k < lo + 8) by omega]
      · simp [h1, h2]
    · simp [h1]
  have hm0 : ∀ k, (0x000000FF : UInt64).toBitVec.getLsbD k = decide (0 ≤ k ∧ k < 8 ∧ k < 64) :=
    hbyte 0 0x000000FF (by decide)
  have hm1 : ∀ k, (0x0000FF00 : UInt64).toBitVec.getLsbD k = decide (8 ≤ k ∧ k < 16 ∧ k < 64) :=
    hbyte 8 0x0000FF00 (by decide)
  have hm2 : ∀ k, (0x00FF0000 : UInt64).toBitVec.getLsbD k = decide (16 ≤ k ∧ k < 24 ∧ k < 64) :=
    hbyte 16 0x00FF0000 (by decide)
  have hm3 : ∀ k, (0xFF000000 : UInt64).toBitVec.getLsbD k = decide (24 ≤ k ∧ k < 32 ∧ k < 64) :=
    hbyte 24 0xFF000000 (by decide)
  change ((((x.toBitVec &&& (0x000000FF : UInt64).toBitVec) <<< 24) |||
           ((x.toBitVec &&& (0x0000FF00 : UInt64).toBitVec) <<< 8) |||
           ((x.toBitVec &&& (0x00FF0000 : UInt64).toBitVec) >>> 8) |||
           ((x.toBitVec &&& (0xFF000000 : UInt64).toBitVec) >>> 24)).getLsbD i) = _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_and, hm0, hm1, hm2, hm3, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (24 ≤ i) by omega, show ¬ (8 ≤ i) by omega,
          show ¬ (16 ≤ 8 + i) by omega, show 24 ≤ 24 + i by omega,
          show 24 + i < 32 by omega, show 24 + i < 64 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show ¬ (24 ≤ i) by omega, show 8 ≤ i by omega,
            show ¬ (8 ≤ i - 8) by omega, show 16 ≤ 8 + i by omega, show 8 + i < 24 by omega,
            show 8 + i < 64 by omega, show ¬ (24 + i < 32) by omega,
            show 16 + (i - 8) = 8 + i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬ (24 ≤ i) by omega, show 8 ≤ i by omega,
              show 8 ≤ i - 8 by omega, show i - 8 < 16 by omega, show i - 8 < 64 by omega,
              show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega,
              show 8 + (i - 16) = i - 8 by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show 24 ≤ i by omega, show i - 24 < 8 by omega,
                show i - 24 < 64 by omega, show ¬ (i - 8 < 16) by omega,
                show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega]
        · simp [h8, h16, h24, h32, show ¬ (i - 24 < 8) by omega, show ¬ (i - 8 < 16) by omega,
                show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega]

theorem bswap32_toBitVec (x : UInt64) :
    (Sbpf.bswap32 x).toBitVec = (ZellicX86.bswap (x.toBitVec.setWidth 32)).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sbpf_bswap32_getLsbD x i hi, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [zellic_bswap32_getLsbD _ i h32]
    by_cases h8 : i < 8
    · simp [h8, h32, BitVec.getLsbD_setWidth, show 24 + i < 32 by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, h32, BitVec.getLsbD_setWidth, show 16 + (i - 8) < 32 by omega]
      · by_cases h24 : i < 24
        · simp [h8, h16, h24, h32, BitVec.getLsbD_setWidth, show 8 + (i - 16) < 32 by omega]
        · simp [h8, h16, h24, h32, BitVec.getLsbD_setWidth, show i - 24 < 32 by omega]
  · have hge : (ZellicX86.bswap (x.toBitVec.setWidth 32)).getLsbD i = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hge, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
          show ¬ (i < 24) by omega, h32]

theorem bswap64_toBitVec (x : UInt64) :
    (Sbpf.bswap64 x).toBitVec = ZellicX86.bswap x.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold Sbpf.bswap64 ZellicX86.bswap toBytesLE
  simp only [show 64 / 8 = 8 by rfl, List.range_succ, List.range_zero, List.map_append,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.reverse_cons, List.reverse_nil, ofBytesLE]
  -- Simplify LHS via `sbpf_bswap32_getLsbD`
  change ((((Sbpf.bswap32 (x &&& 0xFFFFFFFF)).toBitVec <<< 32) |||
           (Sbpf.bswap32 (x >>> 32)).toBitVec).getLsbD i) = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, sbpf_bswap32_getLsbD _ i hi]
  simp only [hi, decide_true, Bool.true_and,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.or_false]
  have hlo32 : ∀ k, k < 32 → (x &&& 0xFFFFFFFF).toBitVec.getLsbD k = x.toBitVec.getLsbD k := by
    intro k hk
    rw [show (x &&& 0xFFFFFFFF) = zext32 x from rfl, zext32_toBitVec,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, show k < 64 by omega]
  have hhi32 : ∀ k, (x >>> 32).toBitVec.getLsbD k = x.toBitVec.getLsbD (32 + k) := by
    intro k
    change (x.toBitVec >>> 32).getLsbD k = _
    rw [BitVec.getLsbD_ushiftRight]
  by_cases h32 : i < 32
  · have hnot32 : ¬ (32 ≤ i) := by omega
    simp only [hnot32, decide_false, Bool.false_and, Bool.false_or, hhi32]
    by_cases h8 : i < 8
    · simp [h8, h32, show ¬ (8 ≤ i) by omega, show 32 + (24 + i) = 56 + i by omega, Nat.add_comm]
    · by_cases h16 : i < 16
      · simp [h8, h16, h32, show 8 ≤ i by omega, show i - 8 < 8 by omega,
              show ¬ (8 ≤ i - 8) by omega, show i - 8 < 64 by omega,
              show 32 + (16 + (i - 8)) = 48 + (i - 8) by omega, Nat.add_comm]
      · by_cases h24 : i < 24
        · simp [h8, h16, h24, h32, show 8 ≤ i by omega, show 8 ≤ i - 8 by omega,
                show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8) by omega, show i - 8 < 64 by omega,
                show i - 8 - 8 < 64 by omega,
                show 32 + (8 + (i - 16)) = 40 + (i - 8 - 8) by omega, Nat.add_comm]
        · simp [h8, h16, h24, h32, show 8 ≤ i by omega, show 8 ≤ i - 8 by omega,
                show 8 ≤ i - 8 - 8 by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8 - 8) by omega, show i - 8 < 64 by omega,
                show i - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 < 64 by omega,
                show 32 + (i - 24) = 32 + (i - 8 - 8 - 8) by omega, Nat.add_comm]
  · have hge32 : 32 ≤ i := by omega
    have hsub32 : i - 32 < 32 := by omega
    simp only [hge32, decide_true, Bool.true_and, sbpf_bswap32_getLsbD _ (i - 32) (by omega),
               show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
               show ¬ (i < 24) by omega, h32, ↓reduceIte, Bool.or_false]
    by_cases h40 : i < 40
    · simp only [show i - 32 < 8 by omega, ↓reduceIte]
      rw [hlo32 _ (show 24 + (i - 32) < 32 by omega)]
      simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
            show 8 ≤ i - 8 - 8 - 8 by omega, show ¬ (i < 8) by omega,
            show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
            show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
            show ¬ (8 ≤ i - 8 - 8 - 8 - 8) by omega,
            show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
            show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
            show 24 + (i - 32) = 24 + (i - 8 - 8 - 8 - 8) by omega]
    · by_cases h48 : i < 48
      · simp only [show ¬ (i - 32 < 8) by omega, show i - 32 < 16 by omega, ↓reduceIte]
        rw [hlo32 _ (show 16 + (i - 32 - 8) < 32 by omega)]
        simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
              show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
              show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
              show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
              show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
              show ¬ (8 ≤ i - 8 - 8 - 8 - 8 - 8) by omega,
              show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
              show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
              show i - 8 - 8 - 8 - 8 - 8 < 64 by omega,
              show 16 + (i - 32 - 8) = 16 + (i - 8 - 8 - 8 - 8 - 8) by omega]
      · by_cases h56 : i < 56
        · simp only [show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                     show i - 32 < 24 by omega, ↓reduceIte]
          rw [hlo32 _ (show 8 + (i - 32 - 16) < 32 by omega)]
          simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 - 8 - 8 by omega,
                show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8 - 8 - 8 - 8 - 8) by omega,
                show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show 8 + (i - 32 - 16) = 8 + (i - 8 - 8 - 8 - 8 - 8 - 8) by omega]
        · simp only [show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                     show ¬ (i - 32 < 24) by omega, hsub32, ↓reduceIte]
          rw [hlo32 _ (show i - 32 - 24 < 32 by omega)]
          simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 - 8 - 8 by omega,
                show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 32 - 24 = i - 8 - 8 - 8 - 8 - 8 - 8 - 8 by omega,
                BitVec.getLsbD_eq_getElem]

end SemanticBridges

/-! ## 4. Single-Source Pure x86-64 Instruction Emitters (Shared by Proofs & Codegen) -/

/-- Whether an `Sbpf.AluOp` is a division/modulo operation requiring `#DE`-free guards. -/
def isDivOp : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _                           => false

/-- Map `Sbpf.JmpCond` to the exact `X64Cond` after `CMP` (or `TEST` for `.set`). -/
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

/-- Emit a total 64-bit register-register ALU op on pinned host GPRs `d, s`. -/
def emitAlu64RegX64 (op : AluOp) (d s : X64Reg) : List Byte :=
  match op with
  | .add   => alu64rr .add d s
  | .sub   => alu64rr .sub d s
  | .mul   => imul64rr d s
  | .or    => alu64rr .or d s
  | .and   => alu64rr .and d s
  | .xor   => alu64rr .xor d s
  | .mov   => mov64rr d s
  | .neg   => neg64 d
  | .lsh   => mov64rr rcx s ++ shift64cl .shl d
  | .rsh   => mov64rr rcx s ++ shift64cl .shr d
  | .arsh  => mov64rr rcx s ++ shift64cl .sar d
  | .uhmul => mov64rr rax d ++ mul64 s ++ mov64rr d rdx
  | .shmul => mov64rr rax d ++ imul64Wide s ++ mov64rr d rdx
  | .hor64 => mov32rr rax s ++ shift64imm .shl rax 32 ++ alu64rr .or d rax
  | _      => []

/-- Emit a total 64-bit register-immediate ALU op across sBPF `v0..v3` on pinned host GPR `d`. -/
def emitAlu64ImmX64 (ver : Version) (op : AluOp) (d : X64Reg) (imm : Int32) : List Byte :=
  match op with
  | .add   => alu64ri32 .add d imm
  | .sub   => if ver.swapSubImm then neg64 d ++ alu64ri32 .add d imm else alu64ri32 .sub d imm
  | .mul   => mov64ri32 rax imm ++ imul64rr d rax
  | .or    => alu64ri32 .or d imm
  | .and   => alu64ri32 .and d imm
  | .xor   => alu64ri32 .xor d imm
  | .mov   => mov64ri32 d imm
  | .neg   => neg64 d
  | .lsh   => shift64imm .shl d imm.toUInt32.toUInt8
  | .rsh   => shift64imm .shr d imm.toUInt32.toUInt8
  | .arsh  => shift64imm .sar d imm.toUInt32.toUInt8
  | .uhmul => mov64rr rax d ++ mov32ri rcx imm.toUInt32 ++ mul64 rcx ++ mov64rr d rdx
  | .shmul => mov64rr rax d ++ mov64ri32 rcx imm ++ imul64Wide rcx ++ mov64rr d rdx
  | .hor64 => mov32ri rax imm.toUInt32 ++ shift64imm .shl rax 32 ++ alu64rr .or d rax
  | _      => []

/-- Emit a total 32-bit register-register ALU op across sBPF `v0..v3` on pinned host GPRs `d, s`. -/
def emitAlu32RegX64 (ver : Version) (op : AluOp) (d s : X64Reg) : List Byte :=
  let ext := if ver.explicitSignExt then [] else movsxd d d
  match op with
  | .add  => alu32rr .add d s ++ ext
  | .sub  => alu32rr .sub d s ++ ext
  | .mul  => imul32rr d s ++ (if ver.enablePqr then [] else ext)
  | .or   => alu32rr .or d s
  | .and  => alu32rr .and d s
  | .xor  => alu32rr .xor d s
  | .mov  => if ver.explicitSignExt then movsxd d s else mov32rr d s
  | .neg  => neg32 d
  | .lsh  => mov64rr rcx s ++ shift32cl .shl d
  | .rsh  => mov64rr rcx s ++ shift32cl .shr d
  | .arsh => mov64rr rcx s ++ shift32cl .sar d
  | _     => []

/-- Emit a total 32-bit register-immediate ALU op across sBPF `v0..v3` on pinned host GPR `d`. -/
def emitAlu32ImmX64 (ver : Version) (op : AluOp) (d : X64Reg) (imm : Int32) : List Byte :=
  let ext := if ver.explicitSignExt then [] else movsxd d d
  match op with
  | .add  => alu32ri32 .add d imm ++ ext
  | .sub  => (if ver.swapSubImm then neg32 d ++ alu32ri32 .add d imm else alu32ri32 .sub d imm) ++ ext
  | .mul  => mov32ri rax imm.toUInt32 ++ imul32rr d rax ++ (if ver.enablePqr then [] else ext)
  | .or   => alu32ri32 .or d imm
  | .and  => alu32ri32 .and d imm
  | .xor  => alu32ri32 .xor d imm
  | .mov  => mov32ri d imm.toUInt32
  | .neg  => neg32 d
  | .lsh  => shift32imm .shl d imm.toUInt32.toUInt8
  | .rsh  => shift32imm .shr d imm.toUInt32.toUInt8
  | .arsh => shift32imm .sar d imm.toUInt32.toUInt8
  | _     => []

/-- Emit an sBPF endianness conversion (`LE`/`BE` 16/32/64) on pinned host GPR `d`. -/
def emitEndianX64 (k : EndianKind) (d : X64Reg) : List Byte :=
  match k with
  | .le16 => alu32ri32 .and d 0xFFFF
  | .le32 => mov32rr d d
  | .le64 => []
  | .be16 => alu32ri32 .and d 0xFFFF ++ ror16imm d 8
  | .be32 => bswap32 d
  | .be64 => bswap64 d

/-- Emit a 64-bit `LDDW` immediate load on pinned host GPR `d`. -/
def emitLddwX64 (d : X64Reg) (imm : UInt64) : List Byte :=
  mov64ri d imm

/-- Predicate identifying total pure-register sBPF instructions (no faults, `r0..r9` only). -/
def isTotalAluInsn : Insn → Bool
  | .alu64Reg op dst src => !isDivOp op && dst < 10 && src < 10
  | .alu64Imm op dst _   => !isDivOp op && dst < 10
  | .alu32Reg op dst src =>
      !isDivOp op && op != .uhmul && op != .shmul && op != .hor64 && dst < 10 && src < 10
  | .alu32Imm op dst _   =>
      !isDivOp op && op != .uhmul && op != .shmul && op != .hor64 && dst < 10
  | .endian _ dst        => dst < 10
  | .lddw dst _          => dst < 10
  | _                    => false

/-- Pure single-instruction emitter for any total pure-register sBPF instruction. -/
def emitAluInsnX64 (ver : Version) : Insn → List Byte
  | .alu64Reg op dst src => emitAlu64RegX64 op (hostRegOf dst) (hostRegOf src)
  | .alu64Imm op dst imm => emitAlu64ImmX64 ver op (hostRegOf dst) imm
  | .alu32Reg op dst src => emitAlu32RegX64 ver op (hostRegOf dst) (hostRegOf src)
  | .alu32Imm op dst imm => emitAlu32ImmX64 ver op (hostRegOf dst) imm
  | .endian k dst        => emitEndianX64 k (hostRegOf dst)
  | .lddw dst imm        => emitLddwX64 (hostRegOf dst) imm
  | _                    => []

/-- Compile an arbitrary straight-line basic block of total ALU/endian/LDDW sBPF instructions. -/
def compileAluBlockX64 (ver : Version) : List Insn → List Byte
  | []      => []
  | i :: is => emitAluInsnX64 ver i ++ compileAluBlockX64 ver is

/-- Constant-length `#DE`-free 64-bit guarded `DIV`/`IDIV` core (divisor preloaded in `rcx`,
    `faultOff` relative to the END of this sequence: 20 bytes unsigned, 45 bytes signed). -/
def emitGuardedDiv64Core (isMod isSigned : Bool) (d : X64Reg) (faultOff : Int32) : List Byte :=
  let resReg := if isMod then rdx else rax
  if !isSigned then
    -- 3 + 6 + 3 + 2 + 3 + 3 = 20 bytes
    test64rr rcx rcx ++
    jccRel32 .e (faultOff + 11) ++
    mov64rr rax d ++
    alu32rr .xor rdx rdx ++
    div64 rcx ++
    mov64rr d resReg
  else
    -- 3 + 6 + 4 + 2 + 10 + 3 + 6 + 3 + 2 + 3 + 3 = 45 bytes
    test64rr rcx rcx ++
    jccRel32 .e (faultOff + 36) ++
    alu64ri32 .cmp rcx (-1) ++
    jccRel8 .ne 19 ++
    mov64ri rax 0x8000000000000000 ++
    alu64rr .cmp d rax ++
    jccRel32 .e (faultOff + 11) ++
    mov64rr rax d ++
    cqo ++
    idiv64 rcx ++
    mov64rr d resReg

theorem emitGuardedDiv64Core_length (isMod isSigned : Bool) (d : X64Reg) (faultOff : Int32) :
    (emitGuardedDiv64Core isMod isSigned d faultOff).length = if isSigned then 45 else 20 := by
  cases isSigned <;> cases isMod <;>
    simp [emitGuardedDiv64Core, test64rr, jccRel32, mov64rr, alu32rr, div64,
          alu64ri32, jccRel8, mov64ri, alu64rr, cqo, idiv64, le32i, le32, le64,
          rexOpt, fitsInt8, rcx, rdx]

/-- Constant-length `#DE`-free 32-bit guarded `DIV`/`IDIV` core (divisor preloaded in `rcx`,
    `faultOff` relative to the END of this sequence: 18 bytes unsigned, 37 bytes signed). -/
def emitGuardedDiv32Core (isMod isSigned : Bool) (d : X64Reg) (faultOff : Int32) : List Byte :=
  let resReg := if isMod then rdx else rax
  if !isSigned then
    -- 2 + 6 + 3 + 2 + 2 + 3 = 18 bytes
    test32rr rcx rcx ++
    jccRel32 .e (faultOff + 10) ++
    mov64rr rax d ++
    alu32rr .xor rdx rdx ++
    div32 rcx ++
    mov64rr d resReg
  else
    -- 2 + 6 + 3 + 2 + 3 + 6 + 6 + 3 + 1 + 2 + 3 = 37 bytes
    test32rr rcx rcx ++
    jccRel32 .e (faultOff + 29) ++
    alu32ri32 .cmp rcx (-1) ++
    jccRel8 .ne 15 ++
    mov64rr rax d ++
    alu32ri32 .cmp rax (Int32.ofUInt32 0x80000000) ++
    jccRel32 .e (faultOff + 9) ++
    mov64rr rax d ++
    cdq ++
    idiv32 rcx ++
    mov64rr d resReg

theorem emitGuardedDiv32Core_length (isMod isSigned : Bool) (d : X64Reg) (faultOff : Int32) :
    (emitGuardedDiv32Core isMod isSigned d faultOff).length = if isSigned then 37 else 18 := by
  have hmin : fitsInt8 (Int32.ofUInt32 0x80000000) = false := by decide
  have hm1 : fitsInt8 (-1 : Int32) = true := by decide
  cases isSigned <;> cases isMod <;>
    simp [emitGuardedDiv32Core, test32rr, jccRel32, mov64rr, alu32rr, div32,
          alu32ri32, jccRel8, cdq, idiv32, le32i, le32, rexOpt, hmin, hm1, rax, rcx, rdx]

/-- Emit complete `#DE`-free 64-bit guarded division/modulo (`reg` or `imm`). -/
def emitGuardedDiv64X64 (ver : Version) (isMod isSigned : Bool) (d : X64Reg)
    (src : Sum X64Reg Int32) (faultOff : Int32) : List Byte :=
  let loadDiv : List Byte := match src with
    | .inl s   => mov64rr rcx s
    | .inr imm =>
      if !isSigned && ver.enablePqr then mov32ri rcx imm.toUInt32 else mov64ri32 rcx imm
  loadDiv ++ emitGuardedDiv64Core isMod isSigned d faultOff

/-- Emit complete `#DE`-free 32-bit guarded division/modulo (`reg` or `imm`). -/
def emitGuardedDiv32X64 (isMod isSigned : Bool) (d : X64Reg)
    (src : Sum X64Reg Int32) (faultOff : Int32) : List Byte :=
  let loadDiv : List Byte := match src with
    | .inl s   => mov64rr rcx s
    | .inr imm => mov32ri rcx imm.toUInt32
  loadDiv ++ emitGuardedDiv32Core isMod isSigned d faultOff

/-- Emit 64-bit conditional branch (`Jcc rel32`) comparing pinned host GPRs `d, s`. -/
def emitJcc64RegX64 (c : JmpCond) (d s : X64Reg) (relOff : Int32) : List Byte :=
  (match c with | .set => test64rr d s | _ => alu64rr .cmp d s) ++
  jccRel32 (jmpCondToX64 c) relOff

/-- Emit 64-bit conditional branch (`Jcc rel32`) comparing pinned host GPR `d` with sign-ext `imm32`. -/
def emitJcc64ImmX64 (c : JmpCond) (d : X64Reg) (imm : Int32) (relOff : Int32) : List Byte :=
  (match c with | .set => test64ri32 d imm | _ => alu64ri32 .cmp d imm) ++
  jccRel32 (jmpCondToX64 c) relOff

/-- Emit 32-bit conditional branch (`Jcc rel32`) comparing low 32 bits of pinned host GPRs `d, s`. -/
def emitJcc32RegX64 (c : JmpCond) (d s : X64Reg) (relOff : Int32) : List Byte :=
  (match c with | .set => test32rr d s | _ => alu32rr .cmp d s) ++
  jccRel32 (jmpCondToX64 c) relOff

/-- Emit 32-bit conditional branch (`Jcc rel32`) comparing low 32 bits of `d` with `imm32`. -/
def emitJcc32ImmX64 (c : JmpCond) (d : X64Reg) (imm : Int32) (relOff : Int32) : List Byte :=
  (match c with | .set => test32ri32 d imm.toUInt32 | _ => alu32ri32 .cmp d imm) ++
  jccRel32 (jmpCondToX64 c) relOff

/-! ## 5. Universal (`∀`) `ZellicX86` Forward-Simulation Theorems (ZERO Runtime Validator!) -/

section UniversalProofs

private theorem gpr_set_preserves_other (g : Gprs) {dst : Fin 10} (v : BitVec 64) :
    (∀ i : Fin 10, i.val ≠ dst.val → (g.set (hostReg dst) v).get (hostReg i) = g.get (hostReg i)) ∧
    (g.set (hostReg dst) v).get rdi = g.get rdi ∧
    (g.set (hostReg dst) v).get rsp = g.get rsp ∧
    (g.set (hostReg dst) v).get r15 = g.get r15 := by
  refine ⟨fun i hi => gprs_get_set_ne g (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)) v,
          gprs_get_set_ne g (hostReg_ne_rdi dst) v,
          gprs_get_set_ne g (hostReg_ne_rsp dst) v,
          gprs_get_set_ne g (hostReg_ne_r15 dst) v⟩

/-- Helper for stepping `mov64rr rcx s ++ shift64cl op d`. -/
private theorem exec_shift64_reg {prof : Profile} {s : ZellicX86.State}
    (op : X64ShiftOp) (d src : Fin 10)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr rcx (hostReg src) ++ shift64cl op (hostReg d))) :
    ExecSteps prof 2 s (fun s' =>
      let c := ((s.cpu.gpr.get (hostReg src)).setWidth 8).toNat % 64
      StateAt s s' (s.cpu.rip.add (mov64rr rcx (hostReg src) ++ shift64cl op (hostReg d)).length)
        ((s.cpu.gpr.set rcx (s.cpu.gpr.get (hostReg src))).set (hostReg d)
          (evalX64Shift op (s.cpu.gpr.get (hostReg d)) c))) := by
  have h1 := step_mov64rr prof s rcx (hostReg src) htf (BytesAt.append_left hcode)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 hst1 => ?_
  have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
  have h2 := step_shift64cl prof s1 op (hostReg d) hst1.tf_false hcode2
  refine ExecSteps.mono h2 fun s2 hst2 => ?_
  have htr := StateAt.trans hst1 hst2
  have hlen : (mov64rr rcx (hostReg src) ++ shift64cl op (hostReg d)).length = 3 + 3 := by
    simp [mov64rr, shift64cl]
  rw [hst1.rip_eq, hst1.gprs_eq, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rcx d).symm] at htr
  simpa [hlen, addr_add_add] using htr

/-- Helper for stepping `mov64rr rcx s ++ shift32cl op d`. -/
private theorem exec_shift32_reg {prof : Profile} {s : ZellicX86.State}
    (op : X64ShiftOp) (d src : Fin 10)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr rcx (hostReg src) ++ shift32cl op (hostReg d))) :
    ExecSteps prof 2 s (fun s' =>
      let c := ((s.cpu.gpr.get (hostReg src)).setWidth 8).toNat % 32
      StateAt s s' (s.cpu.rip.add (mov64rr rcx (hostReg src) ++ shift32cl op (hostReg d)).length)
        ((s.cpu.gpr.set rcx (s.cpu.gpr.get (hostReg src))).set (hostReg d)
          ((evalX64Shift op ((s.cpu.gpr.get (hostReg d)).setWidth 32) c).setWidth 64))) := by
  have h1 := step_mov64rr prof s rcx (hostReg src) htf (BytesAt.append_left hcode)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 hst1 => ?_
  have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
  have h2 := step_shift32cl prof s1 op (hostReg d) hst1.tf_false hcode2
  refine ExecSteps.mono h2 fun s2 hst2 => ?_
  have htr := StateAt.trans hst1 hst2
  have hlen : (mov64rr rcx (hostReg src) ++ shift32cl op (hostReg d)).length = 3 + (shift32cl op (hostReg d)).length := by
    simp [mov64rr]; omega
  dsimp only at htr ⊢
  rw [hst1.rip_eq, hst1.gprs_eq, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rcx d).symm] at htr
  rw [hlen, ← addr_add_add]
  exact htr

/-- Helper for optionally appending `movsxd d d` after a 32-bit ALU op. -/
private theorem exec_opt_movsxd {prof : Profile} {n : Nat} {s : ZellicX86.State}
    (explicitSignExt : Bool) (d : Fin 10) (c1 : List Byte) (g0 : Gprs) (r32 : UInt32)
    (h1 : ExecSteps prof n s (fun s1 => StateAt s s1 (s.cpu.rip.add c1.length) (g0.set (hostReg d) (r32.toBitVec.setWidth 64))))
    (hcode : BytesAt prof.feat s s.cpu.rip (c1 ++ if explicitSignExt then [] else movsxd (hostReg d) (hostReg d))) :
    ExecReach prof s (fun s' =>
      StateAt s s' (s.cpu.rip.add (c1 ++ if explicitSignExt then [] else movsxd (hostReg d) (hostReg d)).length)
        (g0.set (hostReg d) (if explicitSignExt then r32.toUInt64 else sext32To64 (Int32.ofUInt32 r32)).toBitVec)) := by
  cases explicitSignExt with
  | true =>
    refine execReach_of_steps (ExecSteps.mono h1 fun s1 hst1 => ?_)
    simpa [uint32_toUInt64_toBitVec] using hst1
  | false =>
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1
    have h2 := step_movsxd prof s1 (hostReg d) (hostReg d) hst1.tf_false hcode2
    refine execReach_of_steps (ExecSteps.mono h2 fun s2 hst2 => ?_)
    have htr := StateAt.trans hst1 hst2
    have hsw : (r32.toBitVec.setWidth 64).setWidth 32 = r32.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
    rw [hst1.rip_eq, hst1.gprs_eq, gprs_get_set_self, gprs_set_set_self, hsw, ← sext32_ofUInt32_toBitVec] at htr
    have hlen : (c1 ++ movsxd (hostReg d) (hostReg d)).length = c1.length + 3 := by
      simp [movsxd]
    simpa [hlen, addr_add_add] using htr

/-- Pure single-step sBPF semantics on total pure-register ALU / `endian` / `LDDW` instructions. -/
def execTotalAluInsn (ver : Version) (vm : Sbpf.VmState) : Insn → Sbpf.VmState
  | .alu64Reg op dst src =>
    match evalAlu64 ver op false (vm.getReg dst) (vm.getReg src) with
    | some v => vm.setReg dst v | none => vm
  | .alu64Imm op dst imm =>
    match evalAlu64 ver op true (vm.getReg dst) (sext32To64 imm) with
    | some v => vm.setReg dst v | none => vm
  | .alu32Reg op dst src =>
    match evalAlu32 ver op false (vm.getReg dst) (vm.getReg src) with
    | some v => vm.setReg dst v | none => vm
  | .alu32Imm op dst imm =>
    match evalAlu32 ver op true (vm.getReg dst) (sext32To64 imm) with
    | some v => vm.setReg dst v | none => vm
  | .endian k dst => vm.setReg dst (evalEndian k (vm.getReg dst))
  | .lddw dst imm => vm.setReg dst imm
  | _             => vm

private theorem emitAlu64RegX64_sound (prof : Profile) (ver : Version) (op : AluOp)
    (dst src : Sbpf.Reg) (hndiv : !isDivOp op = true) (hdst : dst.toNat < 10) (hsrc : src.toNat < 10)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitAlu64RegX64 op (hostReg ⟨dst.toNat, hdst⟩) (hostReg ⟨src.toNat, hsrc⟩))) :
    let d : Fin 10 := ⟨dst.toNat, hdst⟩
    let r : Fin 10 := ⟨src.toNat, hsrc⟩
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitAlu64RegX64 op (hostReg d) (hostReg r)).length)
      (match evalAlu64 ver op false (vm.getReg dst) (vm.getReg src) with | some v => vm.setReg dst v | none => vm)) := by
  have htf := hrel.1
  let d : Fin 10 := ⟨dst.toNat, hdst⟩
  let r : Fin 10 := ⟨src.toNat, hsrc⟩
  have hgd := x64SimRel_read hrel hdst
  have hgr := x64SimRel_read hrel hsrc
  have hbin : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (alu64rr xop (hostReg d) (hostReg r)) →
      evalX64Alu xop (vm.getReg dst).toBitVec (vm.getReg src).toBitVec = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (alu64rr xop (hostReg d) (hostReg r)).length) (vm.setReg dst v)) := by
    intro xop hnc v hc hv
    have h1 := step_alu64rr prof s xop hnc (hostReg d) (hostReg r) htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [alu64rr] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, hgr, hv]
  have hsh : ∀ (sop : X64ShiftOp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (mov64rr rcx (hostReg r) ++ shift64cl sop (hostReg d)) →
      evalX64Shift sop (vm.getReg dst).toBitVec (((vm.getReg src).toBitVec.setWidth 8).toNat % 64) = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (mov64rr rcx (hostReg r) ++ shift64cl sop (hostReg d)).length) (vm.setReg dst v)) := by
    intro sop v hc hv
    have h1 := exec_shift64_reg sop d r htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ ?_ ?_ ?_ ?_
    · rw [gprs_get_set_self, hgd, hgr, hv]
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rcx i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rcx ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rcx ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rcx ≠ r15)]
  cases op with
  | div | mod | sdiv | smod => simp [isDivOp] at hndiv
  | add => exact hbin .add (by decide) _ hcode (by simp [evalX64Alu, UInt64.toBitVec_add])
  | sub => exact hbin .sub (by decide) _ hcode (by simp [evalX64Alu, UInt64.toBitVec_sub])
  | or  => exact hbin .or  (by decide) _ hcode (by simp [evalX64Alu, UInt64.toBitVec_or])
  | and => exact hbin .and (by decide) _ hcode (by simp [evalX64Alu, UInt64.toBitVec_and])
  | xor => exact hbin .xor (by decide) _ hcode (by simp [evalX64Alu, UInt64.toBitVec_xor])
  | mul =>
    have h1 := step_imul64rr prof s (hostReg d) (hostReg r) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [emitAlu64RegX64, imul64rr] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, r, evalAlu64, gprs_get_set_self, hgd, hgr, UInt64.toBitVec_mul]
  | mov =>
    have h1 := step_mov64rr prof s (hostReg d) (hostReg r) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [emitAlu64RegX64, mov64rr] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgr]
  | neg =>
    have h1 := step_neg64 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [emitAlu64RegX64, neg64] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, evalAlu64, gprs_get_set_self, hgd, UInt64.toBitVec_sub]
  | lsh => exact hsh .shl _ hcode (by rw [evalX64Shift, uint64_shl_and63_toBitVec])
  | rsh => exact hsh .shr _ hcode (by rw [evalX64Shift, uint64_shr_and63_toBitVec])
  | arsh => exact hsh .sar _ hcode (by rw [evalX64Shift, arsh64_toBitVec])
  | uhmul =>
    simp only [emitAlu64RegX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov64rr prof s rax (hostReg d) htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
    have h2 := step_mul64 prof s1 (hostReg r) hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [mul64] using hst2)
    have h3 := step_mov64rr prof s2 (hostReg d) rdx hst2.tf_false hcode3
    refine execReach_of_steps (ExecSteps.mono h3 fun s3 hst3 => ?_)
    have htr := StateAt.trans (StateAt.trans hst1 hst2) hst3
    have hlen : (mov64rr rax (hostReg d) ++ (mul64 (hostReg r) ++ mov64rr (hostReg d) rdx)).length = 9 := by
      simp [mov64rr, mul64]
    rw [hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add] at htr
    rw [hst2.gprs_eq, hst1.gprs_eq] at htr
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp only [d, r, evalAlu64, gprs_get_set_self,
                 gprs_get_set_ne _ (hostReg_ne_rax r).symm, hgd, hgr]
      exact (uhmul_toBitVec (vm.getReg dst) (vm.getReg src)).symm
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rdx i).symm,
          gprs_get_set_ne _ (hostReg_ne_rax i).symm,
          gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rdx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | shmul =>
    simp only [emitAlu64RegX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov64rr prof s rax (hostReg d) htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
    have h2 := step_imul64Wide prof s1 (hostReg r) hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [imul64Wide] using hst2)
    have h3 := step_mov64rr prof s2 (hostReg d) rdx hst2.tf_false hcode3
    refine execReach_of_steps (ExecSteps.mono h3 fun s3 hst3 => ?_)
    have htr := StateAt.trans (StateAt.trans hst1 hst2) hst3
    have hlen : (mov64rr rax (hostReg d) ++ (imul64Wide (hostReg r) ++ mov64rr (hostReg d) rdx)).length = 9 := by
      simp [mov64rr, imul64Wide]
    rw [hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add] at htr
    rw [hst2.gprs_eq, hst1.gprs_eq] at htr
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp only [d, r, evalAlu64, gprs_get_set_self,
                 gprs_get_set_ne _ (hostReg_ne_rax r).symm, hgd, hgr]
      exact (shmul_toBitVec (vm.getReg dst) (vm.getReg src)).symm
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rdx i).symm,
          gprs_get_set_ne _ (hostReg_ne_rax i).symm,
          gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rdx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | hor64 =>
    simp only [emitAlu64RegX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov32rr prof s rax (hostReg r) htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1
    have h2 := step_shift64imm prof s1 .shl rax 32 hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [shift64imm] using hst2)
    have h3 := step_alu64rr prof s2 .or (by decide) (hostReg d) rax hst2.tf_false hcode3
    refine execReach_of_steps (ExecSteps.mono h3 fun s3 hst3 => ?_)
    have htr := StateAt.trans (StateAt.trans hst1 hst2) hst3
    have hlen : (mov32rr rax (hostReg r) ++ (shift64imm .shl rax 32 ++ alu64rr .or (hostReg d) rax)).length =
        (mov32rr rax (hostReg r)).length + 4 + 3 := by simp [shift64imm, alu64rr]
    rw [hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add] at htr
    rw [hst2.gprs_eq, hst1.gprs_eq] at htr
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp [d, r, evalAlu64, hor64_toBitVec, zext32_toBitVec, evalX64Alu, evalX64Shift, gprs_get_set_self,
            gprs_get_set_ne _ (hostReg_ne_rax d).symm, hgd, hgr]
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rax i).symm,
          gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rax ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rax ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rax ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15)]

private theorem emitAlu64ImmX64_sound (prof : Profile) (ver : Version) (op : AluOp)
    (dst : Sbpf.Reg) (imm : Int32) (hndiv : !isDivOp op = true) (hdst : dst.toNat < 10)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitAlu64ImmX64 ver op (hostReg ⟨dst.toNat, hdst⟩) imm)) :
    let d : Fin 10 := ⟨dst.toNat, hdst⟩
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitAlu64ImmX64 ver op (hostReg d) imm).length)
      (match evalAlu64 ver op true (vm.getReg dst) (sext32To64 imm) with | some v => vm.setReg dst v | none => vm)) := by
  have htf := hrel.1
  let d : Fin 10 := ⟨dst.toNat, hdst⟩
  have hgd := x64SimRel_read hrel hdst
  have hbin : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (alu64ri32 xop (hostReg d) imm) →
      evalX64Alu xop (vm.getReg dst).toBitVec (imm.toBitVec.signExtend 64) = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (alu64ri32 xop (hostReg d) imm).length) (vm.setReg dst v)) := by
    intro xop hnc v hc hv
    have h1 := step_alu64ri32 prof s xop hnc (hostReg d) imm htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, hv]
  have hsh : ∀ (sop : X64ShiftOp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (shift64imm sop (hostReg d) imm.toUInt32.toUInt8) →
      evalX64Shift sop (vm.getReg dst).toBitVec (imm.toUInt32.toUInt8.toNat % 64) = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (shift64imm sop (hostReg d) imm.toUInt32.toUInt8).length) (vm.setReg dst v)) := by
    intro sop v hc hv
    have h1 := step_shift64imm prof s sop (hostReg d) imm.toUInt32.toUInt8 htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    have hlen : (shift64imm sop (hostReg d) imm.toUInt32.toUInt8).length = 4 := by simp [shift64imm]
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, hv]
  have hcnt : ((sext32To64 imm).toBitVec.setWidth 8).toNat % 64 = imm.toUInt32.toUInt8.toNat % 64 := by
    rw [← uint64_and63_eq_cl_mod64, sext32_and63_eq_u8_mod64]
  cases op with
  | div | mod | sdiv | smod => simp [isDivOp] at hndiv
  | add => exact hbin .add (by decide) _ hcode (by simp [evalX64Alu, sext32To64_toBitVec, UInt64.toBitVec_add])
  | or  => exact hbin .or  (by decide) _ hcode (by simp [evalX64Alu, sext32To64_toBitVec, UInt64.toBitVec_or])
  | and => exact hbin .and (by decide) _ hcode (by simp [evalX64Alu, sext32To64_toBitVec, UInt64.toBitVec_and])
  | xor => exact hbin .xor (by decide) _ hcode (by simp [evalX64Alu, sext32To64_toBitVec, UInt64.toBitVec_xor])
  | sub =>
    cases hswap : ver.swapSubImm with
    | false =>
      simp only [emitAlu64ImmX64, evalAlu64, hswap, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      exact hbin .sub (by decide) _ hcode (by simp [evalX64Alu, sext32To64_toBitVec, UInt64.toBitVec_sub])
    | true =>
      simp only [emitAlu64ImmX64, evalAlu64, hswap, ↓reduceIte] at hcode ⊢
      have h1 := step_neg64 prof s (hostReg d) htf (BytesAt.append_left hcode)
      refine execReach_trans_step h1 fun s1 hst1 => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [neg64] using hst1)
      have h2 := step_alu64ri32 prof s1 .add (by decide) (hostReg d) imm hst1.tf_false hcode2
      refine execReach_of_steps (ExecSteps.mono h2 fun s2 hst2 => ?_)
      have htr := StateAt.trans hst1 hst2
      have hlen : (neg64 (hostReg d) ++ alu64ri32 .add (hostReg d) imm).length =
          3 + (alu64ri32 .add (hostReg d) imm).length := by simp [neg64]; omega
      rw [hst1.rip_eq, hst1.gprs_eq, addr_add_add, gprs_get_set_self, gprs_set_set_self] at htr
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      have halg : (0 - (vm.getReg dst).toBitVec) + imm.toBitVec.signExtend 64 =
          imm.toBitVec.signExtend 64 - (vm.getReg dst).toBitVec := by
        rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
      rw [gprs_get_set_self, evalX64Alu, hgd, UInt64.toBitVec_sub, sext32To64_toBitVec, halg]
  | mul =>
    simp only [emitAlu64ImmX64] at hcode ⊢
    have h1 := step_mov64ri32 prof s rax imm htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64ri32, le32i, le32] using hst1)
    have h2 := step_imul64rr prof s1 (hostReg d) rax hst1.tf_false hcode2
    refine execReach_of_steps (ExecSteps.mono h2 fun s2 hst2 => ?_)
    have htr := StateAt.trans hst1 hst2
    have hlen : (mov64ri32 rax imm ++ imul64rr (hostReg d) rax).length = 7 + 4 := by
      simp [mov64ri32, imul64rr, le32i, le32]
    rw [hst1.rip_eq, hst1.gprs_eq, addr_add_add] at htr
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp [d, evalAlu64, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax d).symm,
            hgd, sext32To64_toBitVec, UInt64.toBitVec_mul]
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | mov =>
    have h1 := step_mov64ri32 prof s (hostReg d) imm htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [emitAlu64ImmX64, mov64ri32, le32i, le32] using hst)
      ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, evalAlu64, gprs_get_set_self, sext32To64_toBitVec]
  | neg =>
    have h1 := step_neg64 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [emitAlu64ImmX64, neg64] using hst)
      ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, evalAlu64, gprs_get_set_self, hgd, UInt64.toBitVec_sub]
  | lsh => exact hsh .shl _ hcode (by rw [evalX64Shift, ← hcnt, uint64_shl_and63_toBitVec])
  | rsh => exact hsh .shr _ hcode (by rw [evalX64Shift, ← hcnt, uint64_shr_and63_toBitVec])
  | arsh => exact hsh .sar _ hcode (by rw [evalX64Shift, ← hcnt, arsh64_toBitVec])
  | uhmul =>
    simp only [emitAlu64ImmX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov64rr prof s rax (hostReg d) htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
    have h2 := step_mov32ri prof s1 rcx imm.toUInt32 hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 hst2
    have h3 := step_mul64 prof s2 rcx hst2.tf_false (BytesAt.append_left hcode3)
    refine execReach_trans_step h3 fun s3 hst3 => ?_
    have hcode4 := bytesAt_tail_of_stateAt hcode3 (by simpa [mul64] using hst3)
    have h4 := step_mov64rr prof s3 (hostReg d) rdx hst3.tf_false hcode4
    refine execReach_of_steps (ExecSteps.mono h4 fun s4 hst4 => ?_)
    have htr := StateAt.trans (StateAt.trans (StateAt.trans hst1 hst2) hst3) hst4
    have hlen : (mov64rr rax (hostReg d) ++ (mov32ri rcx imm.toUInt32 ++ (mul64 rcx ++ mov64rr (hostReg d) rdx))).length =
        3 + (mov32ri rcx imm.toUInt32).length + 3 + 3 := by simp [mov64rr, mul64]; omega
    rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add] at htr
    rw [hst3.gprs_eq, hst2.gprs_eq, hst1.gprs_eq] at htr
    have hz : (zext32 (sext32To64 imm)).toBitVec = imm.toUInt32.toBitVec.setWidth 64 := by
      rw [zext32_toBitVec, sext32To64_toBitVec]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp only [d, evalAlu64, gprs_get_set_self,
                 gprs_get_set_ne _ (by decide : rcx ≠ rax), hgd]
      rw [← hz]
      exact (uhmul_toBitVec (vm.getReg dst) (zext32 (sext32To64 imm))).symm
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
          gprs_get_set_ne _ (hostReg_ne_rcx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rcx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rcx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rdx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rcx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | shmul =>
    simp only [emitAlu64ImmX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov64rr prof s rax (hostReg d) htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
    have h2 := step_mov64ri32 prof s1 rcx imm hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [mov64ri32, le32i, le32] using hst2)
    have h3 := step_imul64Wide prof s2 rcx hst2.tf_false (BytesAt.append_left hcode3)
    refine execReach_trans_step h3 fun s3 hst3 => ?_
    have hcode4 := bytesAt_tail_of_stateAt hcode3 (by simpa [imul64Wide] using hst3)
    have h4 := step_mov64rr prof s3 (hostReg d) rdx hst3.tf_false hcode4
    refine execReach_of_steps (ExecSteps.mono h4 fun s4 hst4 => ?_)
    have htr := StateAt.trans (StateAt.trans (StateAt.trans hst1 hst2) hst3) hst4
    have hlen : (mov64rr rax (hostReg d) ++ (mov64ri32 rcx imm ++ (imul64Wide rcx ++ mov64rr (hostReg d) rdx))).length = 16 := by
      simp [mov64rr, mov64ri32, imul64Wide, le32i, le32]
    rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add] at htr
    rw [hst3.gprs_eq, hst2.gprs_eq, hst1.gprs_eq] at htr
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp only [d, evalAlu64, gprs_get_set_self,
                 gprs_get_set_ne _ (by decide : rcx ≠ rax), hgd]
      rw [← sext32To64_toBitVec]
      exact (shmul_toBitVec (vm.getReg dst) (sext32To64 imm)).symm
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
          gprs_get_set_ne _ (hostReg_ne_rcx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rcx ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rcx ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rdx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rcx ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | hor64 =>
    simp only [emitAlu64ImmX64, List.append_assoc] at hcode ⊢
    have h1 := step_mov32ri prof s rax imm.toUInt32 htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1
    have h2 := step_shift64imm prof s1 .shl rax 32 hst1.tf_false (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [shift64imm] using hst2)
    have h3 := step_alu64rr prof s2 .or (by decide) (hostReg d) rax hst2.tf_false hcode3
    refine execReach_of_steps (ExecSteps.mono h3 fun s3 hst3 => ?_)
    have htr := StateAt.trans (StateAt.trans hst1 hst2) hst3
    have hlen : (mov32ri rax imm.toUInt32 ++ (shift64imm .shl rax 32 ++ alu64rr .or (hostReg d) rax)).length =
        (mov32ri rax imm.toUInt32).length + 4 + 3 := by simp [shift64imm, alu64rr]
    rw [hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add] at htr
    rw [hst2.gprs_eq, hst1.gprs_eq] at htr
    have hlow : (sext32To64 imm).toBitVec.setWidth 32 = imm.toUInt32.toBitVec := by
      rw [sext32To64_toBitVec]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact htr) ?_ ?_ ?_ ?_ ?_
    · simp [d, evalAlu64, hor64_toBitVec, zext32_toBitVec, hlow, evalX64Alu, evalX64Shift, gprs_get_set_self,
            gprs_get_set_ne _ (hostReg_ne_rax d).symm, hgd]
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rax i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rax ≠ rdi),
          gprs_get_set_ne _ (by decide : rax ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rax ≠ rsp),
          gprs_get_set_ne _ (by decide : rax ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rax ≠ r15),
          gprs_get_set_ne _ (by decide : rax ≠ r15)]

private theorem emitAlu32RegX64_sound (prof : Profile) (ver : Version) (op : AluOp)
    (dst src : Sbpf.Reg) (hndiv : !isDivOp op = true)
    (hnu : (op != .uhmul) = true) (hns : (op != .shmul) = true) (hnh : (op != .hor64) = true)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 10)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitAlu32RegX64 ver op (hostReg ⟨dst.toNat, hdst⟩) (hostReg ⟨src.toNat, hsrc⟩))) :
    let d : Fin 10 := ⟨dst.toNat, hdst⟩
    let r : Fin 10 := ⟨src.toNat, hsrc⟩
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitAlu32RegX64 ver op (hostReg d) (hostReg r)).length)
      (match evalAlu32 ver op false (vm.getReg dst) (vm.getReg src) with | some v => vm.setReg dst v | none => vm)) := by
  have htf := hrel.1
  let d : Fin 10 := ⟨dst.toNat, hdst⟩
  let r : Fin 10 := ⟨src.toNat, hsrc⟩
  have hgd := x64SimRel_read hrel hdst
  have hgr := x64SimRel_read hrel hsrc
  have haddsub : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (r32 : UInt32),
      BytesAt prof.feat s s.cpu.rip
        (alu32rr xop (hostReg d) (hostReg r) ++ if ver.explicitSignExt then [] else movsxd (hostReg d) (hostReg d)) →
      evalX64Alu xop ((s.cpu.gpr.get (hostReg d)).setWidth 32) ((s.cpu.gpr.get (hostReg r)).setWidth 32) = r32.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add
        (alu32rr xop (hostReg d) (hostReg r) ++ if ver.explicitSignExt then [] else movsxd (hostReg d) (hostReg d)).length)
        (vm.setReg dst (if ver.explicitSignExt then r32.toUInt64 else sext32To64 (Int32.ofUInt32 r32)))) := by
    intro xop hnc r32 hc hv
    have h1 := step_alu32rr prof s xop hnc (hostReg d) (hostReg r) htf (BytesAt.append_left hc)
    rw [hv] at h1
    have hr := exec_opt_movsxd ver.explicitSignExt d _ s.cpu.gpr _ h1 hc
    refine ExecReach.mono hr fun s' hst => ?_
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self]
  have hbit : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (r32 : UInt32),
      BytesAt prof.feat s s.cpu.rip (alu32rr xop (hostReg d) (hostReg r)) →
      evalX64Alu xop (vm.getReg dst).toUInt32.toBitVec (vm.getReg src).toUInt32.toBitVec = r32.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (alu32rr xop (hostReg d) (hostReg r)).length) (vm.setReg dst r32.toUInt64)) := by
    intro xop hnc r32 hc hv
    have h1 := step_alu32rr prof s xop hnc (hostReg d) (hostReg r) htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, hgr, ← uint64_toUInt32_toBitVec, ← uint64_toUInt32_toBitVec, hv, uint32_toUInt64_toBitVec]
  have hsh : ∀ (sop : X64ShiftOp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (mov64rr rcx (hostReg r) ++ shift32cl sop (hostReg d)) →
      (evalX64Shift sop ((vm.getReg dst).toBitVec.setWidth 32) (((vm.getReg src).toBitVec.setWidth 8).toNat % 32)).setWidth 64 = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (mov64rr rcx (hostReg r) ++ shift32cl sop (hostReg d)).length) (vm.setReg dst v)) := by
    intro sop v hc hv
    have h1 := exec_shift32_reg sop d r htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ ?_ ?_ ?_ ?_
    · rw [gprs_get_set_self, hgd, hgr, hv]
    · intro i hi
      rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
          gprs_get_set_ne _ (hostReg_ne_rcx i).symm]
    · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rcx ≠ rdi)]
    · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rcx ≠ rsp)]
    · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rcx ≠ r15)]
  cases op with
  | div | mod | sdiv | smod => simp [isDivOp] at hndiv
  | uhmul => exact absurd hnu (by decide)
  | shmul => exact absurd hns (by decide)
  | hor64 => exact absurd hnh (by decide)
  | add =>
    exact haddsub .add (by decide) ((vm.getReg dst).toUInt32 + (vm.getReg src).toUInt32) hcode
      (by simp [d, r, evalX64Alu, hgd, hgr, uint64_toUInt32_toBitVec, UInt32.toBitVec_add])
  | sub =>
    exact haddsub .sub (by decide) ((vm.getReg dst).toUInt32 - (vm.getReg src).toUInt32) hcode
      (by simp [d, r, evalX64Alu, hgd, hgr, uint64_toUInt32_toBitVec, UInt32.toBitVec_sub])
  | mul =>
    have h1 := step_imul32rr prof s (hostReg d) (hostReg r) htf (BytesAt.append_left hcode)
    have hres : (s.cpu.gpr.get (hostReg d)).setWidth 32 * (s.cpu.gpr.get (hostReg r)).setWidth 32 =
        ((vm.getReg dst).toUInt32 * (vm.getReg src).toUInt32).toBitVec := by
      simp [d, r, hgd, hgr, uint64_toUInt32_toBitVec, UInt32.toBitVec_mul]
    rw [hres] at h1
    cases hpqr : ver.enablePqr with
    | true =>
      simp only [emitAlu32RegX64, evalAlu32, hpqr, ↓reduceIte, List.append_nil] at hcode ⊢
      refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      rw [gprs_get_set_self, uint32_toUInt64_toBitVec]
    | false =>
      simp only [emitAlu32RegX64, evalAlu32, hpqr, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hr := exec_opt_movsxd ver.explicitSignExt d _ s.cpu.gpr _ h1 hcode
      refine ExecReach.mono hr fun s' hst => ?_
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      simp [d, evalAlu32, hpqr, gprs_get_set_self]
  | or  => exact hbit .or  (by decide) _ hcode (by simp [evalX64Alu, UInt32.toBitVec_or])
  | and => exact hbit .and (by decide) _ hcode (by simp [evalX64Alu, UInt32.toBitVec_and])
  | xor => exact hbit .xor (by decide) _ hcode (by simp [evalX64Alu, UInt32.toBitVec_xor])
  | mov =>
    cases hext : ver.explicitSignExt with
    | true =>
      simp only [emitAlu32RegX64, evalAlu32, hext, ↓reduceIte] at hcode ⊢
      have h1 := step_movsxd prof s (hostReg d) (hostReg r) htf hcode
      refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      have hlen : (movsxd (hostReg d) (hostReg r)).length = 3 := by simp [movsxd]
      refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      simp [d, r, evalAlu32, hext, gprs_get_set_self, hgr, sext32_ofUInt32_toBitVec, uint64_toUInt32_toBitVec]
    | false =>
      simp only [emitAlu32RegX64, evalAlu32, hext, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have h1 := step_mov32rr prof s (hostReg d) (hostReg r) htf hcode
      refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      rw [gprs_get_set_self, hgr, uint32_toUInt64_toBitVec, uint64_toUInt32_toBitVec]
  | neg =>
    have h1 := step_neg32 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, uint64_toUInt32_toBitVec]; rfl
  | lsh => exact hsh .shl _ hcode (by rw [evalX64Shift, uint32_shl_and31_toBitVec])
  | rsh => exact hsh .shr _ hcode (by rw [evalX64Shift, uint32_shr_and31_toBitVec])
  | arsh => exact hsh .sar _ hcode (by rw [evalX64Shift, arsh32_toBitVec])

private theorem emitAlu32ImmX64_sound (prof : Profile) (ver : Version) (op : AluOp)
    (dst : Sbpf.Reg) (imm : Int32) (hndiv : !isDivOp op = true)
    (hnu : (op != .uhmul) = true) (hns : (op != .shmul) = true) (hnh : (op != .hor64) = true)
    (hdst : dst.toNat < 10)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitAlu32ImmX64 ver op (hostReg ⟨dst.toNat, hdst⟩) imm)) :
    let d : Fin 10 := ⟨dst.toNat, hdst⟩
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitAlu32ImmX64 ver op (hostReg d) imm).length)
      (match evalAlu32 ver op true (vm.getReg dst) (sext32To64 imm) with | some v => vm.setReg dst v | none => vm)) := by
  have htf := hrel.1
  let d : Fin 10 := ⟨dst.toNat, hdst⟩
  have hgd := x64SimRel_read hrel hdst
  have himm32 : (sext32To64 imm).toUInt32 = imm.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq
    rw [uint64_toUInt32_toBitVec, sext32To64_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]
  have himmBv : imm.toBitVec = imm.toUInt32.toBitVec := rfl
  have hbit : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (r32 : UInt32),
      BytesAt prof.feat s s.cpu.rip (alu32ri32 xop (hostReg d) imm) →
      evalX64Alu xop (vm.getReg dst).toUInt32.toBitVec imm.toUInt32.toBitVec = r32.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (alu32ri32 xop (hostReg d) imm).length) (vm.setReg dst r32.toUInt64)) := by
    intro xop hnc r32 hc hv
    have h1 := step_alu32ri32 prof s xop hnc (hostReg d) imm htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, ← uint64_toUInt32_toBitVec, himmBv, hv, uint32_toUInt64_toBitVec]
  have hsh : ∀ (sop : X64ShiftOp) (v : UInt64),
      BytesAt prof.feat s s.cpu.rip (shift32imm sop (hostReg d) imm.toUInt32.toUInt8) →
      (evalX64Shift sop ((vm.getReg dst).toBitVec.setWidth 32) (imm.toUInt32.toUInt8.toNat % 32)).setWidth 64 = v.toBitVec →
      ExecReach prof s (X64Post s (s.cpu.rip.add (shift32imm sop (hostReg d) imm.toUInt32.toUInt8).length) (vm.setReg dst v)) := by
    intro sop v hc hv
    have h1 := step_shift32imm prof s sop (hostReg d) imm.toUInt32.toUInt8 htf hc
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, hv]
  have hcnt : ((sext32To64 imm).toBitVec.setWidth 8).toNat % 32 = imm.toUInt32.toUInt8.toNat % 32 := by
    rw [← uint32_and31_eq_cl_mod32, sext32_and31_eq_u8_mod32]
  cases op with
  | div | mod | sdiv | smod => simp [isDivOp] at hndiv
  | uhmul => exact absurd hnu (by decide)
  | shmul => exact absurd hns (by decide)
  | hor64 => exact absurd hnh (by decide)
  | add =>
    have h1 := step_alu32ri32 prof s .add (by decide) (hostReg d) imm htf (BytesAt.append_left hcode)
    have hres : evalX64Alu .add ((s.cpu.gpr.get (hostReg d)).setWidth 32) imm.toBitVec =
        ((vm.getReg dst).toUInt32 + imm.toUInt32).toBitVec := by
      rw [hgd, ← uint64_toUInt32_toBitVec, himmBv, evalX64Alu, UInt32.toBitVec_add]
    rw [hres] at h1
    have hr := exec_opt_movsxd ver.explicitSignExt d _ s.cpu.gpr _ h1 hcode
    refine ExecReach.mono hr fun s' hst => ?_
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, evalAlu32, himm32, gprs_get_set_self]
  | sub =>
    cases hswap : ver.swapSubImm with
    | false =>
      simp only [emitAlu32ImmX64, hswap, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have h1 := step_alu32ri32 prof s .sub (by decide) (hostReg d) imm htf (BytesAt.append_left hcode)
      have hres : evalX64Alu .sub ((s.cpu.gpr.get (hostReg d)).setWidth 32) imm.toBitVec =
          ((vm.getReg dst).toUInt32 - imm.toUInt32).toBitVec := by
        rw [hgd, ← uint64_toUInt32_toBitVec, himmBv, evalX64Alu, UInt32.toBitVec_sub]
      rw [hres] at h1
      have hr := exec_opt_movsxd ver.explicitSignExt d _ s.cpu.gpr _ h1 hcode
      refine ExecReach.mono hr fun s' hst => ?_
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel (by simpa [d] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      simp [d, evalAlu32, hswap, himm32, gprs_get_set_self]
    | true =>
      simp only [emitAlu32ImmX64, hswap, ↓reduceIte] at hcode ⊢
      have h1 : ExecSteps prof 2 s (fun s2 =>
          StateAt s s2 (s.cpu.rip.add (neg32 (hostReg d) ++ alu32ri32 .add (hostReg d) imm).length)
            (s.cpu.gpr.set (hostReg d) ((imm.toUInt32 - (vm.getReg dst).toUInt32).toBitVec.setWidth 64))) := by
        have hc12 := BytesAt.append_left hcode
        have ha := step_neg32 prof s (hostReg d) htf (BytesAt.append_left hc12)
        refine ExecSteps.trans (n1 := 1) (n2 := 1) ha fun s1 hst1 => ?_
        have hc2 := bytesAt_tail_of_stateAt hc12 hst1
        have hb := step_alu32ri32 prof s1 .add (by decide) (hostReg d) imm hst1.tf_false hc2
        refine ExecSteps.mono hb fun s2 hst2 => ?_
        have htr := StateAt.trans hst1 hst2
        have hsw : ((0 - (s.cpu.gpr.get (hostReg d)).setWidth 32).setWidth 64).setWidth 32 =
            0 - (s.cpu.gpr.get (hostReg d)).setWidth 32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
        have halg : (0 - (vm.getReg dst).toBitVec.setWidth 32) + imm.toBitVec =
            (imm.toUInt32 - (vm.getReg dst).toUInt32).toBitVec := by
          rw [UInt32.toBitVec_sub, uint64_toUInt32_toBitVec, ← himmBv,
              show (0 : BitVec 32) = 0#32 from rfl, BitVec.zero_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
        rw [hst1.rip_eq, hst1.gprs_eq, addr_add_add, gprs_get_set_self, gprs_set_set_self,
            evalX64Alu, hsw, hgd, halg] at htr
        simpa [List.length_append] using htr
      have hr := exec_opt_movsxd ver.explicitSignExt d _ s.cpu.gpr _ h1 hcode
      refine ExecReach.mono hr fun s' hst => ?_
      have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
      refine x64Post_of_stateAt hdst _ hrel (by simpa [d] using hst) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
      simp [d, evalAlu32, hswap, himm32, gprs_get_set_self]
  | mul =>
    simp only [emitAlu32ImmX64] at hcode ⊢
    have h12 : ExecSteps prof 2 s (fun s2 =>
        StateAt s s2 (s.cpu.rip.add (mov32ri rax imm.toUInt32 ++ imul32rr (hostReg d) rax).length)
          ((s.cpu.gpr.set rax (imm.toUInt32.toBitVec.setWidth 64)).set (hostReg d)
            (((vm.getReg dst).toUInt32 * imm.toUInt32).toBitVec.setWidth 64))) := by
      have hc12 : BytesAt prof.feat s s.cpu.rip (mov32ri rax imm.toUInt32 ++ imul32rr (hostReg d) rax) :=
        BytesAt.append_left (by simpa [List.append_assoc] using hcode)
      have ha := step_mov32ri prof s rax imm.toUInt32 htf (BytesAt.append_left hc12)
      refine ExecSteps.trans (n1 := 1) (n2 := 1) ha fun s1 hst1 => ?_
      have hc2 := bytesAt_tail_of_stateAt hc12 hst1
      have hb := step_imul32rr prof s1 (hostReg d) rax hst1.tf_false hc2
      refine ExecSteps.mono hb fun s2 hst2 => ?_
      have htr := StateAt.trans hst1 hst2
      have hsw : (imm.toUInt32.toBitVec.setWidth 64).setWidth 32 = imm.toUInt32.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
      rw [hst1.rip_eq, hst1.gprs_eq, addr_add_add, gprs_get_set_self,
          gprs_get_set_ne _ (hostReg_ne_rax d).symm, hsw, hgd, ← uint64_toUInt32_toBitVec,
          ← UInt32.toBitVec_mul] at htr
      simpa [List.length_append] using htr
    cases hpqr : ver.enablePqr with
    | true =>
      simp only [evalAlu32, hpqr, ↓reduceIte, List.append_nil] at hcode ⊢
      refine execReach_of_steps (ExecSteps.mono h12 fun s' hst => ?_)
      refine x64Post_of_stateAt hdst _ hrel hst ?_ ?_ ?_ ?_ ?_
      · rw [gprs_get_set_self, himm32, uint32_toUInt64_toBitVec]
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rax i).symm]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rax ≠ rdi)]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rax ≠ rsp)]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rax ≠ r15)]
    | false =>
      simp only [evalAlu32, hpqr, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hcode' : BytesAt prof.feat s s.cpu.rip
          ((mov32ri rax imm.toUInt32 ++ imul32rr (hostReg d) rax) ++
           if ver.explicitSignExt then [] else movsxd (hostReg d) (hostReg d)) := by
        simpa [List.append_assoc] using hcode
      have hr := exec_opt_movsxd ver.explicitSignExt d _ (s.cpu.gpr.set rax (imm.toUInt32.toBitVec.setWidth 64)) _ h12 hcode'
      refine ExecReach.mono hr fun s' hst => ?_
      refine x64Post_of_stateAt hdst _ hrel hst ?_ ?_ ?_ ?_ ?_
      · simp [d, evalAlu32, hpqr, himm32, gprs_get_set_self]
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rax i).symm]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi d), gprs_get_set_ne _ (by decide : rax ≠ rdi)]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp d), gprs_get_set_ne _ (by decide : rax ≠ rsp)]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 d), gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | or =>
    simpa [emitAlu32ImmX64, evalAlu32, himm32] using
      hbit .or (by decide) ((vm.getReg dst).toUInt32 ||| imm.toUInt32) hcode (by simp [evalX64Alu, UInt32.toBitVec_or])
  | and =>
    simpa [emitAlu32ImmX64, evalAlu32, himm32] using
      hbit .and (by decide) ((vm.getReg dst).toUInt32 &&& imm.toUInt32) hcode (by simp [evalX64Alu, UInt32.toBitVec_and])
  | xor =>
    simpa [emitAlu32ImmX64, evalAlu32, himm32] using
      hbit .xor (by decide) ((vm.getReg dst).toUInt32 ^^^ imm.toUInt32) hcode (by simp [evalX64Alu, UInt32.toBitVec_xor])
  | mov =>
    have h1 := step_mov32ri prof s (hostReg d) imm.toUInt32 htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    simp [d, evalAlu32, himm32, gprs_get_set_self, uint32_toUInt64_toBitVec]
  | neg =>
    have h1 := step_neg32 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, uint64_toUInt32_toBitVec]; rfl
  | lsh => exact hsh .shl _ hcode (by rw [evalX64Shift, ← hcnt, uint32_shl_and31_toBitVec])
  | rsh => exact hsh .shr _ hcode (by rw [evalX64Shift, ← hcnt, uint32_shr_and31_toBitVec])
  | arsh => exact hsh .sar _ hcode (by rw [evalX64Shift, ← hcnt, arsh32_toBitVec])

private theorem emitEndianX64_sound (prof : Profile) (k : EndianKind) (dst : Sbpf.Reg)
    (hdst : dst.toNat < 10) (vm : Sbpf.VmState) (s : ZellicX86.State) (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitEndianX64 k (hostReg ⟨dst.toNat, hdst⟩))) :
    let d : Fin 10 := ⟨dst.toNat, hdst⟩
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitEndianX64 k (hostReg d)).length)
      (vm.setReg dst (evalEndian k (vm.getReg dst)))) := by
  have htf := hrel.1
  let d : Fin 10 := ⟨dst.toNat, hdst⟩
  have hgd := x64SimRel_read hrel hdst
  cases k with
  | le16 =>
    have h1 := step_alu32ri32 prof s .and (by decide) (hostReg d) 0xFFFF htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    have hle16 : ((vm.getReg dst) &&& 0xFFFF).toBitVec =
        ((vm.getReg dst).toBitVec.setWidth 32 &&& (0xFFFF : Int32).toBitVec).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h16 : i < 16
      · have h1 : (0xFFFF : UInt64).toBitVec.getLsbD i = true := by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
          | n + 16 => omega
        have h2 : (0xFFFF : Int32).toBitVec.getLsbD i = true := by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
          | n + 16 => omega
        rw [h1, h2]; simp [show i < 32 by omega]
      · have h1 : (0xFFFF : UInt64).toBitVec.getLsbD i = false := by
          simp [show (0xFFFF : UInt64).toBitVec = BitVec.ofNat 64 0xFFFF from rfl,
                BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt (show 0xFFFF < 2 ^ i by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ i by omega)
                  omega)]
        have h2 : (0xFFFF : Int32).toBitVec.getLsbD i = false := by
          simp [show (0xFFFF : Int32).toBitVec = BitVec.ofNat 32 0xFFFF from rfl,
                BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt (show 0xFFFF < 2 ^ i by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ i by omega)
                  omega)]
        rw [h1, h2]; simp
    rw [gprs_get_set_self, evalX64Alu, hgd]
    exact hle16.symm
  | le32 =>
    have h1 := step_mov32rr prof s (hostReg d) (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd]
    simp [evalEndian, show ((vm.getReg dst) &&& 0xFFFFFFFF) = zext32 (vm.getReg dst) from rfl, zext32_toBitVec]
  | le64 =>
    refine execReach_of_steps (ExecSteps.zero ?_)
    have heq : vm.setReg dst (vm.getReg dst) = vm := by
      have hsz : 11 ≤ vm.regs.size := hrel.2.1
      cases vm with | mk regs pc cu frames mem =>
      dsimp only at hsz
      simp only [Sbpf.VmState.setReg, Sbpf.VmState.getReg, VmState.mk.injEq, and_true, true_and]
      have hlt : dst.toNat < regs.size := by omega
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, Array.getElem!_eq_getD, Array.getD, hlt, dite_true]
      apply Array.ext (by simp)
      intro i hi1 hi2
      simp only [Array.getElem_set]
      split <;> rename_i heq
      · subst heq; rfl
      · rfl
    refine ⟨rfl, rfl, by simp [emitEndianX64, addr_add_zero], rfl, rfl, rfl, ?_⟩
    simpa [evalEndian, heq] using hrel
  | be16 =>
    simp only [emitEndianX64] at hcode ⊢
    have h1 := step_alu32ri32 prof s .and (by decide) (hostReg d) 0xFFFF htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1
    have h2 := step_ror16_8 prof s1 (hostReg d) hst1.tf_false hcode2
    refine execReach_of_steps (ExecSteps.mono h2 fun s2 hst2 => ?_)
    have htr := StateAt.trans hst1 hst2
    rw [hst1.rip_eq, hst1.gprs_eq, addr_add_add, gprs_get_set_self, gprs_set_set_self] at htr
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel (by simpa [List.length_append, ror16imm] using htr) ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, evalX64Alu, hgd]
    exact (bswap16_toBitVec (vm.getReg dst)).symm
  | be32 =>
    have h1 := step_bswap32 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst _ hrel hst ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd]
    exact (bswap32_toBitVec (vm.getReg dst)).symm
  | be64 =>
    have h1 := step_bswap64 prof s (hostReg d) htf hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    have hlen : (emitEndianX64 .be64 (hostReg d)).length = 3 := by simp [emitEndianX64, X64Encoder.bswap64]
    refine x64Post_of_stateAt hdst _ hrel (by rw [hlen]; exact hst)
      ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self, hgd]
    exact (bswap64_toBitVec (vm.getReg dst)).symm

/-- **Universal Theorem 1 (`emitAluX64_zellic_sound`):**
    For EVERY sBPF version `ver ∈ {v0..v3}`, EVERY total ALU / `LDDW` / `endian` instruction `insn`,
    EVERY VM state `vm`, EVERY `ZellicX86` state `s` matching `X64SimRel vm s` with `emitAluInsnX64 ver insn`
    mapped at `s.cpu.rip`, and EVERY nondeterministic undefined-flag oracle (`QuietOracle`):
    `ZellicX86.run` steps cleanly to `rip + code.length` with ZERO faults/traps and exact `X64SimRel`
    agreement with `execTotalAluInsn ver vm insn`! -/
theorem emitAluX64_zellic_sound (prof : Profile) (ver : Version) (insn : Insn)
    (htot : isTotalAluInsn insn = true) (vm : Sbpf.VmState) (s : ZellicX86.State)
    (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (emitAluInsnX64 ver insn)) :
    ExecReach prof s (X64Post s (s.cpu.rip.add (emitAluInsnX64 ver insn).length)
      (execTotalAluInsn ver vm insn)) := by
  cases insn with
  | alu64Reg op dst src =>
    simp only [isTotalAluInsn, Bool.and_eq_true, decide_eq_true_eq] at htot
    obtain ⟨⟨hndiv, hdst⟩, hsrc⟩ := htot
    have hdst' : dst.toNat < 10 := hdst
    have hsrc' : src.toNat < 10 := hsrc
    have hd : hostRegOf dst = hostReg ⟨dst.toNat, hdst'⟩ := by simp [hostRegOf, hdst']
    have hr : hostRegOf src = hostReg ⟨src.toNat, hsrc'⟩ := by simp [hostRegOf, hsrc']
    simp only [emitAluInsnX64, execTotalAluInsn, hd, hr] at hcode ⊢
    exact emitAlu64RegX64_sound prof ver op dst src hndiv hdst' hsrc' vm s hrel hcode
  | alu64Imm op dst imm =>
    simp only [isTotalAluInsn, Bool.and_eq_true, decide_eq_true_eq] at htot
    obtain ⟨hndiv, hdst⟩ := htot
    have hdst' : dst.toNat < 10 := hdst
    have hd : hostRegOf dst = hostReg ⟨dst.toNat, hdst'⟩ := by simp [hostRegOf, hdst']
    simp only [emitAluInsnX64, execTotalAluInsn, hd] at hcode ⊢
    exact emitAlu64ImmX64_sound prof ver op dst imm hndiv hdst' vm s hrel hcode
  | alu32Reg op dst src =>
    simp only [isTotalAluInsn, Bool.and_eq_true, decide_eq_true_eq] at htot
    obtain ⟨⟨⟨⟨⟨hndiv, hnu⟩, hns⟩, hnh⟩, hdst⟩, hsrc⟩ := htot
    have hdst' : dst.toNat < 10 := hdst
    have hsrc' : src.toNat < 10 := hsrc
    have hd : hostRegOf dst = hostReg ⟨dst.toNat, hdst'⟩ := by simp [hostRegOf, hdst']
    have hr : hostRegOf src = hostReg ⟨src.toNat, hsrc'⟩ := by simp [hostRegOf, hsrc']
    simp only [emitAluInsnX64, execTotalAluInsn, hd, hr] at hcode ⊢
    exact emitAlu32RegX64_sound prof ver op dst src hndiv hnu hns hnh hdst' hsrc' vm s hrel hcode
  | alu32Imm op dst imm =>
    simp only [isTotalAluInsn, Bool.and_eq_true, decide_eq_true_eq] at htot
    obtain ⟨⟨⟨⟨hndiv, hnu⟩, hns⟩, hnh⟩, hdst⟩ := htot
    have hdst' : dst.toNat < 10 := hdst
    have hd : hostRegOf dst = hostReg ⟨dst.toNat, hdst'⟩ := by simp [hostRegOf, hdst']
    simp only [emitAluInsnX64, execTotalAluInsn, hd] at hcode ⊢
    exact emitAlu32ImmX64_sound prof ver op dst imm hndiv hnu hns hnh hdst' vm s hrel hcode
  | endian k dst =>
    simp only [isTotalAluInsn, decide_eq_true_eq] at htot
    have hdst' : dst.toNat < 10 := htot
    have hd : hostRegOf dst = hostReg ⟨dst.toNat, hdst'⟩ := by simp [hostRegOf, hdst']
    simp only [emitAluInsnX64, execTotalAluInsn, hd] at hcode ⊢
    exact emitEndianX64_sound prof k dst hdst' vm s hrel hcode
  | lddw dst imm =>
    simp only [isTotalAluInsn, decide_eq_true_eq] at htot
    have hdst' : dst.toNat < 10 := htot
    let d : Fin 10 := ⟨dst.toNat, hdst'⟩
    have hdOf : hostRegOf dst = hostReg d := by simp [hostRegOf, hdst', d]
    simp only [emitAluInsnX64, execTotalAluInsn, hdOf] at hcode ⊢
    have h1 := step_mov64ri prof s (hostReg d) imm hrel.1 hcode
    refine execReach_of_steps (ExecSteps.mono h1 fun s' hst => ?_)
    have hfr := gpr_set_preserves_other s.cpu.gpr (dst := d)
    refine x64Post_of_stateAt hdst' _ hrel (by simpa [emitLddwX64, mov64ri, le64] using hst)
      ?_ (hfr _).1 (hfr _).2.1 (hfr _).2.2.1 (hfr _).2.2.2
    rw [gprs_get_set_self]
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | callImm _ | callSyscall _ | callReg _ | exit =>
    simp [isTotalAluInsn] at htot

/-- **Universal Theorem 2 (`emitGuardedDiv64Core_zellic_sound`):**
    Proves `#DE`-free guarded 64-bit `DIV`/`IDIV` forward simulation directly over `ZellicX86.run`:
    - When `divisor == 0` OR (`isSigned` and `dividend == INT64_MIN ∧ divisor == -1`), hardware `#DE`
      NEVER fires and execution jumps cleanly to `faultRip := rip + len + sext(faultOff)` with all
      guest registers, `rdi`, `rsp`, and `r15` completely unmodified!
    - Otherwise hardware `DIV`/`IDIV` NEVER raises `#DE`, advances cleanly to `rip + len`, and
      writes the exact sBPF unsigned/signed quotient or remainder into `hostReg d` across ALL
      6 Intel/AMD undefined flag bits! -/
theorem emitGuardedDiv64Core_zellic_sound (prof : Profile) (isMod isSigned : Bool)
    (dst : Sbpf.Reg) (hdst : dst.toNat < 10) (faultOff : Int32)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (divisor : UInt64)
    (hrel : X64SimRel vm s)
    (hdiv : s.cpu.gpr.get rcx = divisor.toBitVec)
    (hnoOvf : faultOff.toInt + 36 < 2 ^ 31)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (emitGuardedDiv64Core isMod isSigned (hostReg ⟨dst.toNat, hdst⟩) faultOff))
    (hcanFault : Addr.canonical prof.feat.la57
      ((s.cpu.rip.add (emitGuardedDiv64Core isMod isSigned (hostReg ⟨dst.toNat, hdst⟩) faultOff).length) +
        faultOff.toBitVec.signExtend 64) = true) :
    let d := hostReg ⟨dst.toNat, hdst⟩
    let code := emitGuardedDiv64Core isMod isSigned d faultOff
    let faultRip := (s.cpu.rip.add code.length) + faultOff.toBitVec.signExtend 64
    let res : Option UInt64 :=
      if !isSigned then
        if divisor == 0 then none
        else some (if isMod then vm.getReg dst % divisor else vm.getReg dst / divisor)
      else
        if isMod then smod64Checked (vm.getReg dst) divisor else sdiv64Checked (vm.getReg dst) divisor
    ExecReach prof s fun s' =>
      match res with
      | none   => X64Post s faultRip vm s'
      | some v => X64Post s (s.cpu.rip.add code.length) (vm.setReg dst v) s' := by
  let df : Fin 10 := ⟨dst.toNat, hdst⟩
  let d := hostReg df
  have hgd := x64SimRel_read hrel hdst
  have htf := hrel.1
  cases isSigned with
  | false =>
    have hlen : (emitGuardedDiv64Core isMod false d faultOff).length = 20 :=
      emitGuardedDiv64Core_length isMod false d faultOff
    rw [hlen] at hcanFault
    dsimp only
    rw [show (emitGuardedDiv64Core isMod false (hostReg ⟨dst.toNat, hdst⟩) faultOff).length = 20 from hlen]
    have hcan1 : Addr.canonical prof.feat.la57
        ((s.cpu.rip.add 3 |>.add 6) + (faultOff + 11).toBitVec.signExtend 64) = true := by
      rw [addr_add_add, addr_add_signExtend_add _ _ 11 faultOff 11 (by decide) (by omega)]
      simpa using hcanFault
    simp only [emitGuardedDiv64Core, Bool.not_false, ↓reduceIte, List.append_assoc] at hcode
    simp only [Bool.not_false, ↓reduceIte]
    -- Step 1: `test64rr rcx rcx`
    have h1 := step_test64rr prof s rcx rcx htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    obtain ⟨hst1_at, af1, hf1⟩ := hst1
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [test64rr] using hst1_at)
    -- Step 2: `jccRel32 .e (faultOff + 11)`
    have hcond1 : { s1.cpu.rflags with rf := false }.cond X64Cond.e.code = (divisor == 0) := by
      have hrf : { s1.cpu.rflags with rf := false } =
          { s.cpu.rflags with rf := false }.arith (divisor.toBitVec &&& divisor.toBitVec) false false af1 := by
        rw [hf1, hdiv]; simp [Rflags.arith]
      rw [hrf, X64Cond.code, rflags_cond_e_test, BitVec.and_self]
      cases h0 : (divisor == 0)
      · have hne : divisor.toBitVec ≠ 0#64 := fun heq => by
          have : divisor = 0 := UInt64.eq_of_toBitVec_eq heq
          simp [this] at h0
        exact beq_eq_false_iff_ne.mpr hne
      · have heq : divisor = 0 := eq_of_beq h0
        subst heq; rfl
    have h2 := step_jccRel32 prof s1 .e (faultOff + 11) hst1_at.tf_false
      (fun _ => by rw [hst1_at.rip_eq]; exact hcan1) (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    cases h0 : (divisor == 0) with
    | true =>
      have htr := StateAt.trans hst1_at hst2
      simp only [hcond1, h0, ↓reduceIte, hst1_at.rip_eq, hst1_at.gprs_eq, addr_add_add,
          addr_add_signExtend_add _ _ 11 faultOff 11 (by decide) (by omega)] at htr
      refine execReach_of_steps (ExecSteps.zero ?_)
      simp only [h0, ↓reduceIte]
      exact x64Post_of_stateAt_unchanged hrel htr (fun _ => rfl) rfl rfl rfl
    | false =>
      have hne0 : divisor.toBitVec ≠ 0#64 := fun heq => by
        have : divisor = 0 := UInt64.eq_of_toBitVec_eq heq
        simp [this] at h0
      simp only [hcond1, h0, Bool.false_eq_true, ↓reduceIte] at hst2
      have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [jccRel32, le32i, le32] using hst2)
      -- Step 3: `mov64rr rax d`
      have h3 := step_mov64rr prof s2 rax d hst2.tf_false (BytesAt.append_left hcode3)
      refine execReach_trans_step h3 fun s3 hst3 => ?_
      have hcode4 := bytesAt_tail_of_stateAt hcode3 (by simpa [mov64rr] using hst3)
      -- Step 4: `alu32rr .xor rdx rdx`
      have h4 := step_alu32rr prof s3 .xor (by decide) rdx rdx hst3.tf_false (BytesAt.append_left hcode4)
      refine execReach_trans_step h4 fun s4 hst4 => ?_
      have hcode5 := bytesAt_tail_of_stateAt hcode4 hst4
      -- Step 5: `#DE`-free `div64 rcx`!
      have hrdx4 : s4.cpu.gpr.get rdx = 0 := by
        rw [hst4.gprs_eq, gprs_get_set_self, evalX64Alu, BitVec.xor_self]; rfl
      have hrcx4 : s4.cpu.gpr.get rcx ≠ 0 := by
        rw [hst4.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rcx), hst3.gprs_eq,
            gprs_get_set_ne _ (by decide : rax ≠ rcx), hst2.gprs_eq, hst1_at.gprs_eq, hdiv]
        exact hne0
      have h5 := step_div64 prof s4 rcx hst4.tf_false hrdx4 hrcx4 (BytesAt.append_left hcode5)
      refine execReach_trans_step h5 fun s5 hst5 => ?_
      have hcode6 := bytesAt_tail_of_stateAt hcode5 (by simpa [div64] using hst5)
      -- Step 6: `mov64rr d (if isMod then rdx else rax)`
      have h6 := step_mov64rr prof s5 d (if isMod then rdx else rax) hst5.tf_false hcode6
      refine execReach_of_steps (ExecSteps.mono h6 fun s6 hst6 => ?_)
      have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3) hst4) hst5) hst6
      have hlen2 : (alu32rr .xor rdx rdx).length = 2 := by decide
      rw [hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1_at.rip_eq, hlen2,
          addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add] at htr
      rw [hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      refine x64Post_of_stateAt hdst _ hrel htr ?_ ?_ ?_ ?_ ?_
      · cases isMod with
        | false =>
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx, hdiv, hgd]
          apply BitVec.eq_of_toNat_eq
          simp only [UInt64.toNat_div, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst).toBitVec.isLt)
        | true =>
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx, hdiv, hgd]
          apply BitVec.eq_of_toNat_eq
          simp only [UInt64.toNat_mod, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (vm.getReg dst).toBitVec.isLt)
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi df), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi)]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp df), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp)]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 df), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | true =>
    have hlen : (emitGuardedDiv64Core isMod true d faultOff).length = 45 :=
      emitGuardedDiv64Core_length isMod true d faultOff
    rw [hlen] at hcanFault
    dsimp only
    rw [show (emitGuardedDiv64Core isMod true (hostReg ⟨dst.toNat, hdst⟩) faultOff).length = 45 from hlen]
    have hcan36 : Addr.canonical prof.feat.la57
        ((s.cpu.rip.add 3 |>.add 6) + (faultOff + 36).toBitVec.signExtend 64) = true := by
      rw [addr_add_add, addr_add_signExtend_add _ _ 36 faultOff 36 (by decide) hnoOvf]
      simpa using hcanFault
    have hcanSkip : Addr.canonical prof.feat.la57 (s.cpu.rip.add 34) = true :=
      BytesAt.canonical_at hcode (by rw [hlen]; omega)
    -- Helper: run the shared tail `mov64rr rax d ++ cqo ++ idiv64 rcx ++ mov64rr d resReg` (11 bytes)
    have htail : ∀ (sx : ZellicX86.State) (gx : Gprs),
        StateAt s sx (s.cpu.rip.add 34) gx →
        (∀ i : Fin 10, gx.get (hostReg i) = s.cpu.gpr.get (hostReg i)) →
        gx.get rcx = divisor.toBitVec →
        gx.get rdi = s.cpu.gpr.get rdi →
        gx.get rsp = s.cpu.gpr.get rsp →
        gx.get r15 = s.cpu.gpr.get r15 →
        divisor ≠ 0 →
        ¬ (vm.getReg dst = 0x8000000000000000 ∧ divisor = 0xFFFFFFFFFFFFFFFF) →
        BytesAt prof.feat sx sx.cpu.rip
          (mov64rr rax d ++ cqo ++ idiv64 rcx ++ mov64rr d (if isMod then rdx else rax)) →
        ExecReach prof sx (fun s' =>
          let sa := (Int64.ofUInt64 (vm.getReg dst)).toInt
          let sb := (Int64.ofUInt64 divisor).toInt
          let v := Int64.toUInt64 (Int64.ofInt (if isMod then Int.tmod sa sb else Int.tdiv sa sb))
          X64Post s (s.cpu.rip.add 45) (vm.setReg dst v) s') := by
      intro sx gx hstx hguestx hrcxx hrdix hrspx hr15x hne0 hnoMin hcTail
      simp only [List.append_assoc] at hcTail
      have ha := step_mov64rr prof sx rax d hstx.tf_false (BytesAt.append_left hcTail)
      refine execReach_trans_step ha fun sA hstA => ?_
      have hcB := bytesAt_tail_of_stateAt hcTail (by simpa [mov64rr] using hstA)
      have hb := step_cqo prof sA hstA.tf_false (BytesAt.append_left hcB)
      refine execReach_trans_step hb fun sB hstB => ?_
      have hcC := bytesAt_tail_of_stateAt hcB (by simpa [cqo] using hstB)
      have hraxB : sB.cpu.gpr.get rax = (vm.getReg dst).toBitVec := by
        rw [hstB.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rax), hstA.gprs_eq,
            gprs_get_set_self, hstx.gprs_eq, hguestx df, hgd]
      have hrdxB : sB.cpu.gpr.get rdx =
          if (sB.cpu.gpr.get rax).msb then BitVec.allOnes 64 else 0 := by
        rw [hraxB, hstB.gprs_eq, gprs_get_set_self, hstA.gprs_eq, gprs_get_set_self, hstx.gprs_eq, hguestx df, hgd]
      have hrcxB : sB.cpu.gpr.get rcx = divisor.toBitVec := by
        rw [hstB.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rcx), hstA.gprs_eq,
            gprs_get_set_ne _ (by decide : rax ≠ rcx), hstx.gprs_eq, hrcxx]
      have hsrcB : sB.cpu.gpr.get rcx ≠ 0 := by
        rw [hrcxB]; intro heq; exact hne0 (UInt64.eq_of_toBitVec_eq heq)
      have hnoOvfB : ¬ (sB.cpu.gpr.get rax = BitVec.ofNat 64 (2 ^ 63) ∧ sB.cpu.gpr.get rcx = BitVec.allOnes 64) := by
        rw [hraxB, hrcxB]
        rintro ⟨h1, h2⟩
        exact hnoMin ⟨UInt64.eq_of_toBitVec_eq (by simpa using h1),
                      UInt64.eq_of_toBitVec_eq (by simpa using h2)⟩
      have hc := step_idiv64 prof sB rcx hstB.tf_false hrdxB hsrcB hnoOvfB (BytesAt.append_left hcC)
      refine execReach_trans_step hc fun sC hstC => ?_
      have hcD := bytesAt_tail_of_stateAt hcC (by simpa [idiv64] using hstC)
      have hd_step := step_mov64rr prof sC d (if isMod then rdx else rax) hstC.tf_false hcD
      refine execReach_of_steps (ExecSteps.mono hd_step fun sD hstD => ?_)
      have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hstx hstA) hstB) hstC) hstD
      rw [hstC.rip_eq, hstB.rip_eq, hstA.rip_eq, hstx.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add] at htr
      rw [hstC.gprs_eq, hstB.gprs_eq, hstA.gprs_eq, hstx.gprs_eq] at htr
      refine x64Post_of_stateAt hdst _ hrel htr ?_ ?_ ?_ ?_ ?_
      · cases isMod <;> (
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx, hguestx df, hgd, hrcxx]
          rfl)
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            hguestx i]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi df), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), hrdix]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp df), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), hrspx]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 df), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), hr15x]
    have hcodeOrig := hcode
    simp only [emitGuardedDiv64Core, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hcode
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Step 1: `test64rr rcx rcx`
    have h1 := step_test64rr prof s rcx rcx htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 ⟨hst1_at, af1, hf1⟩ => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [test64rr] using hst1_at)
    have hcond1 : { s1.cpu.rflags with rf := false }.cond X64Cond.e.code = (divisor == 0) := by
      have hrf : { s1.cpu.rflags with rf := false } =
          { s.cpu.rflags with rf := false }.arith (divisor.toBitVec &&& divisor.toBitVec) false false af1 := by
        rw [hf1, hdiv]; simp [Rflags.arith]
      rw [hrf, X64Cond.code, rflags_cond_e_test, BitVec.and_self]
      cases h0 : (divisor == 0)
      · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at h0)
      · rw [eq_of_beq h0]; rfl
    -- Step 2: `jccRel32 .e (faultOff + 36)`
    have h2 := step_jccRel32 prof s1 .e (faultOff + 36) hst1_at.tf_false
      (fun _ => by rw [hst1_at.rip_eq]; exact hcan36) (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    cases h0 : (divisor == 0) with
    | true =>
      have hdiv0 : divisor = 0 := eq_of_beq h0
      have htr := StateAt.trans hst1_at hst2
      simp only [hcond1, h0, ↓reduceIte, hst1_at.rip_eq, hst1_at.gprs_eq, addr_add_add,
          addr_add_signExtend_add _ _ 36 faultOff 36 (by decide) hnoOvf] at htr
      refine execReach_of_steps (ExecSteps.zero ?_)
      have hresNone : (if isMod then smod64Checked (vm.getReg dst) divisor else sdiv64Checked (vm.getReg dst) divisor) = none := by
        subst hdiv0; cases isMod <;> (simp [smod64Checked, sdiv64Checked]; decide)
      rw [hresNone]
      exact x64Post_of_stateAt_unchanged hrel htr (fun _ => rfl) rfl rfl rfl
    | false =>
      have hne0 : divisor ≠ 0 := fun heq => by simp [heq] at h0
      have hsb0 : ((Int64.ofUInt64 divisor).toInt == 0) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro hz
        change divisor.toBitVec.toInt = 0 at hz
        exact hne0 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq hz))
      simp only [hcond1, h0, Bool.false_eq_true, ↓reduceIte] at hst2
      have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [jccRel32, le32i, le32] using hst2)
      -- Step 3: `alu64ri32 .cmp rcx (-1)`
      have h3 := step_cmp64ri32 prof s2 rcx (-1) hst2.tf_false (BytesAt.append_left hcode3)
      refine execReach_trans_step h3 fun s3 ⟨hst3_at, hf3⟩ => ?_
      have hlen3 : (alu64ri32 .cmp rcx (-1)).length = 4 := by decide
      have hcode4 := bytesAt_tail_of_stateAt hcode3 hst3_at
      have hcond3 : { s3.cpu.rflags with rf := false }.cond X64Cond.ne.code = (divisor != 0xFFFFFFFFFFFFFFFF) := by
        have hrf : { s3.cpu.rflags with rf := false } =
            let x := divisor.toBitVec
            let y := (-1 : Int32).toBitVec.signExtend 64
            { s2.cpu.rflags with rf := false }.arith (x - y)
              (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
          rw [hf3, hst2.gprs_eq, hst1_at.gprs_eq, hdiv]; simp [Rflags.arith]
        rw [hrf, X64Cond.code, rflags_cond_ne_sub]
        have hm1 : (-1 : Int32).toBitVec.signExtend 64 = (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec := by decide
        rw [hm1]
        cases hm : (divisor == 0xFFFFFFFFFFFFFFFF)
        · have hne : divisor.toBitVec ≠ (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec :=
            fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at hm
          simp only [bne, beq_eq_false_iff_ne.mpr hne, hm]
        · rw [eq_of_beq hm]; rfl
      -- Step 4: `jccRel8 .ne 19`
      have h4 := step_jccRel8 prof s3 .ne 19 hst3_at.tf_false
        (fun _ => by
          rw [hst3_at.rip_eq, hlen3, hst2.rip_eq, hst1_at.rip_eq, addr_add_add, addr_add_add, addr_add_add]
          have h19 : (19 : Int8).toBitVec.signExtend 64 = BitVec.ofNat 64 19 := by decide
          rw [h19, addr_add_ofNat, addr_add_add]
          exact hcanSkip)
        (BytesAt.append_left hcode4)
      refine execReach_trans_step h4 fun s4 hst4 => ?_
      cases hm : (divisor == 0xFFFFFFFFFFFFFFFF) with
      | false =>
        have hneM1 : divisor ≠ 0xFFFFFFFFFFFFFFFF := fun heq => by simp [heq] at hm
        have htr4 := StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4
        have h19 : (19 : Int8).toBitVec.signExtend 64 = BitVec.ofNat 64 19 := by decide
        simp only [hcond3, show (divisor != 0xFFFFFFFFFFFFFFFF) = true by simp [bne, hm], ↓reduceIte,
            hst3_at.rip_eq, hlen3, hst2.rip_eq, hst1_at.rip_eq, addr_add_add, addr_add_add, addr_add_add,
            h19, addr_add_ofNat, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr4
        -- Slice out the last 11 bytes directly from `hcodeOrig`!
        have hcTail : BytesAt prof.feat s4 s4.cpu.rip
            (mov64rr rax d ++ cqo ++ idiv64 rcx ++ mov64rr d (if isMod then rdx else rax)) := by
          let pref := test64rr rcx rcx ++ jccRel32 .e (faultOff + 36) ++ alu64ri32 .cmp rcx (-1) ++
              jccRel8 .ne 19 ++ mov64ri rax 0x8000000000000000 ++ alu64rr .cmp d rax ++
              jccRel32 .e (faultOff + 11)
          have hprefixLen : pref.length = 34 := by
            simp [pref, test64rr, jccRel32, alu64ri32, jccRel8, mov64ri, alu64rr, le32i, le32, le64, fitsInt8, rcx]
          have hdecomp : emitGuardedDiv64Core isMod true d faultOff =
              pref ++ (mov64rr rax d ++ cqo ++ idiv64 rcx ++ mov64rr d (if isMod then rdx else rax)) ++ [] := by
            simp [pref, emitGuardedDiv64Core, List.append_assoc]
          have hslice := BytesAt.slice (bs1 := pref)
            (bs2 := mov64rr rax d ++ cqo ++ idiv64 rcx ++ mov64rr d (if isMod then rdx else rax))
            (bs3 := []) (by rw [← hdecomp]; exact hcodeOrig)
          rw [hprefixLen] at hslice
          rw [htr4.rip_eq]
          exact BytesAt.of_same_mem_pkru hslice (by rw [htr4.proc_eq]) htr4.pkru_eq
        have hrun := htail s4 s.cpu.gpr htr4 (fun _ => rfl) hdiv rfl rfl rfl hne0 (fun h => hneM1 h.2) hcTail
        have hres : (if isMod then smod64Checked (vm.getReg dst) divisor else sdiv64Checked (vm.getReg dst) divisor) =
            some (Int64.toUInt64 (Int64.ofInt (if isMod then Int.tmod (Int64.ofUInt64 (vm.getReg dst)).toInt (Int64.ofUInt64 divisor).toInt
                                               else Int.tdiv (Int64.ofUInt64 (vm.getReg dst)).toInt (Int64.ofUInt64 divisor).toInt))) := by
          cases isMod <;> simp [smod64Checked, sdiv64Checked, hsb0, hm]
        rw [hres]
        exact hrun
      | true =>
        have hdivM1 : divisor = 0xFFFFFFFFFFFFFFFF := eq_of_beq hm
        simp only [hcond3, show (divisor != 0xFFFFFFFFFFFFFFFF) = false by simp [bne, hm],
            Bool.false_eq_true, ↓reduceIte] at hst4
        have hcode5 := bytesAt_tail_of_stateAt hcode4 (by simpa [jccRel8] using hst4)
        -- Step 5: `mov64ri rax 0x8000000000000000`
        have h5 := step_mov64ri prof s4 rax 0x8000000000000000 hst4.tf_false (BytesAt.append_left hcode5)
        refine execReach_trans_step h5 fun s5 hst5 => ?_
        have hcode6 := bytesAt_tail_of_stateAt hcode5 (by simpa [mov64ri, le64] using hst5)
        -- Step 6: `alu64rr .cmp d rax`
        have h6 := step_cmp64rr prof s5 d rax hst5.tf_false (BytesAt.append_left hcode6)
        refine execReach_trans_step h6 fun s6 ⟨hst6_at, hf6⟩ => ?_
        have hcode7 := bytesAt_tail_of_stateAt hcode6 (by simpa [alu64rr] using hst6_at)
        have hcond6 : { s6.cpu.rflags with rf := false }.cond X64Cond.e.code =
            (vm.getReg dst == 0x8000000000000000) := by
          have hrf : { s6.cpu.rflags with rf := false } =
              let x := (vm.getReg dst).toBitVec
              let y := (0x8000000000000000 : UInt64).toBitVec
              { s5.cpu.rflags with rf := false }.arith (x - y)
                (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
            rw [hf6, hst5.gprs_eq, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax df).symm,
                hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq, hgd]
            simp [Rflags.arith]
          rw [hrf, X64Cond.code, rflags_cond_e_sub]
          cases hmin : (vm.getReg dst == 0x8000000000000000)
          · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at hmin)
          · rw [eq_of_beq hmin]; rfl
        -- Step 7: `jccRel32 .e (faultOff + 11)`
        have h7 := step_jccRel32 prof s6 .e (faultOff + 11) hst6_at.tf_false
          (fun _ => by
            rw [hst6_at.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlen3, hst2.rip_eq, hst1_at.rip_eq,
                addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
                addr_add_signExtend_add _ _ 11 faultOff 11 (by decide) (by omega)]
            simpa using hcanFault)
          (BytesAt.append_left hcode7)
        refine execReach_trans_step h7 fun s7 hst7 => ?_
        cases hmin : (vm.getReg dst == 0x8000000000000000) with
        | true =>
          have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4) hst5) hst6_at) hst7
          simp only [hcond6, hmin, ↓reduceIte, hst6_at.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlen3,
              hst2.rip_eq, hst1_at.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
              addr_add_add, addr_add_add, addr_add_signExtend_add _ _ 11 faultOff 11 (by decide) (by omega),
              hst6_at.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr
          refine execReach_of_steps (ExecSteps.zero ?_)
          have hresNone : (if isMod then smod64Checked (vm.getReg dst) divisor else sdiv64Checked (vm.getReg dst) divisor) = none := by
            cases isMod <;> simp [smod64Checked, sdiv64Checked, hsb0, hmin, hm]
          rw [hresNone]
          exact x64Post_of_stateAt_unchanged hrel htr
            (fun i => gprs_get_set_ne _ (hostReg_ne_rax i).symm _)
            (gprs_get_set_ne _ (by decide : rax ≠ rdi) _)
            (gprs_get_set_ne _ (by decide : rax ≠ rsp) _)
            (gprs_get_set_ne _ (by decide : rax ≠ r15) _)
        | false =>
          have hneMin : vm.getReg dst ≠ 0x8000000000000000 := fun heq => by simp [heq] at hmin
          simp only [hcond6, hmin, Bool.false_eq_true, ↓reduceIte] at hst7
          have htr7 := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4) hst5) hst6_at) hst7
          rw [hst6_at.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlen3, hst2.rip_eq, hst1_at.rip_eq,
              addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
              hst6_at.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr7
          have hcTail := bytesAt_tail_of_stateAt hcode7 (by simpa [jccRel32, le32i, le32] using hst7)
          have hrun := htail s7 (s.cpu.gpr.set rax (0x8000000000000000 : UInt64).toBitVec)
            (by simpa using htr7)
            (fun i => gprs_get_set_ne _ (hostReg_ne_rax i).symm _)
            (by rw [gprs_get_set_ne _ (by decide : rax ≠ rcx), hdiv])
            (gprs_get_set_ne _ (by decide : rax ≠ rdi) _)
            (gprs_get_set_ne _ (by decide : rax ≠ rsp) _)
            (gprs_get_set_ne _ (by decide : rax ≠ r15) _)
            hne0 (fun h => hneMin h.1) (by simpa [List.append_assoc] using hcTail)
          have hres : (if isMod then smod64Checked (vm.getReg dst) divisor else sdiv64Checked (vm.getReg dst) divisor) =
              some (Int64.toUInt64 (Int64.ofInt (if isMod then Int.tmod (Int64.ofUInt64 (vm.getReg dst)).toInt (Int64.ofUInt64 divisor).toInt
                                                 else Int.tdiv (Int64.ofUInt64 (vm.getReg dst)).toInt (Int64.ofUInt64 divisor).toInt))) := by
            cases isMod <;> simp [smod64Checked, sdiv64Checked, hsb0, hmin]
          rw [hres]
          exact hrun

/-- **Universal Theorem 3 (`emitGuardedDiv32Core_zellic_sound`):**
    Proves `#DE`-free guarded 32-bit `DIV`/`IDIV` forward simulation directly over `ZellicX86.run`
    (zero-extending quotient/remainder to 64 bits and guarding `divisor32 == 0` and
    signed `INT32_MIN / -1` BEFORE hardware `DIV`/`IDIV`). -/
theorem emitGuardedDiv32Core_zellic_sound (prof : Profile) (isMod isSigned : Bool)
    (dst : Sbpf.Reg) (hdst : dst.toNat < 10) (faultOff : Int32)
    (vm : Sbpf.VmState) (s : ZellicX86.State) (divisor : UInt32)
    (hrel : X64SimRel vm s)
    (hdiv : (s.cpu.gpr.get rcx).setWidth 32 = divisor.toBitVec)
    (hnoOvf : faultOff.toInt + 29 < 2 ^ 31)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (emitGuardedDiv32Core isMod isSigned (hostReg ⟨dst.toNat, hdst⟩) faultOff))
    (hcanFault : Addr.canonical prof.feat.la57
      ((s.cpu.rip.add (emitGuardedDiv32Core isMod isSigned (hostReg ⟨dst.toNat, hdst⟩) faultOff).length) +
        faultOff.toBitVec.signExtend 64) = true) :
    let d := hostReg ⟨dst.toNat, hdst⟩
    let code := emitGuardedDiv32Core isMod isSigned d faultOff
    let faultRip := (s.cpu.rip.add code.length) + faultOff.toBitVec.signExtend 64
    let a32 := (vm.getReg dst).toUInt32
    let res : Option UInt64 :=
      if !isSigned then
        if divisor == 0 then none
        else some (if isMod then (a32 % divisor).toUInt64 else (a32 / divisor).toUInt64)
      else
        (if isMod then smod32Checked a32 divisor else sdiv32Checked a32 divisor).map UInt32.toUInt64
    ExecReach prof s fun s' =>
      match res with
      | none   => X64Post s faultRip vm s'
      | some v => X64Post s (s.cpu.rip.add code.length) (vm.setReg dst v) s' := by
  let df : Fin 10 := ⟨dst.toNat, hdst⟩
  let d := hostReg df
  have hgd := x64SimRel_read hrel hdst
  have htf := hrel.1
  have hlenT : (test32rr rcx rcx).length = 2 := by decide
  have hlenX : (alu32rr .xor rdx rdx).length = 2 := by decide
  have hlenD : (div32 rcx).length = 2 := by decide
  have hlenI : (idiv32 rcx).length = 2 := by decide
  cases isSigned with
  | false =>
    have hlen : (emitGuardedDiv32Core isMod false d faultOff).length = 18 :=
      emitGuardedDiv32Core_length isMod false d faultOff
    rw [hlen] at hcanFault
    dsimp only
    rw [show (emitGuardedDiv32Core isMod false (hostReg ⟨dst.toNat, hdst⟩) faultOff).length = 18 from hlen]
    have hcan1 : Addr.canonical prof.feat.la57
        ((s.cpu.rip.add 2 |>.add 6) + (faultOff + 10).toBitVec.signExtend 64) = true := by
      rw [addr_add_add, addr_add_signExtend_add _ _ 10 faultOff 10 (by decide) (by omega)]
      simpa using hcanFault
    simp only [emitGuardedDiv32Core, Bool.not_false, ↓reduceIte, List.append_assoc] at hcode
    simp only [Bool.not_false, ↓reduceIte]
    have h1 := step_test32rr prof s rcx rcx htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 ⟨hst1_at, af1, hf1⟩ => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1_at
    have hcond1 : { s1.cpu.rflags with rf := false }.cond X64Cond.e.code = (divisor == 0) := by
      have hrf : { s1.cpu.rflags with rf := false } =
          { s.cpu.rflags with rf := false }.arith (divisor.toBitVec &&& divisor.toBitVec) false false af1 := by
        rw [hf1, hdiv]; simp [Rflags.arith]
      rw [hrf, X64Cond.code, rflags_cond_e_test, BitVec.and_self]
      cases h0 : (divisor == 0)
      · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt32.eq_of_toBitVec_eq heq] at h0)
      · rw [eq_of_beq h0]; rfl
    have h2 := step_jccRel32 prof s1 .e (faultOff + 10) hst1_at.tf_false
      (fun _ => by rw [hst1_at.rip_eq, hlenT]; exact hcan1) (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    cases h0 : (divisor == 0) with
    | true =>
      have htr := StateAt.trans hst1_at hst2
      simp only [hcond1, h0, ↓reduceIte, hst1_at.rip_eq, hlenT, hst1_at.gprs_eq, addr_add_add,
          addr_add_signExtend_add _ _ 10 faultOff 10 (by decide) (by omega)] at htr
      refine execReach_of_steps (ExecSteps.zero ?_)
      simp only [h0, ↓reduceIte]
      exact x64Post_of_stateAt_unchanged hrel htr (fun _ => rfl) rfl rfl rfl
    | false =>
      have hne0 : divisor.toBitVec ≠ 0#32 := fun heq => by
        simp [UInt32.eq_of_toBitVec_eq heq] at h0
      simp only [hcond1, h0, Bool.false_eq_true, ↓reduceIte] at hst2
      have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [jccRel32, le32i, le32] using hst2)
      have h3 := step_mov64rr prof s2 rax d hst2.tf_false (BytesAt.append_left hcode3)
      refine execReach_trans_step h3 fun s3 hst3 => ?_
      have hcode4 := bytesAt_tail_of_stateAt hcode3 (by simpa [mov64rr] using hst3)
      have h4 := step_alu32rr prof s3 .xor (by decide) rdx rdx hst3.tf_false (BytesAt.append_left hcode4)
      refine execReach_trans_step h4 fun s4 hst4 => ?_
      have hcode5 := bytesAt_tail_of_stateAt hcode4 hst4
      have hrdx4 : (s4.cpu.gpr.get rdx).setWidth 32 = 0 := by
        rw [hst4.gprs_eq, gprs_get_set_self, evalX64Alu, BitVec.xor_self]; rfl
      have hrcx4 : (s4.cpu.gpr.get rcx).setWidth 32 ≠ 0 := by
        rw [hst4.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rcx), hst3.gprs_eq,
            gprs_get_set_ne _ (by decide : rax ≠ rcx), hst2.gprs_eq, hst1_at.gprs_eq, hdiv]
        exact hne0
      have h5 := step_div32 prof s4 rcx hst4.tf_false hrdx4 hrcx4 (BytesAt.append_left hcode5)
      refine execReach_trans_step h5 fun s5 hst5 => ?_
      have hcode6 := bytesAt_tail_of_stateAt hcode5 hst5
      have h6 := step_mov64rr prof s5 d (if isMod then rdx else rax) hst5.tf_false hcode6
      refine execReach_of_steps (ExecSteps.mono h6 fun s6 hst6 => ?_)
      have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3) hst4) hst5) hst6
      rw [hst5.rip_eq, hlenD, hst4.rip_eq, hlenX, hst3.rip_eq, hst2.rip_eq, hst1_at.rip_eq, hlenT,
          addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add] at htr
      rw [hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      refine x64Post_of_stateAt hdst _ hrel htr ?_ ?_ ?_ ?_ ?_
      · cases isMod with
        | false =>
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx, hdiv, hgd,
                     uint32_toUInt64_toBitVec, ← uint64_toUInt32_toBitVec]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toNat_div, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst).toUInt32.toBitVec.isLt)
        | true =>
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx, hdiv, hgd,
                     uint32_toUInt64_toBitVec, ← uint64_toUInt32_toBitVec]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toNat_mod, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (vm.getReg dst).toUInt32.toBitVec.isLt)
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi df), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi)]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp df), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp)]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 df), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15)]
  | true =>
    have hlen : (emitGuardedDiv32Core isMod true d faultOff).length = 37 :=
      emitGuardedDiv32Core_length isMod true d faultOff
    rw [hlen] at hcanFault
    dsimp only
    rw [show (emitGuardedDiv32Core isMod true (hostReg ⟨dst.toNat, hdst⟩) faultOff).length = 37 from hlen]
    have hcan29 : Addr.canonical prof.feat.la57
        ((s.cpu.rip.add 2 |>.add 6) + (faultOff + 29).toBitVec.signExtend 64) = true := by
      rw [addr_add_add, addr_add_signExtend_add _ _ 29 faultOff 29 (by decide) hnoOvf]
      simpa using hcanFault
    have hcanSkip : Addr.canonical prof.feat.la57 (s.cpu.rip.add 28) = true :=
      BytesAt.canonical_at hcode (by rw [hlen]; omega)
    have hlenCmpM1 : (alu32ri32 .cmp rcx (-1)).length = 3 := by decide
    have hlenCmpMin : (alu32ri32 .cmp rax (Int32.ofUInt32 0x80000000)).length = 6 := by decide
    -- Shared 9-byte tail `mov64rr rax d ++ cdq ++ idiv32 rcx ++ mov64rr d resReg`
    have htail : ∀ (sx : ZellicX86.State) (gx : Gprs),
        StateAt s sx (s.cpu.rip.add 28) gx →
        (∀ i : Fin 10, gx.get (hostReg i) = s.cpu.gpr.get (hostReg i)) →
        (gx.get rcx).setWidth 32 = divisor.toBitVec →
        gx.get rdi = s.cpu.gpr.get rdi →
        gx.get rsp = s.cpu.gpr.get rsp →
        gx.get r15 = s.cpu.gpr.get r15 →
        divisor ≠ 0 →
        ¬ ((vm.getReg dst).toUInt32 = 0x80000000 ∧ divisor = 0xFFFFFFFF) →
        BytesAt prof.feat sx sx.cpu.rip
          (mov64rr rax d ++ cdq ++ idiv32 rcx ++ mov64rr d (if isMod then rdx else rax)) →
        ExecReach prof sx (fun s' =>
          let sa := (Int32.ofUInt32 (vm.getReg dst).toUInt32).toInt
          let sb := (Int32.ofUInt32 divisor).toInt
          let v := (Int32.toUInt32 (Int32.ofInt (if isMod then Int.tmod sa sb else Int.tdiv sa sb))).toUInt64
          X64Post s (s.cpu.rip.add 37) (vm.setReg dst v) s') := by
      intro sx gx hstx hguestx hrcxx hrdix hrspx hr15x hne0 hnoMin hcTail
      simp only [List.append_assoc] at hcTail
      have ha := step_mov64rr prof sx rax d hstx.tf_false (BytesAt.append_left hcTail)
      refine execReach_trans_step ha fun sA hstA => ?_
      have hcB := bytesAt_tail_of_stateAt hcTail (by simpa [mov64rr] using hstA)
      have hb := step_cdq prof sA hstA.tf_false (BytesAt.append_left hcB)
      refine execReach_trans_step hb fun sB hstB => ?_
      have hcC := bytesAt_tail_of_stateAt hcB (by simpa [cdq] using hstB)
      have hraxB : (sB.cpu.gpr.get rax).setWidth 32 = (vm.getReg dst).toUInt32.toBitVec := by
        rw [hstB.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rax), hstA.gprs_eq,
            gprs_get_set_self, hstx.gprs_eq, hguestx df, hgd, uint64_toUInt32_toBitVec]
      have hrdxB : (sB.cpu.gpr.get rdx).setWidth 32 =
          if ((sB.cpu.gpr.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0 := by
        rw [hraxB, uint64_toUInt32_toBitVec, hstB.gprs_eq, gprs_get_set_self, hstA.gprs_eq, gprs_get_set_self, hstx.gprs_eq, hguestx df, hgd]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
      have hrcxB : (sB.cpu.gpr.get rcx).setWidth 32 = divisor.toBitVec := by
        rw [hstB.gprs_eq, gprs_get_set_ne _ (by decide : rdx ≠ rcx), hstA.gprs_eq,
            gprs_get_set_ne _ (by decide : rax ≠ rcx), hstx.gprs_eq, hrcxx]
      have hsrcB : (sB.cpu.gpr.get rcx).setWidth 32 ≠ 0 := by
        rw [hrcxB]; intro heq; exact hne0 (UInt32.eq_of_toBitVec_eq heq)
      have hnoOvfB : ¬ ((sB.cpu.gpr.get rax).setWidth 32 = BitVec.ofNat 32 (2 ^ 31) ∧
                        (sB.cpu.gpr.get rcx).setWidth 32 = BitVec.allOnes 32) := by
        rw [hraxB, hrcxB]
        rintro ⟨h1, h2⟩
        exact hnoMin ⟨UInt32.eq_of_toBitVec_eq (by simpa using h1),
                      UInt32.eq_of_toBitVec_eq (by simpa using h2)⟩
      have hc := step_idiv32 prof sB rcx hstB.tf_false hrdxB hsrcB hnoOvfB (BytesAt.append_left hcC)
      refine execReach_trans_step hc fun sC hstC => ?_
      have hcD := bytesAt_tail_of_stateAt hcC hstC
      have hd_step := step_mov64rr prof sC d (if isMod then rdx else rax) hstC.tf_false hcD
      refine execReach_of_steps (ExecSteps.mono hd_step fun sD hstD => ?_)
      have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hstx hstA) hstB) hstC) hstD
      rw [hstC.rip_eq, hlenI, hstB.rip_eq, hstA.rip_eq, hstx.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add] at htr
      rw [hstC.gprs_eq, hstB.gprs_eq, hstA.gprs_eq, hstx.gprs_eq] at htr
      refine x64Post_of_stateAt hdst _ hrel htr ?_ ?_ ?_ ?_ ?_
      · cases isMod <;> (
          simp only [d, df, ↓reduceIte, Bool.false_eq_true, gprs_get_set_self,
                     gprs_get_set_rdx_rax, gprs_get_set_rdx_rcx, gprs_get_set_rax_rcx,
                     hguestx df, hgd, hrcxx, uint32_toUInt64_toBitVec, ← uint64_toUInt32_toBitVec]
          rfl)
      · intro i hi
        rw [gprs_get_set_ne _ (hostReg_ne_of_ne (fun h => hi (congrArg Fin.val h).symm)),
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            gprs_get_set_ne _ (hostReg_ne_rdx i).symm, gprs_get_set_ne _ (hostReg_ne_rax i).symm,
            hguestx i]
      · rw [gprs_get_set_ne _ (hostReg_ne_rdi df), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), gprs_get_set_ne _ (by decide : rdx ≠ rdi),
            gprs_get_set_ne _ (by decide : rax ≠ rdi), hrdix]
      · rw [gprs_get_set_ne _ (hostReg_ne_rsp df), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), gprs_get_set_ne _ (by decide : rdx ≠ rsp),
            gprs_get_set_ne _ (by decide : rax ≠ rsp), hrspx]
      · rw [gprs_get_set_ne _ (hostReg_ne_r15 df), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), gprs_get_set_ne _ (by decide : rdx ≠ r15),
            gprs_get_set_ne _ (by decide : rax ≠ r15), hr15x]
    have hcodeOrig := hcode
    simp only [emitGuardedDiv32Core, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hcode
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 := step_test32rr prof s rcx rcx htf (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 ⟨hst1_at, af1, hf1⟩ => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode hst1_at
    have hcond1 : { s1.cpu.rflags with rf := false }.cond X64Cond.e.code = (divisor == 0) := by
      have hrf : { s1.cpu.rflags with rf := false } =
          { s.cpu.rflags with rf := false }.arith (divisor.toBitVec &&& divisor.toBitVec) false false af1 := by
        rw [hf1, hdiv]; simp [Rflags.arith]
      rw [hrf, X64Cond.code, rflags_cond_e_test, BitVec.and_self]
      cases h0 : (divisor == 0)
      · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt32.eq_of_toBitVec_eq heq] at h0)
      · rw [eq_of_beq h0]; rfl
    have h2 := step_jccRel32 prof s1 .e (faultOff + 29) hst1_at.tf_false
      (fun _ => by rw [hst1_at.rip_eq, hlenT]; exact hcan29) (BytesAt.append_left hcode2)
    refine execReach_trans_step h2 fun s2 hst2 => ?_
    cases h0 : (divisor == 0) with
    | true =>
      have hdiv0 : divisor = 0 := eq_of_beq h0
      have htr := StateAt.trans hst1_at hst2
      simp only [hcond1, h0, ↓reduceIte, hst1_at.rip_eq, hlenT, hst1_at.gprs_eq, addr_add_add,
          addr_add_signExtend_add _ _ 29 faultOff 29 (by decide) hnoOvf] at htr
      refine execReach_of_steps (ExecSteps.zero ?_)
      have hresNone : (if isMod then smod32Checked (vm.getReg dst).toUInt32 divisor else sdiv32Checked (vm.getReg dst).toUInt32 divisor) = none := by
        subst hdiv0; cases isMod <;> (simp [smod32Checked, sdiv32Checked]; decide)
      rw [hresNone]
      exact x64Post_of_stateAt_unchanged hrel htr (fun _ => rfl) rfl rfl rfl
    | false =>
      have hne0 : divisor ≠ 0 := fun heq => by simp [heq] at h0
      have hsb0 : ((Int32.ofUInt32 divisor).toInt == 0) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro hz
        change divisor.toBitVec.toInt = 0 at hz
        exact hne0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq hz))
      simp only [hcond1, h0, Bool.false_eq_true, ↓reduceIte] at hst2
      have hcode3 := bytesAt_tail_of_stateAt hcode2 (by simpa [jccRel32, le32i, le32] using hst2)
      have h3 := step_cmp32ri32 prof s2 rcx (-1) hst2.tf_false (BytesAt.append_left hcode3)
      refine execReach_trans_step h3 fun s3 ⟨hst3_at, hf3⟩ => ?_
      have hcode4 := bytesAt_tail_of_stateAt hcode3 hst3_at
      have hcond3 : { s3.cpu.rflags with rf := false }.cond X64Cond.ne.code = (divisor != 0xFFFFFFFF) := by
        have hrf : { s3.cpu.rflags with rf := false } =
            let x := divisor.toBitVec
            let y := (-1 : Int32).toBitVec
            { s2.cpu.rflags with rf := false }.arith (x - y)
              (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
          rw [hf3, hst2.gprs_eq, hst1_at.gprs_eq, hdiv]; simp [Rflags.arith]
        rw [hrf, X64Cond.code, rflags_cond_ne_sub]
        have hm1 : (-1 : Int32).toBitVec = (0xFFFFFFFF : UInt32).toBitVec := by decide
        rw [hm1]
        cases hm : (divisor == 0xFFFFFFFF)
        · have hne : divisor.toBitVec ≠ (0xFFFFFFFF : UInt32).toBitVec :=
            fun heq => by simp [UInt32.eq_of_toBitVec_eq heq] at hm
          simp only [bne, beq_eq_false_iff_ne.mpr hne, hm]
        · rw [eq_of_beq hm]; rfl
      have h4 := step_jccRel8 prof s3 .ne 15 hst3_at.tf_false
        (fun _ => by
          rw [hst3_at.rip_eq, hlenCmpM1, hst2.rip_eq, hst1_at.rip_eq, hlenT,
              addr_add_add, addr_add_add, addr_add_add]
          have h15 : (15 : Int8).toBitVec.signExtend 64 = BitVec.ofNat 64 15 := by decide
          rw [h15, addr_add_ofNat, addr_add_add]
          exact hcanSkip)
        (BytesAt.append_left hcode4)
      refine execReach_trans_step h4 fun s4 hst4 => ?_
      cases hm : (divisor == 0xFFFFFFFF) with
      | false =>
        have hneM1 : divisor ≠ 0xFFFFFFFF := fun heq => by simp [heq] at hm
        have htr4 := StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4
        have h15 : (15 : Int8).toBitVec.signExtend 64 = BitVec.ofNat 64 15 := by decide
        simp only [hcond3, show (divisor != 0xFFFFFFFF) = true by simp [bne, hm], ↓reduceIte,
            hst3_at.rip_eq, hlenCmpM1, hst2.rip_eq, hst1_at.rip_eq, hlenT,
            addr_add_add, addr_add_add, addr_add_add, h15, addr_add_ofNat,
            hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr4
        have hcTail : BytesAt prof.feat s4 s4.cpu.rip
            (mov64rr rax d ++ cdq ++ idiv32 rcx ++ mov64rr d (if isMod then rdx else rax)) := by
          let pref := test32rr rcx rcx ++ jccRel32 .e (faultOff + 29) ++ alu32ri32 .cmp rcx (-1) ++
              jccRel8 .ne 15 ++ mov64rr rax d ++ alu32ri32 .cmp rax (Int32.ofUInt32 0x80000000) ++
              jccRel32 .e (faultOff + 9)
          have hprefixLen : pref.length = 28 := by
            simp [pref, List.length_append, hlenT, hlenCmpM1, hlenCmpMin, jccRel32, jccRel8, mov64rr, le32i, le32]
          have hdecomp : emitGuardedDiv32Core isMod true d faultOff =
              pref ++ (mov64rr rax d ++ cdq ++ idiv32 rcx ++ mov64rr d (if isMod then rdx else rax)) ++ [] := by
            simp [pref, emitGuardedDiv32Core, List.append_assoc]
          have hslice := BytesAt.slice (bs1 := pref)
            (bs2 := mov64rr rax d ++ cdq ++ idiv32 rcx ++ mov64rr d (if isMod then rdx else rax))
            (bs3 := []) (by rw [← hdecomp]; exact hcodeOrig)
          rw [hprefixLen] at hslice
          rw [htr4.rip_eq]
          exact BytesAt.of_same_mem_pkru hslice (by rw [htr4.proc_eq]) htr4.pkru_eq
        have hrun := htail s4 s.cpu.gpr htr4 (fun _ => rfl) hdiv rfl rfl rfl hne0 (fun h => hneM1 h.2) hcTail
        have hres : (if isMod then smod32Checked (vm.getReg dst).toUInt32 divisor else sdiv32Checked (vm.getReg dst).toUInt32 divisor).map UInt32.toUInt64 =
            some (Int32.toUInt32 (Int32.ofInt (if isMod then Int.tmod (Int32.ofUInt32 (vm.getReg dst).toUInt32).toInt (Int32.ofUInt32 divisor).toInt
                                               else Int.tdiv (Int32.ofUInt32 (vm.getReg dst).toUInt32).toInt (Int32.ofUInt32 divisor).toInt))).toUInt64 := by
          cases isMod <;> simp [smod32Checked, sdiv32Checked, hsb0, hm]
        rw [hres]
        exact hrun
      | true =>
        simp only [hcond3, show (divisor != 0xFFFFFFFF) = false by simp [bne, hm],
            Bool.false_eq_true, ↓reduceIte] at hst4
        have hcode5 := bytesAt_tail_of_stateAt hcode4 (by simpa [jccRel8] using hst4)
        have h5 := step_mov64rr prof s4 rax d hst4.tf_false (BytesAt.append_left hcode5)
        refine execReach_trans_step h5 fun s5 hst5 => ?_
        have hcode6 := bytesAt_tail_of_stateAt hcode5 (by simpa [mov64rr] using hst5)
        have h6 := step_cmp32ri32 prof s5 rax (Int32.ofUInt32 0x80000000) hst5.tf_false (BytesAt.append_left hcode6)
        refine execReach_trans_step h6 fun s6 ⟨hst6_at, hf6⟩ => ?_
        have hcode7 := bytesAt_tail_of_stateAt hcode6 hst6_at
        have hcond6 : { s6.cpu.rflags with rf := false }.cond X64Cond.e.code =
            ((vm.getReg dst).toUInt32 == 0x80000000) := by
          have hrf : { s6.cpu.rflags with rf := false } =
              let x := (vm.getReg dst).toUInt32.toBitVec
              let y := (0x80000000 : UInt32).toBitVec
              { s5.cpu.rflags with rf := false }.arith (x - y)
                (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
            rw [hf6, hst5.gprs_eq, gprs_get_set_self, hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq,
                hgd, uint64_toUInt32_toBitVec, show (Int32.ofUInt32 0x80000000).toBitVec = (0x80000000 : UInt32).toBitVec from rfl]
            simp [Rflags.arith]
          rw [hrf, X64Cond.code, rflags_cond_e_sub]
          cases hmin : ((vm.getReg dst).toUInt32 == 0x80000000)
          · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt32.eq_of_toBitVec_eq heq] at hmin)
          · rw [eq_of_beq hmin]; rfl
        have h7 := step_jccRel32 prof s6 .e (faultOff + 9) hst6_at.tf_false
          (fun _ => by
            rw [hst6_at.rip_eq, hlenCmpMin, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlenCmpM1,
                hst2.rip_eq, hst1_at.rip_eq, hlenT,
                addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
                addr_add_signExtend_add _ _ 9 faultOff 9 (by decide) (by omega)]
            simpa using hcanFault)
          (BytesAt.append_left hcode7)
        refine execReach_trans_step h7 fun s7 hst7 => ?_
        cases hmin : ((vm.getReg dst).toUInt32 == 0x80000000) with
        | true =>
          have htr := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4) hst5) hst6_at) hst7
          simp only [hcond6, hmin, ↓reduceIte, hst6_at.rip_eq, hlenCmpMin, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlenCmpM1,
              hst2.rip_eq, hst1_at.rip_eq, hlenT, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
              addr_add_add, addr_add_add, addr_add_signExtend_add _ _ 9 faultOff 9 (by decide) (by omega),
              hst6_at.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr
          refine execReach_of_steps (ExecSteps.zero ?_)
          have hresNone : (if isMod then smod32Checked (vm.getReg dst).toUInt32 divisor else sdiv32Checked (vm.getReg dst).toUInt32 divisor) = none := by
            cases isMod <;> simp [smod32Checked, sdiv32Checked, hsb0, hmin, hm]
          rw [hresNone]
          exact x64Post_of_stateAt_unchanged hrel htr
            (fun i => gprs_get_set_ne _ (hostReg_ne_rax i).symm _)
            (gprs_get_set_ne _ (by decide : rax ≠ rdi) _)
            (gprs_get_set_ne _ (by decide : rax ≠ rsp) _)
            (gprs_get_set_ne _ (by decide : rax ≠ r15) _)
        | false =>
          have hneMin : (vm.getReg dst).toUInt32 ≠ 0x80000000 := fun heq => by simp [heq] at hmin
          simp only [hcond6, hmin, Bool.false_eq_true, ↓reduceIte] at hst7
          have htr7 := StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans (StateAt.trans hst1_at hst2) hst3_at) hst4) hst5) hst6_at) hst7
          rw [hst6_at.rip_eq, hlenCmpMin, hst5.rip_eq, hst4.rip_eq, hst3_at.rip_eq, hlenCmpM1,
              hst2.rip_eq, hst1_at.rip_eq, hlenT, addr_add_add, addr_add_add, addr_add_add, addr_add_add,
              addr_add_add, addr_add_add,
              hst6_at.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3_at.gprs_eq, hst2.gprs_eq, hst1_at.gprs_eq] at htr7
          have hcTail := bytesAt_tail_of_stateAt hcode7 (by simpa [jccRel32, le32i, le32] using hst7)
          have hrun := htail s7 (s.cpu.gpr.set rax (s.cpu.gpr.get d))
            (by simpa using htr7)
            (fun i => gprs_get_set_ne _ (hostReg_ne_rax i).symm _)
            (by rw [gprs_get_set_ne _ (by decide : rax ≠ rcx), hdiv])
            (gprs_get_set_ne _ (by decide : rax ≠ rdi) _)
            (gprs_get_set_ne _ (by decide : rax ≠ rsp) _)
            (gprs_get_set_ne _ (by decide : rax ≠ r15) _)
            hne0 (fun h => hneMin h.1) (by simpa [List.append_assoc] using hcTail)
          have hres : (if isMod then smod32Checked (vm.getReg dst).toUInt32 divisor else sdiv32Checked (vm.getReg dst).toUInt32 divisor).map UInt32.toUInt64 =
              some (Int32.toUInt32 (Int32.ofInt (if isMod then Int.tmod (Int32.ofUInt32 (vm.getReg dst).toUInt32).toInt (Int32.ofUInt32 divisor).toInt
                                                 else Int.tdiv (Int32.ofUInt32 (vm.getReg dst).toUInt32).toInt (Int32.ofUInt32 divisor).toInt))).toUInt64 := by
            cases isMod <;> simp [smod32Checked, sdiv32Checked, hsb0, hmin]
          rw [hres]
          exact hrun

/-- Helper mapping `(isSigned, isMod)` to the corresponding `Sbpf.AluOp`. -/
def divAluOp : Bool → Bool → AluOp
  | false, false => .div
  | false, true  => .mod
  | true,  false => .sdiv
  | true,  true  => .smod

/-- **Universal Theorem 4 (`emitGuardedDivX64_zellic_sound`):**
    Complete end-to-end universal `#DE`-free guarded division/modulo soundness over `ZellicX86.run`
    combining operand preload + guarded core for ALL 64-bit `div`/`mod`/`sdiv`/`smod` (`reg` or `imm`)
    across sBPF `v0..v3`! -/
theorem emitGuardedDivX64_zellic_sound (prof : Profile) (ver : Version)
    (isMod isSigned : Bool) (dst : Sbpf.Reg) (hdst : dst.toNat < 10)
    (src : Sum (Fin 10) Int32) (faultOff : Int32)
    (vm : Sbpf.VmState) (s : ZellicX86.State)
    (hrel : X64SimRel vm s)
    (hnoOvf : faultOff.toInt + 36 < 2 ^ 31)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (emitGuardedDiv64X64 ver isMod isSigned (hostReg ⟨dst.toNat, hdst⟩)
        (src.map hostReg id) faultOff))
    (hcanFault : Addr.canonical prof.feat.la57
      ((s.cpu.rip.add
        (emitGuardedDiv64X64 ver isMod isSigned (hostReg ⟨dst.toNat, hdst⟩)
          (src.map hostReg id) faultOff).length) + faultOff.toBitVec.signExtend 64) = true) :
    let code := emitGuardedDiv64X64 ver isMod isSigned (hostReg ⟨dst.toNat, hdst⟩) (src.map hostReg id) faultOff
    let faultRip := (s.cpu.rip.add code.length) + faultOff.toBitVec.signExtend 64
    let res : Option UInt64 := match src with
      | .inl r   => evalAlu64 ver (divAluOp isSigned isMod) false (vm.getReg dst) (vm.getReg r.val.toUInt8)
      | .inr imm => evalAlu64 ver (divAluOp isSigned isMod) true  (vm.getReg dst) (sext32To64 imm)
    ExecReach prof s fun s' =>
      match res with
      | none   => X64Post s faultRip vm s'
      | some v => X64Post s (s.cpu.rip.add code.length) (vm.setReg dst v) s' := by
  let df : Fin 10 := ⟨dst.toNat, hdst⟩
  let d := hostReg df
  cases src with
  | inl r =>
    simp only [emitGuardedDiv64X64, Sum.map_inl] at hcode hcanFault ⊢
    have h1 := step_mov64rr prof s rcx (hostReg r) hrel.1 (BytesAt.append_left hcode)
    refine execReach_trans_step h1 fun s1 hst1 => ?_
    have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64rr] using hst1)
    have hrel1 : X64SimRel vm s1 := ⟨hst1.tf_false, hrel.2.1, fun i => by
      rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rcx i).symm, hrel.2.2 i]⟩
    have hdiv1 : s1.cpu.gpr.get rcx = (vm.getReg r.val.toUInt8).toBitVec := by
      rw [hst1.gprs_eq, gprs_get_set_self, hrel.2.2 r]
    have hlen1 : (mov64rr rcx (hostReg r) ++ emitGuardedDiv64Core isMod isSigned d faultOff).length =
        3 + (emitGuardedDiv64Core isMod isSigned d faultOff).length := by
      simp [mov64rr]; omega
    have hcan1 : Addr.canonical prof.feat.la57
        ((s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length) +
          faultOff.toBitVec.signExtend 64) = true := by
      rw [hst1.rip_eq, addr_add_add, ← hlen1]; exact hcanFault
    have hcore := emitGuardedDiv64Core_zellic_sound prof isMod isSigned dst hdst faultOff
      vm s1 (vm.getReg r.val.toUInt8) hrel1 hdiv1 hnoOvf hcode2 hcan1
    refine ExecReach.mono hcore fun s2 hp2 => ?_
    have hresEq :
        (if !isSigned then
          if vm.getReg r.val.toUInt8 == 0 then none
          else some (if isMod then vm.getReg dst % vm.getReg r.val.toUInt8
                     else vm.getReg dst / vm.getReg r.val.toUInt8)
        else
          if isMod then smod64Checked (vm.getReg dst) (vm.getReg r.val.toUInt8)
          else sdiv64Checked (vm.getReg dst) (vm.getReg r.val.toUInt8)) =
        evalAlu64 ver (divAluOp isSigned isMod) false (vm.getReg dst) (vm.getReg r.val.toUInt8) := by
      cases isSigned <;> cases isMod <;> simp [divAluOp, evalAlu64]
    rw [hresEq] at hp2
    have hrip : s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length =
        s.cpu.rip.add (mov64rr rcx (hostReg r) ++ emitGuardedDiv64Core isMod isSigned d faultOff).length := by
      rw [hst1.rip_eq, addr_add_add, hlen1]
    have htrPost : ∀ vm' rip', X64Post s1 rip' vm' s2 → X64Post s rip' vm' s2 := fun vm' rip' hp =>
      ⟨hp.1.trans hst1.proc_eq, hp.2.1.trans hst1.pkru_eq, hp.2.2.1,
       by rw [hp.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rdi)],
       by rw [hp.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rsp)],
       by rw [hp.2.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ r15)],
       hp.2.2.2.2.2.2⟩
    cases hval : evalAlu64 ver (divAluOp isSigned isMod) false (vm.getReg dst) (vm.getReg r.val.toUInt8) with
    | none   => rw [hval, hrip] at hp2; exact htrPost vm _ hp2
    | some v => rw [hval, hrip] at hp2; exact htrPost (vm.setReg dst v) _ hp2
  | inr imm =>
    simp only [emitGuardedDiv64X64, Sum.map_inr, id_eq] at hcode hcanFault ⊢
    cases hload : (!isSigned && ver.enablePqr) with
    | true =>
      simp only [hload, ↓reduceIte] at hcode hcanFault ⊢
      have h1 := step_mov32ri prof s rcx imm.toUInt32 hrel.1 (BytesAt.append_left hcode)
      refine execReach_trans_step h1 fun s1 hst1 => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode hst1
      have hrel1 : X64SimRel vm s1 := ⟨hst1.tf_false, hrel.2.1, fun i => by
        rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rcx i).symm, hrel.2.2 i]⟩
      have hdiv1 : s1.cpu.gpr.get rcx = (zext32 (sext32To64 imm)).toBitVec := by
        rw [hst1.gprs_eq, gprs_get_set_self, zext32_toBitVec, sext32To64_toBitVec]
        congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]
      have hcan1 : Addr.canonical prof.feat.la57
          ((s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length) +
            faultOff.toBitVec.signExtend 64) = true := by
        rw [hst1.rip_eq, addr_add_add, ← List.length_append]; exact hcanFault
      have hcore := emitGuardedDiv64Core_zellic_sound prof isMod isSigned dst hdst faultOff
        vm s1 (zext32 (sext32To64 imm)) hrel1 hdiv1 hnoOvf hcode2 hcan1
      refine ExecReach.mono hcore fun s2 hp2 => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hload
      obtain ⟨hns, hpqr⟩ := hload
      have hresEq :
          (if !isSigned then
            if zext32 (sext32To64 imm) == 0 then none
            else some (if isMod then vm.getReg dst % zext32 (sext32To64 imm)
                       else vm.getReg dst / zext32 (sext32To64 imm))
          else
            if isMod then smod64Checked (vm.getReg dst) (zext32 (sext32To64 imm))
            else sdiv64Checked (vm.getReg dst) (zext32 (sext32To64 imm))) =
          evalAlu64 ver (divAluOp isSigned isMod) true (vm.getReg dst) (sext32To64 imm) := by
        subst hns; cases isMod <;> simp [divAluOp, evalAlu64, hpqr]
      rw [hresEq] at hp2
      have hrip : s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length =
          s.cpu.rip.add (mov32ri rcx imm.toUInt32 ++ emitGuardedDiv64Core isMod isSigned d faultOff).length := by
        rw [hst1.rip_eq, addr_add_add, List.length_append]
      have htrPost : ∀ vm' rip', X64Post s1 rip' vm' s2 → X64Post s rip' vm' s2 := fun vm' rip' hp =>
        ⟨hp.1.trans hst1.proc_eq, hp.2.1.trans hst1.pkru_eq, hp.2.2.1,
         by rw [hp.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rdi)],
         by rw [hp.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rsp)],
         by rw [hp.2.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ r15)],
         hp.2.2.2.2.2.2⟩
      cases hval : evalAlu64 ver (divAluOp isSigned isMod) true (vm.getReg dst) (sext32To64 imm) with
      | none   => rw [hval, hrip] at hp2; exact htrPost vm _ hp2
      | some v => rw [hval, hrip] at hp2; exact htrPost (vm.setReg dst v) _ hp2
    | false =>
      simp only [hload, Bool.false_eq_true, ↓reduceIte] at hcode hcanFault ⊢
      have h1 := step_mov64ri32 prof s rcx imm hrel.1 (BytesAt.append_left hcode)
      refine execReach_trans_step h1 fun s1 hst1 => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [mov64ri32, le32i, le32] using hst1)
      have hrel1 : X64SimRel vm s1 := ⟨hst1.tf_false, hrel.2.1, fun i => by
        rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rcx i).symm, hrel.2.2 i]⟩
      have hdiv1 : s1.cpu.gpr.get rcx = (sext32To64 imm).toBitVec := by
        rw [hst1.gprs_eq, gprs_get_set_self, sext32To64_toBitVec]
      have hlen1 : (mov64ri32 rcx imm ++ emitGuardedDiv64Core isMod isSigned d faultOff).length =
          7 + (emitGuardedDiv64Core isMod isSigned d faultOff).length := by
        simp [mov64ri32, le32i, le32]; omega
      have hcan1 : Addr.canonical prof.feat.la57
          ((s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length) +
            faultOff.toBitVec.signExtend 64) = true := by
        rw [hst1.rip_eq, addr_add_add, ← hlen1]; exact hcanFault
      have hcore := emitGuardedDiv64Core_zellic_sound prof isMod isSigned dst hdst faultOff
        vm s1 (sext32To64 imm) hrel1 hdiv1 hnoOvf hcode2 hcan1
      refine ExecReach.mono hcore fun s2 hp2 => ?_
      have hresEq :
          (if !isSigned then
            if sext32To64 imm == 0 then none
            else some (if isMod then vm.getReg dst % sext32To64 imm
                       else vm.getReg dst / sext32To64 imm)
          else
            if isMod then smod64Checked (vm.getReg dst) (sext32To64 imm)
            else sdiv64Checked (vm.getReg dst) (sext32To64 imm)) =
          evalAlu64 ver (divAluOp isSigned isMod) true (vm.getReg dst) (sext32To64 imm) := by
        cases isSigned with
        | false =>
          have hpqr : ver.enablePqr = false := by simpa using hload
          cases isMod <;> simp [divAluOp, evalAlu64, hpqr]
        | true =>
          cases isMod <;> simp [divAluOp, evalAlu64]
      rw [hresEq] at hp2
      have hrip : s1.cpu.rip.add (emitGuardedDiv64Core isMod isSigned d faultOff).length =
          s.cpu.rip.add (mov64ri32 rcx imm ++ emitGuardedDiv64Core isMod isSigned d faultOff).length := by
        rw [hst1.rip_eq, addr_add_add, hlen1]
      have htrPost : ∀ vm' rip', X64Post s1 rip' vm' s2 → X64Post s rip' vm' s2 := fun vm' rip' hp =>
        ⟨hp.1.trans hst1.proc_eq, hp.2.1.trans hst1.pkru_eq, hp.2.2.1,
         by rw [hp.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rdi)],
         by rw [hp.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ rsp)],
         by rw [hp.2.2.2.2.2.1, hst1.gprs_eq, gprs_get_set_ne _ (by decide : rcx ≠ r15)],
         hp.2.2.2.2.2.2⟩
      cases hval : evalAlu64 ver (divAluOp isSigned isMod) true (vm.getReg dst) (sext32To64 imm) with
      | none   => rw [hval, hrip] at hp2; exact htrPost vm _ hp2
      | some v => rw [hval, hrip] at hp2; exact htrPost (vm.setReg dst v) _ hp2

/-- Pure-kernel flag-to-`evalJcc64` bridge for all 10 `CMP`-based `JmpCond`s. -/
private theorem rflags_cond_eq_evalJcc64 (c : JmpCond) (hns : c ≠ .set) (a b : UInt64) (f : Rflags) :
    (f.arith (a.toBitVec - b.toBitVec)
      (borrowSub a.toBitVec b.toBitVec false)
      (overflowSub a.toBitVec b.toBitVec (a.toBitVec - b.toBitVec))
      (auxSub a.toBitVec b.toBitVec false)).cond (jmpCondToX64 c).code = evalJcc64 c a b := by
  have hsa : (Int64.ofUInt64 a).toInt = a.toBitVec.toInt := rfl
  have hsb : (Int64.ofUInt64 b).toInt = b.toBitVec.toInt := rfl
  cases c with
  | set => exact absurd rfl hns
  | eq =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_e_sub, evalJcc64]
    cases h : (a == b)
    · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at h)
    · rw [eq_of_beq h]; simp
  | ne =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_ne_sub, evalJcc64]
    cases h : (a == b)
    · have hne : a.toBitVec ≠ b.toBitVec := fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at h
      simp [bne, h, hne]
    · rw [eq_of_beq h]; simp
  | lt =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_b_sub, evalJcc64]
    rfl
  | ge =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_ae_sub, evalJcc64]
    rfl
  | le =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_be_sub, evalJcc64]
    rfl
  | gt =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_a_sub, evalJcc64]
    rfl
  | slt =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_l_sub (by omega), evalJcc64, hsa, hsb]
  | sge =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_ge_sub (by omega), evalJcc64, hsa, hsb]
  | sle =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_le_sub (by omega), evalJcc64, hsa, hsb]
  | sgt =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_g_sub (by omega), evalJcc64, hsa, hsb]

/-- **Universal Theorem 5 (`compileJccX64_zellic_sound`):**
    For ALL 11 `Sbpf.JmpCond` predicates × 64-bit reg & imm, `emitJcc64RegX64` and `emitJcc64ImmX64`
    step cleanly in 2 `ZellicX86` steps (for EVERY `QuietOracle` / undefined `AF`) to `takenRip` iff
    `evalJcc64 c lhs rhs = true`, and fall through to `rip + len` iff `false`, preserving all registers! -/
theorem compileJccX64_zellic_sound (prof : Profile) (c : JmpCond)
    (dst : Fin 10) (rhs : Sum (Fin 10) Int32) (relOff : Int32)
    (vm : Sbpf.VmState) (s : ZellicX86.State)
    (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (match rhs with
       | .inl r   => emitJcc64RegX64 c (hostReg dst) (hostReg r) relOff
       | .inr imm => emitJcc64ImmX64 c (hostReg dst) imm relOff))
    (hcanTaken :
      let code := match rhs with
        | .inl r   => emitJcc64RegX64 c (hostReg dst) (hostReg r) relOff
        | .inr imm => emitJcc64ImmX64 c (hostReg dst) imm relOff
      let taken := match rhs with
        | .inl r   => evalJcc64 c (vm.getReg dst.val.toUInt8) (vm.getReg r.val.toUInt8)
        | .inr imm => evalJcc64 c (vm.getReg dst.val.toUInt8) (sext32To64 imm)
      taken = true →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add code.length) + relOff.toBitVec.signExtend 64) = true) :
    let code := match rhs with
      | .inl r   => emitJcc64RegX64 c (hostReg dst) (hostReg r) relOff
      | .inr imm => emitJcc64ImmX64 c (hostReg dst) imm relOff
    let taken := match rhs with
      | .inl r   => evalJcc64 c (vm.getReg dst.val.toUInt8) (vm.getReg r.val.toUInt8)
      | .inr imm => evalJcc64 c (vm.getReg dst.val.toUInt8) (sext32To64 imm)
    let nextRip := if taken then (s.cpu.rip.add code.length) + relOff.toBitVec.signExtend 64
                   else s.cpu.rip.add code.length
    ExecSteps prof 2 s (X64Post s nextRip vm) := by
  have hgd := hrel.2.2 dst
  cases rhs with
  | inl r =>
    simp only at hcode hcanTaken ⊢
    have hgr := hrel.2.2 r
    by_cases hset : c = .set
    · subst hset
      simp only [emitJcc64RegX64, jmpCondToX64] at hcode hcanTaken ⊢
      have h1 := step_test64rr prof s (hostReg dst) (hostReg r) hrel.1 (BytesAt.append_left hcode)
      refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 ⟨hst1, af1, hf1⟩ => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [test64rr] using hst1)
      have hcond : { s1.cpu.rflags with rf := false }.cond X64Cond.ne.code =
          evalJcc64 .set (vm.getReg dst.val.toUInt8) (vm.getReg r.val.toUInt8) := by
        have hrf : { s1.cpu.rflags with rf := false } =
            { s.cpu.rflags with rf := false }.arith
              ((vm.getReg dst.val.toUInt8).toBitVec &&& (vm.getReg r.val.toUInt8).toBitVec) false false af1 := by
          rw [hf1, hgd, hgr]; simp [Rflags.arith]
        rw [hrf, X64Cond.code, rflags_cond_ne_test, evalJcc64, ← UInt64.toBitVec_and]
        cases h0 : ((vm.getReg dst.val.toUInt8 &&& vm.getReg r.val.toUInt8) == 0)
        · have hne : (vm.getReg dst.val.toUInt8).toBitVec &&& (vm.getReg r.val.toUInt8).toBitVec ≠ 0#64 := fun heq => by
            rw [← UInt64.toBitVec_and] at heq
            have := UInt64.eq_of_toBitVec_eq heq; simp [this] at h0
          simp [bne, h0, hne]
        · rw [eq_of_beq h0]; rfl
      have hlen : (test64rr (hostReg dst) (hostReg r) ++ jccRel32 .ne relOff).length = 3 + 6 := by
        simp [test64rr, jccRel32, le32i, le32]
      have h2 := step_jccRel32 prof s1 .ne relOff hst1.tf_false
        (fun ht => by
          rw [hst1.rip_eq, addr_add_add]
          rw [hcond] at ht
          simpa [hlen] using hcanTaken ht) hcode2
      refine ExecSteps.mono h2 fun s2 hst2 => ?_
      have htr := StateAt.trans hst1 hst2
      rw [hcond, hst1.rip_eq, hst1.gprs_eq, addr_add_add] at htr
      exact x64Post_of_stateAt_unchanged hrel (by simpa [hlen] using htr) (fun _ => rfl) rfl rfl rfl
    · have hcmpCode : emitJcc64RegX64 c (hostReg dst) (hostReg r) relOff =
          alu64rr .cmp (hostReg dst) (hostReg r) ++ jccRel32 (jmpCondToX64 c) relOff := by
        cases c <;> first | exact absurd rfl hset | rfl
      rw [hcmpCode] at hcode hcanTaken ⊢
      have h1 := step_cmp64rr prof s (hostReg dst) (hostReg r) hrel.1 (BytesAt.append_left hcode)
      refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 ⟨hst1, hf1⟩ => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [alu64rr] using hst1)
      have hcond : { s1.cpu.rflags with rf := false }.cond (jmpCondToX64 c).code =
          evalJcc64 c (vm.getReg dst.val.toUInt8) (vm.getReg r.val.toUInt8) := by
        have hrf : { s1.cpu.rflags with rf := false } =
            let x := (vm.getReg dst.val.toUInt8).toBitVec
            let y := (vm.getReg r.val.toUInt8).toBitVec
            { s.cpu.rflags with rf := false }.arith (x - y)
              (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
          rw [hf1, hgd, hgr]; simp [Rflags.arith]
        rw [hrf]
        exact rflags_cond_eq_evalJcc64 c hset _ _ _
      have hlen : (alu64rr .cmp (hostReg dst) (hostReg r) ++ jccRel32 (jmpCondToX64 c) relOff).length = 3 + 6 := by
        simp [alu64rr, jccRel32, le32i, le32]
      have h2 := step_jccRel32 prof s1 (jmpCondToX64 c) relOff hst1.tf_false
        (fun ht => by
          rw [hst1.rip_eq, addr_add_add]
          rw [hcond] at ht
          simpa [hlen] using hcanTaken ht) hcode2
      refine ExecSteps.mono h2 fun s2 hst2 => ?_
      have htr := StateAt.trans hst1 hst2
      rw [hcond, hst1.rip_eq, hst1.gprs_eq, addr_add_add] at htr
      exact x64Post_of_stateAt_unchanged hrel (by simpa [hlen] using htr) (fun _ => rfl) rfl rfl rfl
  | inr imm =>
    simp only at hcode hcanTaken ⊢
    by_cases hset : c = .set
    · subst hset
      simp only [emitJcc64ImmX64, jmpCondToX64] at hcode hcanTaken ⊢
      have h1 := step_test64ri32 prof s (hostReg dst) imm hrel.1 (BytesAt.append_left hcode)
      refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 ⟨hst1, af1, hf1⟩ => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode (by simpa [test64ri32, le32i, le32] using hst1)
      have hcond : { s1.cpu.rflags with rf := false }.cond X64Cond.ne.code =
          evalJcc64 .set (vm.getReg dst.val.toUInt8) (sext32To64 imm) := by
        have hrf : { s1.cpu.rflags with rf := false } =
            { s.cpu.rflags with rf := false }.arith
              ((vm.getReg dst.val.toUInt8).toBitVec &&& (sext32To64 imm).toBitVec) false false af1 := by
          rw [hf1, hgd, sext32To64_toBitVec]; simp [Rflags.arith]
        rw [hrf, X64Cond.code, rflags_cond_ne_test, evalJcc64, ← UInt64.toBitVec_and]
        cases h0 : ((vm.getReg dst.val.toUInt8 &&& sext32To64 imm) == 0)
        · have hne : (vm.getReg dst.val.toUInt8).toBitVec &&& (sext32To64 imm).toBitVec ≠ 0#64 := fun heq => by
            rw [← UInt64.toBitVec_and] at heq
            have := UInt64.eq_of_toBitVec_eq heq; simp [this] at h0
          simp [bne, h0, hne]
        · rw [eq_of_beq h0]; rfl
      have hlen : (test64ri32 (hostReg dst) imm ++ jccRel32 .ne relOff).length = 7 + 6 := by
        simp [test64ri32, jccRel32, le32i, le32]
      have h2 := step_jccRel32 prof s1 .ne relOff hst1.tf_false
        (fun ht => by
          rw [hst1.rip_eq, addr_add_add]
          rw [hcond] at ht
          simpa [hlen] using hcanTaken ht) hcode2
      refine ExecSteps.mono h2 fun s2 hst2 => ?_
      have htr := StateAt.trans hst1 hst2
      rw [hcond, hst1.rip_eq, hst1.gprs_eq, addr_add_add] at htr
      exact x64Post_of_stateAt_unchanged hrel (by simpa [hlen] using htr) (fun _ => rfl) rfl rfl rfl
    · have hcmpCode : emitJcc64ImmX64 c (hostReg dst) imm relOff =
          alu64ri32 .cmp (hostReg dst) imm ++ jccRel32 (jmpCondToX64 c) relOff := by
        cases c <;> first | exact absurd rfl hset | rfl
      rw [hcmpCode] at hcode hcanTaken ⊢
      have h1 := step_cmp64ri32 prof s (hostReg dst) imm hrel.1 (BytesAt.append_left hcode)
      refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 fun s1 ⟨hst1, hf1⟩ => ?_
      have hcode2 := bytesAt_tail_of_stateAt hcode hst1
      have hcond : { s1.cpu.rflags with rf := false }.cond (jmpCondToX64 c).code =
          evalJcc64 c (vm.getReg dst.val.toUInt8) (sext32To64 imm) := by
        have hrf : { s1.cpu.rflags with rf := false } =
            let x := (vm.getReg dst.val.toUInt8).toBitVec
            let y := (sext32To64 imm).toBitVec
            { s.cpu.rflags with rf := false }.arith (x - y)
              (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false) := by
          rw [hf1, hgd, sext32To64_toBitVec]; simp [Rflags.arith]
        rw [hrf]
        exact rflags_cond_eq_evalJcc64 c hset _ _ _
      have hlen : (alu64ri32 .cmp (hostReg dst) imm ++ jccRel32 (jmpCondToX64 c) relOff).length =
          (alu64ri32 .cmp (hostReg dst) imm).length + 6 := by
        simp [jccRel32, le32i, le32]
      have h2 := step_jccRel32 prof s1 (jmpCondToX64 c) relOff hst1.tf_false
        (fun ht => by
          rw [hst1.rip_eq, addr_add_add]
          rw [hcond] at ht
          simpa [hlen] using hcanTaken ht) hcode2
      refine ExecSteps.mono h2 fun s2 hst2 => ?_
      have htr := StateAt.trans hst1 hst2
      rw [hcond, hst1.rip_eq, hst1.gprs_eq, addr_add_add] at htr
      exact x64Post_of_stateAt_unchanged hrel (by simpa [hlen] using htr) (fun _ => rfl) rfl rfl rfl

/-- Straight-line basic-block sBPF evaluator for arbitrary lists of total ALU instructions. -/
def execAluBlock (ver : Version) (vm : Sbpf.VmState) : List Insn → Sbpf.VmState
  | []      => vm
  | i :: is => execAluBlock ver (execTotalAluInsn ver vm i) is

/-- **Universal Theorem 6 (`compileAluBlockX64_zellic_sound`):**
    Universally quantified (`∀ blk : List Sbpf.Insn`) basic-block forward-simulation theorem
    directly over `ZellicX86.run` (ZERO runtime translation validator!):
    for EVERY sBPF version `ver ∈ {v0..v3}`, EVERY straight-line basic block `blk` of arbitrary
    length, EVERY VM state `vm`, EVERY `ZellicX86` state `s` matching `X64SimRel vm s`, and EVERY
    nondeterministic undefined-flag oracle (`QuietOracle`), `ZellicX86.run` executes
    `compileAluBlockX64 ver blk` to exact `rip + code.length` with exact `X64SimRel` agreement
    with `execAluBlock ver vm blk` while preserving process memory, `PKRU`, `rdi`, `rsp`, and `r15`! -/
theorem compileAluBlockX64_zellic_sound (prof : Profile) (ver : Version)
    (blk : List Insn) (hblk : ∀ insn ∈ blk, isTotalAluInsn insn = true)
    (vm : Sbpf.VmState) (s : ZellicX86.State)
    (hrel : X64SimRel vm s)
    (hcode : BytesAt prof.feat s s.cpu.rip (compileAluBlockX64 ver blk)) :
    ExecReach prof s (X64Post s (s.cpu.rip.add (compileAluBlockX64 ver blk).length) (execAluBlock ver vm blk)) := by
  induction blk generalizing vm s with
  | nil =>
    refine execReach_of_steps (ExecSteps.zero ?_)
    exact ⟨rfl, rfl, by simp [compileAluBlockX64, addr_add_zero], rfl, rfl, rfl, hrel⟩
  | cons i is ih =>
    simp only [compileAluBlockX64, execAluBlock] at hcode ⊢
    have hi : isTotalAluInsn i = true := hblk i (List.mem_cons_self)
    have his : ∀ j ∈ is, isTotalAluInsn j = true := fun j hj => hblk j (List.mem_cons_of_mem i hj)
    have hstep := emitAluX64_zellic_sound prof ver i hi vm s hrel (BytesAt.append_left hcode)
    refine ExecReach.trans hstep fun s1 hp1 => ?_
    have hcode2 : BytesAt prof.feat s1 s1.cpu.rip (compileAluBlockX64 ver is) := by
      rw [hp1.2.2.1]
      exact BytesAt.of_same_mem_pkru (BytesAt.append_right hcode) (by rw [hp1.1]) hp1.2.1
    have hrest := ih his (execTotalAluInsn ver vm i) s1 hp1.2.2.2.2.2.2 hcode2
    refine ExecReach.mono hrest fun s2 hp2 => ?_
    refine ⟨hp2.1.trans hp1.1, hp2.2.1.trans hp1.2.1, ?_,
            hp2.2.2.2.1.trans hp1.2.2.2.1, hp2.2.2.2.2.1.trans hp1.2.2.2.2.1,
            hp2.2.2.2.2.2.1.trans hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.2⟩
    rw [hp2.2.2.1, hp1.2.2.1, addr_add_add, List.length_append]

end UniversalProofs

/-! ## 6. Full Native SysV Linux x86-64 sBPF & Optimization-IR JIT Compiler -/

section NativeCompiler

/-- Fixed-size assembly chunks for exact 2-pass label/fixup x86-64 code generation. -/
private inductive X64Chunk where
  | raw          (bytes : List Byte)
  | label        (name : String)
  | jmp32        (target : String)
  | jcc32        (cc : X64Cond) (target : String)
  | call32       (target : String)
  | leaRip       (dst : X64Reg) (target : String)
  | guardedDiv64 (isMod isSigned : Bool) (dst : X64Reg) (faultLabel : String)
  | guardedDiv32 (isMod isSigned : Bool) (dst : X64Reg) (faultLabel : String)
  | pcTable      (labels : Array (Option String))

private def X64Chunk.byteSize : X64Chunk → Nat
  | .raw bs                 => bs.length
  | .label _                => 0
  | .jmp32 _                => 5
  | .jcc32 _ _              => 6
  | .call32 _               => 5
  | .leaRip _ _             => 7
  | .guardedDiv64 _ true  _ _ => 45
  | .guardedDiv64 _ false _ _ => 20
  | .guardedDiv32 _ true  _ _ => 37
  | .guardedDiv32 _ false _ _ => 18
  | .pcTable ls             => ls.size * 4

/-- Checked 32-bit signed displacement conversion (rejects overflow instead of truncating). -/
private def toRel32 (delta : Int) (ctx : String) : Except String Int32 :=
  if -2147483648 ≤ delta && delta ≤ 2147483647 then
    .ok (Int32.ofInt delta)
  else
    .error s!"x86-64 rel32 overflow ({delta}) at {ctx}"

/-- Exact 2-pass assembler turning `Array X64Chunk` into executable `ByteArray`. -/
private def assembleChunks (chunks : Array X64Chunk) : Except String ByteArray := do
  -- Pass 1: compute exact byte offset of every label.
  let mut labels : Std.HashMap String Nat := {}
  let mut off : Nat := 0
  for ch in chunks do
    match ch with
    | .label nm => labels := labels.insert nm off
    | _ => off := off + ch.byteSize
  -- Pass 2: materialize certified x86-64 bytes with exact RIP-relative fixups.
  let mut out := ByteArray.emptyWithCapacity off
  let mut cur : Nat := 0
  let pushList (ba : ByteArray) (bs : List Byte) : ByteArray :=
    bs.foldl (fun acc b => acc.push b.toNat.toUInt8) ba
  let resolve (tgt : String) (endOff : Nat) : Except String Int32 := do
    let some tgtOff := labels[tgt]? | throw s!"x86-64 assembler: undefined label '{tgt}'"
    toRel32 ((tgtOff : Int) - (endOff : Int)) tgt
  for ch in chunks do
    let sz := ch.byteSize
    let endOff := cur + sz
    match ch with
    | .raw bs => out := pushList out bs
    | .label _ => pure ()
    | .jmp32 tgt =>
      let rel ← resolve tgt endOff
      out := pushList out (jmpRel32 rel)
    | .jcc32 cc tgt =>
      let rel ← resolve tgt endOff
      out := pushList out (jccRel32 cc rel)
    | .call32 tgt =>
      let rel ← resolve tgt endOff
      out := pushList out (callRel32 rel)
    | .leaRip dst tgt =>
      let rel ← resolve tgt endOff
      out := pushList out (leaRipRel dst rel)
    | .guardedDiv64 isMod isSigned dst faultLbl =>
      let rel ← resolve faultLbl endOff
      out := pushList out (emitGuardedDiv64Core isMod isSigned dst rel)
    | .guardedDiv32 isMod isSigned dst faultLbl =>
      let rel ← resolve faultLbl endOff
      out := pushList out (emitGuardedDiv32Core isMod isSigned dst rel)
    | .pcTable lbls =>
      let tableOff := cur
      for optLbl in lbls do
        match optLbl with
        | none => out := pushList out (le32 0)
        | some nm =>
          let some tgtOff := labels[nm]? | throw s!"x86-64 assembler: undefined pcTable label '{nm}'"
          let rel ← toRel32 ((tgtOff : Int) - (tableOff : Int)) nm
          out := pushList out (le32i rel)
    cur := endOff
  return out

/-- `TrjittNativeCtx.halt_pc` (`[rdi + 0xC0]`). -/
private def haltPcOff : Int32 := 192

/-- `MOV qword [rdi + 0xC0], pc` (`REX.W C7 /0 id`): record the sBPF pc of the halting
    instruction. Every halt writes it before reaching `.epilogue_store` (`compileIrX64` rejects
    programs with `numSlots ≥ 2^31`, so the sign-extended imm32 is the pc itself). -/
private def emitStoreHaltPc (pc : Nat) : List Byte :=
  [rexByte true false false false, 0xC7#8] ++ encodeMemRM 0 rdi haltPcOff ++ le32i (Int32.ofNat pc)

/-- The labels a chunk sequence branches to (used to emit only referenced fault trampolines). -/
private def chunkTargets (cs : Array X64Chunk) : List String :=
  cs.toList.filterMap fun c => match c with
    | .jmp32 t | .jcc32 _ t | .guardedDiv64 _ _ _ t | .guardedDiv32 _ _ _ t => some t
    | _ => none

/-- Emit SysV x86-64 prologue matching `ffi/trjitt_ffi.c` (`rdi = TrjittNativeCtx *ctx`):
    saves callee-saved GPRs, optionally initializes `[rsp+0/8/16]` (`call_depth=0`, `win=0`, `swin=0`),
    loads pinned `r0..r9` and `r15 = cu`, and enters `entryLabel` (falling straight through when adjacent). -/
private def emitPrologue (entryLabel : String) (fallthroughEntry : Bool := false)
    (allocHeader : Bool := true) : Array X64Chunk :=
  let hdr : List Byte :=
    if allocHeader then
      alu32rr .xor rax rax ++ X64Encoder.push64 rax ++ X64Encoder.push64 rax ++ X64Encoder.push64 rax
    else []
  let init : List Byte :=
    X64Encoder.push64 rbx ++ X64Encoder.push64 rbp ++ X64Encoder.push64 r12 ++ X64Encoder.push64 r13 ++ X64Encoder.push64 r14 ++ X64Encoder.push64 r15 ++
    hdr ++
    -- Load sBPF r0..r9 from `[rdi + 0..72]` and `cu` from `[rdi + 88]` (`r10` stays at `[rdi + 80]`).
    mov64rm r8  rdi 0  ++ mov64rm r9  rdi 8  ++ mov64rm r10 rdi 16 ++ mov64rm r11 rdi 24 ++
    mov64rm r12 rdi 32 ++ mov64rm r13 rdi 40 ++ mov64rm r14 rdi 48 ++ mov64rm rbx rdi 56 ++
    mov64rm rbp rdi 64 ++ mov64rm rsi rdi 72 ++ mov64rm r15 rdi 88
  if fallthroughEntry then #[.raw init] else #[.raw init, .jmp32 entryLabel]

/-- Emit shared SysV x86-64 epilogues (all 8 `Sbpf.ExitCode`s + O(1) call-stack unwind).
    Places `.halt_ok` immediately before `.epilogue_store` so normal exit falls straight through. -/
private def emitEpilogues (numSlots : Nat) (hasCalls : Bool := true) (allocHeader : Bool := true) :
    Array X64Chunk :=
  let haltStub (nm : String) (code : ExitCode) : Array X64Chunk :=
    #[.label nm, .raw (mov32ri rax code.toUInt32), .jmp32 ".epilogue_store"]
  let unwind : List Byte :=
    if hasCalls then
      mov64rm rcx rsp 0 ++
      imul64rri32 rcx rcx 72 ++
      alu64rr .add rsp rcx ++
      alu64ri32 .add rsp 24
    else if allocHeader then
      alu64ri32 .add rsp 24
    else []
  let storeAndRet : List Byte :=
    unwind ++
    -- Store pinned `r0..r9`, `cu`, and `exit_code` back into `TrjittNativeCtx`:
    mov64mr rdi 0  r8  ++ mov64mr rdi 8  r9  ++ mov64mr rdi 16 r10 ++ mov64mr rdi 24 r11 ++
    mov64mr rdi 32 r12 ++ mov64mr rdi 40 r13 ++ mov64mr rdi 48 r14 ++ mov64mr rdi 56 rbx ++
    mov64mr rdi 64 rbp ++ mov64mr rdi 72 rsi ++ mov64mr rdi 88 r15 ++ mov32mr rdi 96 rax ++
    -- Restore SysV callee-saved GPRs and return to C harness:
    X64Encoder.pop64 r15 ++ X64Encoder.pop64 r14 ++ X64Encoder.pop64 r13 ++ X64Encoder.pop64 r12 ++ X64Encoder.pop64 rbp ++ X64Encoder.pop64 rbx ++ ret
  haltStub ".halt_ooc"          .outOfCompute ++
  haltStub ".halt_div"          .divByZeroOrOverflow ++
  haltStub ".halt_access"       .accessViolation ++
  haltStub ".halt_call_depth"   .callDepthExceeded ++
  haltStub ".halt_invalid_call" .invalidCallTarget ++
  haltStub ".halt_overrun"      .executionOverrun ++
  haltStub ".halt_syscall"      .syscallAbort ++
  -- Falling off `.text` (every target is `< numSlots`, so the halting pc is `numSlots`) checks
  -- `cu ≤ 0` first and then charges one CU, as `Sbpf.stepInsn` does.
  #[.label ".halt_overrun_check",
    .raw (emitStoreHaltPc numSlots ++ test64rr r15 r15),
    .jcc32 .le ".halt_ooc",
    .raw (alu64ri32 .sub r15 1),
    .jmp32 ".halt_overrun",
    -- Hot normal exit falls directly into `.epilogue_store` with zero jump:
    .label ".halt_ok",
    .raw (alu32rr .xor rax rax),
    .label ".epilogue_store",
    .raw storeAndRet]

/-- Emit overflow-safe single-region check inside `.translate_r`/`.translate_w`.
    On entry: `[rsp + 0] = guest_vaddr`, `rdx = len`.
    On hit: `rcx = region_ptr + (guest_vaddr - baseVaddr)`, pops saved `rax`, returns.
    On miss: jumps to `nextLbl` with `[rsp + 0]` and `rdx` preserved. -/
private def emitRegionCheckWith (loadBase : List Byte) (ptrOff lenOff : Int32) (nextLbl : String) :
    Array X64Chunk :=
  #[.raw (loadBase ++ mov64rm rax rsp 0 ++ alu64rr .sub rax rcx),
    .jcc32 .b nextLbl,
    .raw (mov64rr rcx rax ++ alu64rr .add rcx rdx),
    .jcc32 .b nextLbl,
    .raw (mov64rm rax rdi lenOff ++ alu64rr .cmp rcx rax),
    .jcc32 .a nextLbl,
    .raw (alu64rr .sub rcx rdx ++ mov64rm rax rdi ptrOff ++ alu64rr .add rcx rax ++ X64Encoder.pop64 rax ++ ret),
    .label nextLbl]

private def emitRegionCheck (baseVaddr : UInt64) (ptrOff lenOff : Int32) (nextLbl : String) :
    Array X64Chunk :=
  let loadBase : List Byte :=
    if baseVaddr == 0 then alu32rr .xor rcx rcx else mov64ri rcx baseVaddr
  emitRegionCheckWith loadBase ptrOff lenOff nextLbl

/-- Emit shared 4-region memory translation helpers `.translate_r` and `.translate_w`
    matching `Sbpf.GuestMem.load` / `GuestMem.store` priority (`stack → input → heap → rodata`).
    Reads `ctx->rodata_vaddr` (`[rdi + 168]`) for sBPF `v0..v2` (and `0` for `v3`). -/
private def emitTranslateHelpers (ver : Version) : Array X64Chunk :=
  let loadRoBase : List Byte :=
    if ver.lowerRodataVaddr then alu32rr .xor rcx rcx else mov64rm rcx rdi 168
  -- `.translate_r`: stack -> input -> heap -> rodata -> 0
  #[.label ".translate_r", .raw (X64Encoder.push64 rax)] ++
  emitRegionCheck 0x200000000 120 128 ".tr_r_input" ++
  emitRegionCheck 0x400000000 152 160 ".tr_r_heap" ++
  emitRegionCheck 0x300000000 136 144 ".tr_r_rodata" ++
  emitRegionCheckWith loadRoBase 104 112 ".tr_r_miss" ++
  #[.raw (alu32rr .xor rcx rcx ++ X64Encoder.pop64 rax ++ ret)] ++
  -- `.translate_w`: stack -> input -> heap -> 0 (rodata is read-only!) through the store views
  -- (`*_wptr`, `*_wlen` at `[rdi + 200..240]`; `wlen` is `0` for a read-only region).
  #[.label ".translate_w", .raw (X64Encoder.push64 rax)] ++
  emitRegionCheck 0x200000000 200 208 ".tr_w_input" ++
  emitRegionCheck 0x400000000 232 240 ".tr_w_heap" ++
  emitRegionCheck 0x300000000 216 224 ".tr_w_miss" ++
  #[.raw (alu32rr .xor rcx rcx ++ X64Encoder.pop64 rax ++ ret)] ++
  -- `.check_stack_win` / `.check_stack_win_w`: checks `[rax, rax + rdx)` inside `stack` only
  -- (noWrap64 + stack bounds; the writable variant against `stack_wlen`).
  -- Returns `rcx = stack_ptr + off` on hit, `0` on miss.
  #[.label ".check_stack_win",
    .raw (mov64rr rcx rax ++ alu64rr .add rcx rdx),
    .jcc32 .b ".csw_miss",
    .raw (X64Encoder.push64 rax)] ++
  emitRegionCheck 0x200000000 120 128 ".csw_pop_miss" ++
  #[.raw (alu32rr .xor rcx rcx ++ X64Encoder.pop64 rax ++ ret),
    .label ".csw_miss",
    .raw (alu32rr .xor rcx rcx ++ ret)] ++
  #[.label ".check_stack_win_w",
    .raw (mov64rr rcx rax ++ alu64rr .add rcx rdx),
    .jcc32 .b ".csw_miss",
    .raw (X64Encoder.push64 rax)] ++
  emitRegionCheck 0x200000000 200 208 ".csww_pop_miss" ++
  #[.raw (alu32rr .xor rcx rcx ++ X64Encoder.pop64 rax ++ ret)]

/-- Load guest register `r` (`0..10`) into scratch register `tmp`. -/
private def emitLoadGuest (tmp : X64Reg) (r : Sbpf.Reg) : List Byte :=
  if r == 10 then mov64rm tmp rdi 80 else mov64rr tmp (hostRegOf r)

/-- Store `valReg` into guest register `r` (`0..10`). -/
private def emitStoreGuest (r : Sbpf.Reg) (valReg : X64Reg) : List Byte :=
  if r == 10 then mov64mr rdi 80 valReg
  else if hostRegOf r == valReg then []
  else mov64rr (hostRegOf r) valReg

/-- Emit a direct `[baseReg + disp]` load of width `w` into guest register `dst`. -/
private def emitDirectLoad (w : MemWidth) (dst : Sbpf.Reg) (baseReg : X64Reg) (disp : Int32) :
    List Byte :=
  let dReg := if dst == 10 then rax else hostRegOf dst
  let ld := match w with
    | .b1 => movzx8rm  dReg baseReg disp
    | .b2 => movzx16rm dReg baseReg disp
    | .b4 => mov32rm   dReg baseReg disp
    | .b8 => mov64rm   dReg baseReg disp
  if dst == 10 then ld ++ mov64mr rdi 80 rax else ld

/-- Emit a direct `[baseReg + disp]` store of width `w` from guest register `src`. -/
private def emitDirectStoreReg (w : MemWidth) (baseReg : X64Reg) (disp : Int32) (src : Sbpf.Reg) :
    List Byte :=
  let (prep, sReg) :=
    if src == 10 then (mov64rm rax rdi 80, rax)
    else ([], hostRegOf src)
  let st := match w with
    | .b1 => mov8mr  baseReg disp sReg
    | .b2 => mov16mr baseReg disp sReg
    | .b4 => mov32mr baseReg disp sReg
    | .b8 => mov64mr baseReg disp sReg
  prep ++ st

/-- Emit a direct `[baseReg + disp]` immediate store of width `w` (`sext32To64 imm`). -/
private def emitDirectStoreImm (w : MemWidth) (baseReg : X64Reg) (disp : Int32) (imm : Int32) :
    List Byte :=
  mov64ri32 rax imm ++
  match w with
  | .b1 => mov8mr  baseReg disp rax
  | .b2 => mov16mr baseReg disp rax
  | .b4 => mov32mr baseReg disp rax
  | .b8 => mov64mr baseReg disp rax

/-- Emit a slow-path bounds-checked memory load (`ldx`). -/
private def emitSlowLoad (w : MemWidth) (dst src : Sbpf.Reg) (off : Int16)
    (faultLbl : String) : Array X64Chunk :=
  let prep : List Byte :=
    emitLoadGuest rax src ++
    (if off == 0 then [] else alu64ri32 .add rax (Int32.ofInt off.toInt)) ++
    mov32ri rdx w.bytes.toUInt32
  #[.raw prep,
    .call32 ".translate_r",
    .raw (test64rr rcx rcx),
    .jcc32 .e faultLbl,
    .raw (emitDirectLoad w dst rcx 0)]

/-- Emit a slow-path bounds-checked register store (`stx`). -/
private def emitSlowStoreReg (w : MemWidth) (dst src : Sbpf.Reg) (off : Int16)
    (faultLbl : String) : Array X64Chunk :=
  let prep : List Byte :=
    emitLoadGuest rax dst ++
    (if off == 0 then [] else alu64ri32 .add rax (Int32.ofInt off.toInt)) ++
    mov32ri rdx w.bytes.toUInt32
  #[.raw prep,
    .call32 ".translate_w",
    .raw (test64rr rcx rcx),
    .jcc32 .e faultLbl,
    .raw (emitDirectStoreReg w rcx 0 src)]

/-- Emit a slow-path bounds-checked immediate store (`stImm`). -/
private def emitSlowStoreImm (w : MemWidth) (dst : Sbpf.Reg) (off : Int16) (imm : Int32)
    (faultLbl : String) : Array X64Chunk :=
  let prep : List Byte :=
    emitLoadGuest rax dst ++
    (if off == 0 then [] else alu64ri32 .add rax (Int32.ofInt off.toInt)) ++
    mov32ri rdx w.bytes.toUInt32
  #[.raw prep,
    .call32 ".translate_w",
    .raw (test64rr rcx rcx),
    .jcc32 .e faultLbl,
    .raw (emitDirectStoreImm w rcx 0 imm)]

/-- Emit a single canonical `Sbpf.Insn` (handling ALL 11 guest registers `r0..r10`,
    calling the exact certified single-source emitters whenever `dst < 10, src < 10`). -/
private def emitSbpfInsn (ver : Version) (numSlots : Nat) (pc : Nat) (uid : String)
    (insn : Insn) (pcLabel : Nat → String)
    (faultDiv faultAccess faultDepth faultInvCall faultSyscall : String)
    (hasCalls : Bool := true) : Array X64Chunk :=
  match insn with
  | .alu64Reg op dst src =>
    if isDivOp op then
      let isMod := op == .mod || op == .smod
      let isSigned := op == .sdiv || op == .smod
      if dst < 10 then
        #[.raw (emitLoadGuest rcx src), .guardedDiv64 isMod isSigned (hostRegOf dst) faultDiv]
      else
        -- Defensive fallback if `r10` were ever destination:
        #[.raw (emitLoadGuest rcx src ++ mov64rm rax rdi 80), .jmp32 faultDiv]
    else if dst < 10 && src < 10 then
      #[.raw (emitAlu64RegX64 op (hostRegOf dst) (hostRegOf src))]
    else if dst < 10 then
      -- `src == 10`: load `[rdi+80]` into scratch without clobbering `dst`
      let d := hostRegOf dst
      let bs : List Byte := match op with
        | .add | .sub | .or | .and | .xor | .mov | .mul | .hor64 =>
          mov64rm rcx rdi 80 ++ emitAlu64RegX64 op d rcx
        | .lsh => mov64rm rcx rdi 80 ++ shift64cl .shl d
        | .rsh => mov64rm rcx rdi 80 ++ shift64cl .shr d
        | .arsh => mov64rm rcx rdi 80 ++ shift64cl .sar d
        | .uhmul => mov64rm rcx rdi 80 ++ mov64rr rax d ++ mul64 rcx ++ mov64rr d rdx
        | .shmul => mov64rm rcx rdi 80 ++ mov64rr rax d ++ imul64Wide rcx ++ mov64rr d rdx
        | .neg => neg64 d
        | _ => []
      #[.raw bs]
    else
      -- `dst == 10` (impossible in verified sBPF, handled defensively)
      #[.raw (mov64rm rax rdi 80 ++ emitLoadGuest rcx src ++ emitAlu64RegX64 op rax rcx ++ mov64mr rdi 80 rax)]
  | .alu64Imm op dst imm =>
    if isDivOp op then
      let isMod := op == .mod || op == .smod
      let isSigned := op == .sdiv || op == .smod
      let loadDiv := if !isSigned && ver.enablePqr then mov32ri rcx imm.toUInt32 else mov64ri32 rcx imm
      if dst < 10 then
        #[.raw loadDiv, .guardedDiv64 isMod isSigned (hostRegOf dst) faultDiv]
      else
        #[.jmp32 faultDiv]
    else if dst < 10 then
      #[.raw (emitAlu64ImmX64 ver op (hostRegOf dst) imm)]
    else
      -- sBPF v1/v2 dynamic stack frame bump `add64 r10, imm`!
      #[.raw (mov64rm rax rdi 80 ++ emitAlu64ImmX64 ver op rax imm ++ mov64mr rdi 80 rax)]
  | .alu32Reg op dst src =>
    if op == .uhmul || op == .shmul || op == .hor64 then
      #[.jmp32 faultDiv]
    else if isDivOp op then
      let isMod := op == .mod || op == .smod
      let isSigned := op == .sdiv || op == .smod
      if dst < 10 then
        #[.raw (emitLoadGuest rcx src), .guardedDiv32 isMod isSigned (hostRegOf dst) faultDiv]
      else
        #[.jmp32 faultDiv]
    else if dst < 10 && src < 10 then
      #[.raw (emitAlu32RegX64 ver op (hostRegOf dst) (hostRegOf src))]
    else if dst < 10 then
      let d := hostRegOf dst
      let bs : List Byte := match op with
        | .lsh => mov64rm rcx rdi 80 ++ shift32cl .shl d
        | .rsh => mov64rm rcx rdi 80 ++ shift32cl .shr d
        | .arsh => mov64rm rcx rdi 80 ++ shift32cl .sar d
        | .neg => neg32 d
        | _ => mov64rm rcx rdi 80 ++ emitAlu32RegX64 ver op d rcx
      #[.raw bs]
    else
      #[.raw (mov64rm rax rdi 80 ++ emitLoadGuest rcx src ++ emitAlu32RegX64 ver op rax rcx ++ mov64mr rdi 80 rax)]
  | .alu32Imm op dst imm =>
    if op == .uhmul || op == .shmul || op == .hor64 then
      #[.jmp32 faultDiv]
    else if isDivOp op then
      let isMod := op == .mod || op == .smod
      let isSigned := op == .sdiv || op == .smod
      if dst < 10 then
        #[.raw (mov32ri rcx imm.toUInt32), .guardedDiv32 isMod isSigned (hostRegOf dst) faultDiv]
      else
        #[.jmp32 faultDiv]
    else if dst < 10 then
      #[.raw (emitAlu32ImmX64 ver op (hostRegOf dst) imm)]
    else
      #[.raw (mov64rm rax rdi 80 ++ emitAlu32ImmX64 ver op rax imm ++ mov64mr rdi 80 rax)]
  | .endian k dst =>
    if dst < 10 then #[.raw (emitEndianX64 k (hostRegOf dst))]
    else #[.raw (mov64rm rax rdi 80 ++ emitEndianX64 k rax ++ mov64mr rdi 80 rax)]
  | .lddw dst imm =>
    if dst < 10 then #[.raw (emitLddwX64 (hostRegOf dst) imm)]
    else #[.raw (mov64ri rax imm ++ mov64mr rdi 80 rax)]
  | .ldx w dst src off => emitSlowLoad w dst src off faultAccess
  | .stx w dst src off => emitSlowStoreReg w dst src off faultAccess
  | .stImm w dst off imm => emitSlowStoreImm w dst off imm faultAccess
  | .ja off =>
    let tgt := jumpTargetPc pc off
    #[.jmp32 (if tgt < numSlots then pcLabel tgt else ".halt_overrun_check")]
  | .jcc64Imm cond dst off imm =>
    let tgt := jumpTargetPc pc off
    let tgtLbl := if tgt < numSlots then pcLabel tgt else ".halt_overrun_check"
    let (prep, dReg) := if dst < 10 then ([], hostRegOf dst) else (mov64rm rax rdi 80, rax)
    let cmpBs := match cond with | .set => test64ri32 dReg imm | _ => alu64ri32 .cmp dReg imm
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) tgtLbl]
  | .jcc64Reg cond dst src off =>
    let tgt := jumpTargetPc pc off
    let tgtLbl := if tgt < numSlots then pcLabel tgt else ".halt_overrun_check"
    let (prep, dReg, sReg) :=
      if dst < 10 && src < 10 then ([], hostRegOf dst, hostRegOf src)
      else if dst < 10 then (mov64rm rcx rdi 80, hostRegOf dst, rcx)
      else if src < 10 then (mov64rm rax rdi 80, rax, hostRegOf src)
      else (mov64rm rax rdi 80, rax, rax)
    let cmpBs := match cond with | .set => test64rr dReg sReg | _ => alu64rr .cmp dReg sReg
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) tgtLbl]
  | .jcc32Imm cond dst off imm =>
    let tgt := jumpTargetPc pc off
    let tgtLbl := if tgt < numSlots then pcLabel tgt else ".halt_overrun_check"
    let (prep, dReg) := if dst < 10 then ([], hostRegOf dst) else (mov64rm rax rdi 80, rax)
    let cmpBs := match cond with | .set => test32ri32 dReg imm.toUInt32 | _ => alu32ri32 .cmp dReg imm
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) tgtLbl]
  | .jcc32Reg cond dst src off =>
    let tgt := jumpTargetPc pc off
    let tgtLbl := if tgt < numSlots then pcLabel tgt else ".halt_overrun_check"
    let (prep, dReg, sReg) :=
      if dst < 10 && src < 10 then ([], hostRegOf dst, hostRegOf src)
      else if dst < 10 then (mov64rm rcx rdi 80, hostRegOf dst, rcx)
      else if src < 10 then (mov64rm rax rdi 80, rax, hostRegOf src)
      else (mov64rm rax rdi 80, rax, rax)
    let cmpBs := match cond with | .set => test32rr dReg sReg | _ => alu32rr .cmp dReg sReg
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) tgtLbl]
  | .callImm tgt =>
    let retLbl := s!".ret_{uid}"
    let bump : Int32 :=
      if ver.manualStackFrameBump then 0
      else if ver.stackFrameGaps then 8192
      else 4096
    let nextPc := pc + 1
    let bumpBs : List Byte :=
      if bump == 0 then []
      else mov64rm rcx rdi 80 ++ alu64ri32 .add rcx bump ++ mov64mr rdi 80 rcx
    -- 72-byte frame: push r6(r14), r7(rbx), r8(rbp), r9(rsi), r10, retAddr, swin=0, win=0, depth+1
    #[.raw (mov64rm rax rsp 0 ++ alu64ri32 .cmp rax 63),
      .jcc32 .ae faultDepth,
      .raw (X64Encoder.push64 r14 ++ X64Encoder.push64 rbx ++ X64Encoder.push64 rbp ++ X64Encoder.push64 rsi ++
            mov64rm rcx rdi 80 ++ X64Encoder.push64 rcx),
      .leaRip rcx retLbl,
      .raw (X64Encoder.push64 rcx ++ alu32rr .xor rcx rcx ++ X64Encoder.push64 rcx ++ X64Encoder.push64 rcx ++
            alu64ri32 .add rax 1 ++ X64Encoder.push64 rax ++ bumpBs),
      .jmp32 (if tgt < numSlots then pcLabel tgt else ".halt_overrun_check"),
      .label retLbl,
      .jmp32 (if nextPc < numSlots then pcLabel nextPc else ".halt_overrun_check")]
  | .callSyscall hash =>
    let nextPc := pc + 1
    let flushCtx : List Byte :=
      mov64mr rdi 0  r8  ++ mov64mr rdi 8  r9  ++ mov64mr rdi 16 r10 ++ mov64mr rdi 24 r11 ++
      mov64mr rdi 32 r12 ++ mov64mr rdi 40 r13 ++ mov64mr rdi 48 r14 ++ mov64mr rdi 56 rbx ++
      mov64mr rdi 64 rbp ++ mov64mr rdi 72 rsi ++ mov64mr rdi 88 r15 ++
      mov32mi rdi 96 0 ++ mov32mi rdi 100 hash ++ emitStoreHaltPc pc
    let callC : List Byte :=
      -- Save `ctx` (`rdi`) and `rsp` in SysV callee-saved `rbx`/`rbp`, enforce 16-byte stack alignment,
      -- invoke `int64_t (*trampoline)(TrjittNativeCtx *ctx)` (`call rax` = `FF D0`), then restore.
      mov64rr rbx rdi ++ mov64rr rbp rsp ++ alu64ri32 .and rsp (-16) ++
      [0xFF#8, 0xD0#8] ++
      mov64rr rsp rbp ++ mov64rr rdi rbx
    let reloadCtx : List Byte :=
      mov64rm r8  rdi 0  ++ mov64rm r9  rdi 8  ++ mov64rm r10 rdi 16 ++ mov64rm r11 rdi 24 ++
      mov64rm r12 rdi 32 ++ mov64rm r13 rdi 40 ++ mov64rm r14 rdi 48 ++ mov64rm rbx rdi 56 ++
      mov64rm rbp rdi 64 ++ mov64rm rsi rdi 72 ++ mov64rm r15 rdi 88 ++
      mov32rm rax rdi 96 ++ test32rr rax rax
    #[.raw (mov64rm rax rdi 176 ++ test64rr rax rax),
      .jcc32 .e faultSyscall,
      .raw (flushCtx ++ callC ++ reloadCtx),
      .jcc32 .ne ".epilogue_store",
      .jmp32 (if nextPc < numSlots then pcLabel nextPc else ".halt_overrun_check")]
  | .callReg r =>
    let retLbl := s!".ret_{uid}"
    let bump : Int32 :=
      if ver.manualStackFrameBump then 0
      else if ver.stackFrameGaps then 8192
      else 4096
    let nextPc := pc + 1
    let bumpBs : List Byte :=
      if bump == 0 then []
      else mov64rm rcx rdi 80 ++ alu64ri32 .add rcx bump ++ mov64mr rdi 80 rcx
    #[.raw (emitLoadGuest rax r ++ mov64ri rcx 0x100000000 ++ alu64rr .sub rax rcx),
      .jcc32 .b faultInvCall,
      .raw (test64ri32 rax 7),
      .jcc32 .ne faultInvCall,
      .raw (shift64imm .shr rax 3 ++ mov64ri rcx numSlots.toUInt64 ++ alu64rr .cmp rax rcx),
      .jcc32 .ae faultInvCall,
      .leaRip rcx ".pc_table",
      .raw (shift64imm .shl rax 2 ++ alu64rr .add rax rcx ++
            mov32rm rax rax 0 ++ movsxd rax rax ++ test64rr rax rax),
      .jcc32 .e faultInvCall,
      .raw (alu64rr .add rax rcx ++ mov64rr rdx rax ++
            mov64rm rax rsp 0 ++ alu64ri32 .cmp rax 63),
      .jcc32 .ae faultDepth,
      .raw (X64Encoder.push64 r14 ++ X64Encoder.push64 rbx ++ X64Encoder.push64 rbp ++ X64Encoder.push64 rsi ++
            mov64rm rcx rdi 80 ++ X64Encoder.push64 rcx),
      .leaRip rcx retLbl,
      .raw (X64Encoder.push64 rcx ++ alu32rr .xor rcx rcx ++ X64Encoder.push64 rcx ++ X64Encoder.push64 rcx ++
            alu64ri32 .add rax 1 ++ X64Encoder.push64 rax ++ bumpBs ++ jmpReg rdx),
      .label retLbl,
      .jmp32 (if nextPc < numSlots then pcLabel nextPc else ".halt_overrun_check")]
  | .exit =>
    if !hasCalls then
      #[.raw (emitStoreHaltPc pc), .jmp32 ".halt_ok"]
    else
      #[.raw (emitStoreHaltPc pc ++ mov64rm rax rsp 0 ++ test64rr rax rax),
        .jcc32 .e ".halt_ok",
        .raw (alu64ri32 .add rsp 24 ++ X64Encoder.pop64 rax ++
              X64Encoder.pop64 rcx ++ mov64mr rdi 80 rcx ++
              X64Encoder.pop64 rsi ++ X64Encoder.pop64 rbp ++ X64Encoder.pop64 rbx ++ X64Encoder.pop64 r14 ++
              jmpReg rax)]

/-- Emit a per-op fault trampoline: records the halting `pc` and adds `refund` back to `r15`
    (the CUs the fast path deducted for the rest of the block) before halting. -/
private def emitFaultTrampoline (lbl : String) (pc refund : Nat) (haltLbl : String) : Array X64Chunk :=
  let refundBs := if refund == 0 then [] else alu64ri32 .add r15 (Int32.ofInt refund)
  #[.label lbl, .raw (emitStoreHaltPc pc ++ refundBs), .jmp32 haltLbl]

/-- Fast-path fault trampolines for the per-op labels `cs` actually branches to. -/
private def emitOpTrampolines (cs : Array X64Chunk) (pc refund : Nat)
    (lbls : List (String × String)) : Array X64Chunk :=
  let tgts := chunkTargets cs
  lbls.foldl (fun acc (lbl, haltLbl) =>
    if tgts.contains lbl then acc ++ emitFaultTrampoline lbl pc refund haltLbl else acc) #[]

/-- Compile a `Trjitt.Sbpf.VerifiedProgram` directly to native SysV Linux x86-64 machine code
    (`void (*)(TrjittNativeCtx *ctx)`, `rdi = ctx`) with per-block CU metering, exact early-fault
    CU refund, cold slow-path OOC fallback, `#DE`-free guarded division, 4-region memory bounds
    checking, and depth-64 internal calls. -/
def compileSbpfX64 (prog : VerifiedProgram) : Except String ByteArray := do
  if prog.numSlots ≥ 2147483648 then throw "x86-64: numSlots ≥ 2^31 (halt pc must fit an imm32)"
  let pcLbl (pc : Nat) : String := s!".pc_{pc}"
  let slowPcLbl (pc : Nat) : String := s!".slow_pc_{pc}"
  let hasCalls : Bool := prog.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false
  let firstIsEntry : Bool :=
    match prog.blocks[0]? with
    | some b0 => b0.startPc == prog.entryPc
    | none    => false
  let mut chunks : Array X64Chunk := emitPrologue (pcLbl prog.entryPc) firstIsEntry hasCalls
  let mut coldChunks : Array X64Chunk := #[]
  let mut pcTableLabels : Array (Option String) := Array.replicate prog.numSlots none
  for bIdx in [0:prog.blocks.size] do
    let blk := prog.blocks[bIdx]!
    -- Collect `(pc, insn)` pairs in this basic block.
    let mut bInsns : Array (Nat × Insn) := #[]
    let mut cur := blk.startPc
    while cur < blk.endPc do
      match prog.insns[cur]! with
      | none => cur := cur + 1
      | some insn =>
        bInsns := bInsns.push (cur, insn)
        cur := cur + insn.slots
    let K := bInsns.size
    let slowBlkLbl := s!".slow_blk_{bIdx}"
    -- Record PC table entries (leaders use fast entry; interior PCs use exact slow-path PC label).
    for j in [0:K] do
      let (ipc, _) := bInsns[j]!
      pcTableLabels := pcTableLabels.set! ipc (some (if j == 0 then pcLbl ipc else slowPcLbl ipc))
    -- Fast path block entry: deduct `K` CUs up front if `r15 ≥ K`, else jump to cold slow path.
    chunks := chunks.push (.label (pcLbl blk.startPc))
    if K > 0 then
      chunks := chunks.push (.raw (alu64ri32 .cmp r15 (Int32.ofInt K)))
      chunks := chunks.push (.jcc32 .l slowBlkLbl)
      chunks := chunks.push (.raw (alu64ri32 .sub r15 (Int32.ofInt K)))
    else
      chunks := chunks.push (.raw (emitStoreHaltPc blk.startPc ++ test64rr r15 r15))
      chunks := chunks.push (.jcc32 .le ".halt_ooc")
    for j in [0:K] do
      let (ipc, insn) := bInsns[j]!
      let refund := K - (j + 1)
      let mkTramp (tag : String) : String := s!".rf_{bIdx}_{j}_{tag}"
      let fDiv     := mkTramp "div"
      let fAcc     := mkTramp "acc"
      let fDepth   := mkTramp "depth"
      let fInvCall := mkTramp "inv"
      let fSys     := mkTramp "sys"
      let cs := emitSbpfInsn prog.version prog.numSlots ipc s!"f_{bIdx}_{j}" insn
        pcLbl fDiv fAcc fDepth fInvCall fSys hasCalls
      chunks := chunks ++ cs
      coldChunks := coldChunks ++ emitOpTrampolines cs ipc refund
          [(fDiv, ".halt_div"), (fAcc, ".halt_access"), (fDepth, ".halt_call_depth"),
           (fInvCall, ".halt_invalid_call"), (fSys, ".halt_syscall")]
    -- Fallthrough after block (elide jump when next hot block starts at `blk.endPc`):
    let needsFallthrough := match bInsns.back? with
      | some (_, .ja _) | some (_, .exit) | some (_, .callImm _) | some (_, .callReg _) | some (_, .callSyscall _) => false
      | _ => true
    let nextStartsAtEnd : Bool :=
      match prog.blocks[bIdx + 1]? with
      | some nb => blk.endPc < prog.numSlots && nb.startPc == blk.endPc
      | none    => false
    if needsFallthrough && !nextStartsAtEnd then
      chunks := chunks.push (.jmp32 (if blk.endPc < prog.numSlots then pcLbl blk.endPc else ".halt_overrun_check"))
    -- Cold slow path (per-instruction `cu ≤ 0` check + `cu -= 1` for bit-exact mid-block OOC!):
    coldChunks := coldChunks.push (.label slowBlkLbl)
    for j in [0:K] do
      let (ipc, insn) := bInsns[j]!
      coldChunks := coldChunks.push (.label (slowPcLbl ipc))
      -- Slow path: record the pc up front, so its faults branch to the shared halts directly.
      coldChunks := coldChunks.push (.raw (emitStoreHaltPc ipc ++ test64rr r15 r15))
      coldChunks := coldChunks.push (.jcc32 .le ".halt_ooc")
      coldChunks := coldChunks.push (.raw (alu64ri32 .sub r15 1))
      coldChunks := coldChunks ++ emitSbpfInsn prog.version prog.numSlots ipc s!"s_{bIdx}_{j}" insn
        pcLbl ".halt_div" ".halt_access" ".halt_call_depth" ".halt_invalid_call" ".halt_syscall" hasCalls
    if needsFallthrough then
      coldChunks := coldChunks.push (.jmp32 (if blk.endPc < prog.numSlots then pcLbl blk.endPc else ".halt_overrun_check"))
  chunks := chunks ++ emitEpilogues prog.numSlots hasCalls hasCalls ++ coldChunks ++
    emitTranslateHelpers prog.version
  chunks := chunks.push (.label ".pc_table")
  chunks := chunks.push (.pcTable pcTableLabels)
  assembleChunks chunks

/-- Convenience total wrapper returning `ByteArray.empty` on error (for `DiffFuzz`/`Bench`). -/
def compileSbpfX64Bytes (prog : VerifiedProgram) : ByteArray :=
  match compileSbpfX64 prog with
  | .ok ba   => ba
  | .error _ => ByteArray.empty

/-! ### Optimized Meter-Exact IR Backend (`compileIrX64`) -/

/-- Whether an `IrOp` terminates an IR basic block. -/
private def irOpIsTerminator : IrOp → Bool
  | .sbpf insn          => insn.isBlockTerminator
  | .fusedCmpBranch _ _ => true
  | _                   => false

/-- Slot width of an `IrOp`. -/
private def irOpSlots : IrOp → Nat
  | .sbpf insn          => insn.slots
  | .fusedCmpBranch _ _ => 2
  | _                   => 1

/-- Register mutated by an `IrOp` (for static live-window invalidation matching `IrState.setReg`). -/
private def irOpWrittenReg : IrOp → Option Sbpf.Reg
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
  | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
  | .sbpf (.endian _ dst)     | .sbpf (.lddw dst _)
  | .sbpf (.ldx _ dst _ _)    => some dst
  | .checkedWindow _ _ _ _ (.load _ dst _ _) => some dst
  | .fastMemLoad _ dst _ _    => some dst
  | .fastStackLoad _ dst _    => some dst
  | .frameBump _ _ _ _        => some 10
  | _                         => none

/-- Emit a `Peephole.FusedBranch` directly on x86-64 without materializing the dead temp!
    Elides the trailing fallthrough jump when `ft` is the immediately adjacent next block. -/
private def emitFusedBranch (ver : Version) (numSlots : Nat) (fb : FusedBranch)
    (pcLabel : Nat → String) (faultDiv : String) (nextStartPc? : Option Nat := none) : Array X64Chunk :=
  let lblOf (pc : Nat) := if pc < numSlots then pcLabel pc else ".halt_overrun_check"
  let tailOf (ft : Nat) : Array X64Chunk :=
    if ft < numSlots && nextStartPc? == some ft then #[] else #[.jmp32 (lblOf ft)]
  let emitCmpJump64Reg (cond : JmpCond) (aReg bReg : X64Reg) (tgt ft : Nat) : Array X64Chunk :=
    let cmpBs := match cond with | .set => test64rr aReg bReg | _ => alu64rr .cmp aReg bReg
    #[.raw cmpBs, .jcc32 (jmpCondToX64 cond) (lblOf tgt)] ++ tailOf ft
  let emitCmpJump64Imm (cond : JmpCond) (aReg : X64Reg) (imm : Int32) (tgt ft : Nat) : Array X64Chunk :=
    let cmpBs := match cond with | .set => test64ri32 aReg imm | _ => alu64ri32 .cmp aReg imm
    #[.raw cmpBs, .jcc32 (jmpCondToX64 cond) (lblOf tgt)] ++ tailOf ft
  match fb with
  | .movJcc64Imm cond src tgt ft imm =>
    let (prep, r) := if src < 10 then ([], hostRegOf src) else (mov64rm rax rdi 80, rax)
    #[.raw prep] ++ emitCmpJump64Imm cond r imm tgt ft
  | .movJcc64Reg cond lhs rhs tgt ft =>
    let (prep, lR, rR) :=
      if lhs < 10 && rhs < 10 then ([], hostRegOf lhs, hostRegOf rhs)
      else if lhs < 10 then (mov64rm rcx rdi 80, hostRegOf lhs, rcx)
      else if rhs < 10 then (mov64rm rax rdi 80, rax, hostRegOf rhs)
      else (mov64rm rax rdi 80, rax, rax)
    #[.raw prep] ++ emitCmpJump64Reg cond lR rR tgt ft
  | .movJcc32Imm cond src tgt ft imm =>
    let (prep, r) := if src < 10 then ([], hostRegOf src) else (mov64rm rax rdi 80, rax)
    let cmpBs := match cond with | .set => test32ri32 r imm.toUInt32 | _ => alu32ri32 .cmp r imm
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) (lblOf tgt)] ++ tailOf ft
  | .movJcc32Reg cond lhs rhs tgt ft =>
    let (prep, lR, rR) :=
      if lhs < 10 && rhs < 10 then ([], hostRegOf lhs, hostRegOf rhs)
      else if lhs < 10 then (mov64rm rcx rdi 80, hostRegOf lhs, rcx)
      else if rhs < 10 then (mov64rm rax rdi 80, rax, hostRegOf rhs)
      else (mov64rm rax rdi 80, rax, rax)
    let cmpBs := match cond with | .set => test32rr lR rR | _ => alu32rr .cmp lR rR
    #[.raw (prep ++ cmpBs), .jcc32 (jmpCondToX64 cond) (lblOf tgt)] ++ tailOf ft
  | .aluImmJcc64Imm op lhs aluImm cond tgt ft cmpImm =>
    if isDivOp op then #[.jmp32 faultDiv]
    else
      let bs := emitLoadGuest rdx lhs ++ emitAlu64ImmX64 ver op rdx aluImm
      #[.raw bs] ++ emitCmpJump64Imm cond rdx cmpImm tgt ft
  | .aluRegJcc64Imm op lhs rhs cond tgt ft cmpImm =>
    if isDivOp op then #[.jmp32 faultDiv]
    else
      let bs :=
        if rhs < 10 then emitLoadGuest rdx lhs ++ emitAlu64RegX64 op rdx (hostRegOf rhs)
        else emitLoadGuest rdx lhs ++ mov64rm rcx rdi 80 ++
          (match op with
           | .lsh => shift64cl .shl rdx | .rsh => shift64cl .shr rdx | .arsh => shift64cl .sar rdx
           | .uhmul => mov64rr rax rdx ++ mul64 rcx
           | .shmul => mov64rr rax rdx ++ imul64Wide rcx
           | _ => emitAlu64RegX64 op rdx rcx)
      #[.raw bs] ++ emitCmpJump64Imm cond rdx cmpImm tgt ft
  | .aluImmJcc64Reg op lhs aluImm cond rhs tgt ft =>
    if isDivOp op then #[.jmp32 faultDiv]
    else
      let bs := emitLoadGuest rdx lhs ++ emitAlu64ImmX64 ver op rdx aluImm
      let (prepR, rR) := if rhs < 10 then ([], hostRegOf rhs) else (mov64rm rcx rdi 80, rcx)
      #[.raw (bs ++ prepR)] ++ emitCmpJump64Reg cond rdx rR tgt ft
  | .aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt ft =>
    if isDivOp op then #[.jmp32 faultDiv]
    else
      let bs :=
        if rhs1 < 10 then emitLoadGuest rdx lhs ++ emitAlu64RegX64 op rdx (hostRegOf rhs1)
        else emitLoadGuest rdx lhs ++ mov64rm rcx rdi 80 ++
          (match op with
           | .lsh => shift64cl .shl rdx | .rsh => shift64cl .shr rdx | .arsh => shift64cl .sar rdx
           | .uhmul => mov64rr rax rdx ++ mul64 rcx
           | .shmul => mov64rr rax rdx ++ imul64Wide rcx
           | _ => emitAlu64RegX64 op rdx rcx)
      let (prepR, rR) := if rhs2 < 10 then ([], hostRegOf rhs2) else (mov64rm rcx rdi 80, rcx)
      #[.raw (bs ++ prepR)] ++ emitCmpJump64Reg cond rdx rR tgt ft

/-- Static live-window metadata tracked within a basic block for `compileIrX64`. -/
private structure ActiveWin where
  baseReg  : Sbpf.Reg
  minOff   : Int
  span     : Nat
  writable : Bool

/-- Static live-stack-window metadata tracked within a basic block for `compileIrX64`. -/
private structure ActiveStackWin where
  minOff   : Int
  span     : Nat
  writable : Bool

/-- Tracks whether scratch `rcx` already holds `[rsp+8]` (`.win`) or `[rsp+16]` (`.swin`)
    to eliminate store-to-load forwarding stalls and redundant stack reloads across hot ops. -/
private inductive RcxCache where
  | none
  | win
  | swin
  deriving BEq

/-- Conservative check that `emitSbpfInsn` does not clobber `rcx`. -/
private def insnPreservesRcx : Insn → Bool
  | .alu64Reg op dst src =>
    dst < 10 && src < 10 && !isDivOp op && op != .lsh && op != .rsh && op != .arsh
  | .alu64Imm op dst _ =>
    dst < 10 && !isDivOp op && op != .uhmul && op != .shmul
  | .alu32Reg op dst src =>
    dst < 10 && src < 10 && !isDivOp op && op != .lsh && op != .rsh && op != .arsh &&
    op != .uhmul && op != .shmul && op != .hor64
  | .alu32Imm op dst _ =>
    dst < 10 && !isDivOp op && op != .uhmul && op != .shmul && op != .hor64
  | .endian _ dst | .lddw dst _ => dst < 10
  | _ => false

/-- Emit a single `IrOp` on x86-64 using cached `rcx` / `[rsp + 8]` (`LiveWindow`) and
    `[rsp + 16]` (`LiveStackWindow`) single-instruction fast paths with out-of-line cold slow-path stubs!
    Returns `(hotChunks, coldChunks, win', swin', rcxCache')`. -/
private def emitIrOp (ver : Version) (numSlots : Nat) (pc : Nat) (uid : String) (op : IrOp)
    (win? : Option ActiveWin) (swin? : Option ActiveStackWin) (rcxC : RcxCache)
    (pcLabel : Nat → String)
    (faultDiv faultAccess faultDepth faultInvCall faultSyscall : String)
    (hasCalls : Bool := true) (nextStartPc? : Option Nat := none) :
    Array X64Chunk × Array X64Chunk × Option ActiveWin × Option ActiveStackWin × RcxCache :=
  let updateWins (w0 : Option ActiveWin) (sw0 : Option ActiveStackWin) (rc0 : RcxCache) :
      Option ActiveWin × Option ActiveStackWin × RcxCache :=
    match irOpWrittenReg op with
    | none => (w0, sw0, rc0)
    | some d =>
      let killW := match w0 with | some aw => aw.baseReg == d | none => false
      let w1 := if killW then none else w0
      let sw1 := if d == 10 then none else sw0
      let rc1 :=
        if killW && rc0 == .win then .none
        else if d == 10 && rc0 == .swin then .none
        else rc0
      (w1, sw1, rc1)
  let emitFastMem (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (isStore : Bool)
      (aw? : Option ActiveWin) (rcIn : RcxCache)
      (directEmit : Int32 → List Byte) (slowEmit : Array X64Chunk) :
      Array X64Chunk × Array X64Chunk × RcxCache :=
    match aw? with
    | some aw =>
      let delta : Int := off.toInt - aw.minOff
      if base == aw.baseReg && (!isStore || aw.writable) &&
         aw.minOff ≤ off.toInt && off.toInt + (w.bytes.toNat : Int) ≤ aw.minOff + (aw.span : Int) &&
         -2147483648 ≤ delta && delta ≤ 2147483647 then
        let slowLbl := s!".fm_slow_{uid}"
        let doneLbl := s!".fm_done_{uid}"
        let loadRcx := if rcIn == .win then [] else mov64rm rcx rsp 8
        let hot : Array X64Chunk :=
          #[.raw (loadRcx ++ test64rr rcx rcx),
            .jcc32 .e slowLbl,
            .raw (directEmit (Int32.ofInt delta)),
            .label doneLbl]
        -- On slow path, `[rsp+8] == 0`; clear `rcx = 0` before returning so `rcx == [rsp+8]` on both paths!
        let cold : Array X64Chunk :=
          #[.label slowLbl] ++ slowEmit ++ #[.raw (alu32rr .xor rcx rcx), .jmp32 doneLbl]
        (hot, cold, .win)
      else
        (slowEmit, #[], .none)
    | none => (slowEmit, #[], .none)
  let emitFastStack (w : MemWidth) (off : Int16) (isStore : Bool)
      (sw? : Option ActiveStackWin) (rcIn : RcxCache)
      (directEmit : Int32 → List Byte) (slowEmit : Array X64Chunk) :
      Array X64Chunk × Array X64Chunk × RcxCache :=
    match sw? with
    | some sw =>
      let delta : Int := off.toInt - sw.minOff
      if (!isStore || sw.writable) &&
         sw.minOff ≤ off.toInt && off.toInt + (w.bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int) &&
         -2147483648 ≤ delta && delta ≤ 2147483647 then
        let slowLbl := s!".fs_slow_{uid}"
        let doneLbl := s!".fs_done_{uid}"
        let loadRcx := if rcIn == .swin then [] else mov64rm rcx rsp 16
        let hot : Array X64Chunk :=
          #[.raw (loadRcx ++ test64rr rcx rcx),
            .jcc32 .e slowLbl,
            .raw (directEmit (Int32.ofInt delta)),
            .label doneLbl]
        let cold : Array X64Chunk :=
          #[.label slowLbl] ++ slowEmit ++ #[.raw (alu32rr .xor rcx rcx), .jmp32 doneLbl]
        (hot, cold, .swin)
      else
        (slowEmit, #[], .none)
    | none => (slowEmit, #[], .none)
  match op with
  | .sbpf insn =>
    let cs := emitSbpfInsn ver numSlots pc uid insn pcLabel faultDiv faultAccess faultDepth faultInvCall faultSyscall hasCalls
    let rcNext := if insnPreservesRcx insn then rcxC else .none
    let (w1, sw1, rc1) := if insn.isBlockTerminator then (none, none, .none) else updateWins win? swin? rcNext
    (cs, #[], w1, sw1, rc1)
  | .nop _ =>
    -- Zero machine bytes emitted (CU cost is already folded into per-block metering)!
    (#[], #[], win?, swin?, rcxC)
  | .fusedCmpBranch fb _ =>
    (emitFusedBranch ver numSlots fb pcLabel faultDiv nextStartPc?, #[], none, none, .none)
  | .checkedWindow base minOff span writable body =>
    let missLbl := s!".cw_miss_{uid}"
    let storeLbl := s!".cw_store_{uid}"
    let canFit := -2147483648 ≤ minOff && minOff ≤ 2147483647 && span < 2147483648
    let (setupHot, setupCold) : Array X64Chunk × Array X64Chunk :=
      if canFit then
        let addMin := if minOff == 0 then [] else alu64ri32 .add rax (Int32.ofInt minOff)
        (#[.raw (emitLoadGuest rax base ++ addMin ++ mov32ri rdx span.toUInt32 ++
                 mov64rr rcx rax ++ alu64rr .add rcx rdx),
           .jcc32 .b missLbl,
           .call32 (if writable then ".translate_w" else ".translate_r"),
           .label storeLbl,
           .raw (mov64mr rsp 8 rcx)],
         #[.label missLbl,
           .raw (alu32rr .xor rcx rcx),
           .jmp32 storeLbl])
      else
        (#[.raw (alu32rr .xor rcx rcx ++ mov64mr rsp 8 rcx)], #[])
    let aw? := if canFit then some { baseReg := base, minOff, span, writable } else none
    let rcAfterSetup := if canFit then RcxCache.win else RcxCache.none
    let (bodyHot, bodyCold, rcAfterBody) := match body with
      | .load w dst b off =>
        emitFastMem w b off false aw? rcAfterSetup (emitDirectLoad w dst rcx) (emitSlowLoad w dst b off faultAccess)
      | .storeReg w b src off =>
        emitFastMem w b off true aw? rcAfterSetup (fun d => emitDirectStoreReg w rcx d src) (emitSlowStoreReg w b src off faultAccess)
      | .storeImm w b off imm =>
        emitFastMem w b off true aw? rcAfterSetup (fun d => emitDirectStoreImm w rcx d imm) (emitSlowStoreImm w b off imm faultAccess)
    let (w1, sw1, rc1) := updateWins aw? swin? rcAfterBody
    (setupHot ++ bodyHot, setupCold ++ bodyCold, w1, sw1, rc1)
  | .fastMemLoad w dst base off =>
    let (hot, cold, rcB) := emitFastMem w base off false win? rcxC (emitDirectLoad w dst rcx) (emitSlowLoad w dst base off faultAccess)
    let (w1, sw1, rc1) := updateWins win? swin? rcB
    (hot, cold, w1, sw1, rc1)
  | .fastMemStoreReg w base src off =>
    let (hot, cold, rcB) := emitFastMem w base off true win? rcxC (fun d => emitDirectStoreReg w rcx d src) (emitSlowStoreReg w base src off faultAccess)
    (hot, cold, win?, swin?, rcB)
  | .fastMemStoreImm w base off imm =>
    let (hot, cold, rcB) := emitFastMem w base off true win? rcxC (fun d => emitDirectStoreImm w rcx d imm) (emitSlowStoreImm w base off imm faultAccess)
    (hot, cold, win?, swin?, rcB)
  | .frameBump delta minOff span writable =>
    let canFit := -2147483648 ≤ minOff && minOff ≤ 2147483647 && span < 2147483648
    let bumpBs : List Byte :=
      mov64rm rax rdi 80 ++ alu64ri32 .add rax delta ++ mov64mr rdi 80 rax
    let setup : Array X64Chunk :=
      if canFit then
        let addMin := if minOff == 0 then [] else alu64ri32 .add rax (Int32.ofInt minOff)
        #[.raw (bumpBs ++ addMin ++ mov32ri rdx span.toUInt32),
          .call32 (if writable then ".check_stack_win_w" else ".check_stack_win"),
          .raw (mov64mr rsp 16 rcx)]
      else
        #[.raw (bumpBs ++ alu32rr .xor rcx rcx ++ mov64mr rsp 16 rcx)]
    let w1 := match win? with | some aw => if aw.baseReg == 10 then none else some aw | none => none
    let sw1 := if canFit then some { minOff, span, writable } else none
    let rc1 := if canFit then RcxCache.swin else RcxCache.none
    (setup, #[], w1, sw1, rc1)
  | .fastStackLoad w dst off =>
    let (hot, cold, rcB) := emitFastStack w off false swin? rcxC (emitDirectLoad w dst rcx) (emitSlowLoad w dst 10 off faultAccess)
    let (w1, sw1, rc1) := updateWins win? swin? rcB
    (hot, cold, w1, sw1, rc1)
  | .fastStackStoreReg w src off =>
    let (hot, cold, rcB) := emitFastStack w off true swin? rcxC (fun d => emitDirectStoreReg w rcx d src) (emitSlowStoreReg w 10 src off faultAccess)
    (hot, cold, win?, swin?, rcB)
  | .fastStackStoreImm w off imm =>
    let (hot, cold, rcB) := emitFastStack w off true swin? rcxC (fun d => emitDirectStoreImm w rcx d imm) (emitSlowStoreImm w 10 off imm faultAccess)
    (hot, cold, win?, swin?, rcB)

/-- Compile a universally verified meter-exact `Trjitt.Pass.Ir.IrProg` (output of `optimizeSbpf`)
    to native SysV Linux x86-64 machine code (`void (*)(TrjittNativeCtx *ctx)`, `rdi = ctx`),
    exploiting `WindowedRce` (`rcx` / `[rsp + 8]` cached host pointer), `DynamicFrame` (`rcx` / `[rsp + 16]`
    cached stack pointer), `Peephole` (`nop` elimination & fused compare-and-branch), and cold-code splitting! -/
def compileIrX64 (prog : IrProg) : Except String ByteArray := do
  if prog.numSlots ≥ 2147483648 then throw "x86-64: numSlots ≥ 2^31 (halt pc must fit an imm32)"
  let pcLbl (pc : Nat) : String := s!".pc_{pc}"
  let slowPcLbl (pc : Nat) : String := s!".slow_pc_{pc}"
  -- Partition `prog.ops` into contiguous IR basic blocks respecting `isLeader` and `fusedCmpBranch` 2-slot jumps.
  let mut irBlocks : Array (Nat × Nat × Array (Nat × IrOp)) := #[]
  let mut hasCalls : Bool := false
  let mut usesWin : Bool := false
  let mut cur : Nat := 0
  while cur < prog.numSlots do
    match prog.ops[cur]! with
    | none => cur := cur + 1
    | some _ =>
      let startPc := cur
      let mut ops : Array (Nat × IrOp) := #[]
      let mut stop := false
      while cur < prog.numSlots && !stop do
        match prog.ops[cur]! with
        | none => cur := cur + 1
        | some op =>
          match op with
          | .sbpf (.callImm _) | .sbpf (.callReg _) => hasCalls := true
          | .checkedWindow _ _ _ _ _ | .frameBump _ _ _ _
          | .fastMemLoad _ _ _ _ | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _
          | .fastStackLoad _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => usesWin := true
          | _ => pure ()
          ops := ops.push (cur, op)
          let shadowedLeader :=
            match op with
            | .fusedCmpBranch _ _ =>
              cur + 1 < prog.numSlots && prog.isLeader[cur + 1]! && prog.ops[cur + 1]!.isSome
            | _ => false
          let nextCur := if shadowedLeader then cur + 1 else cur + irOpSlots op
          cur := nextCur
          if irOpIsTerminator op then
            stop := true
          else if cur < prog.numSlots && prog.isLeader[cur]! then
            stop := true
      irBlocks := irBlocks.push (startPc, cur, ops)
  let allocHeader : Bool := hasCalls || usesWin
  let firstIsEntry : Bool :=
    match irBlocks[0]? with
    | some (s0, _, _) => s0 == prog.entryPc
    | none            => false
  let mut chunks : Array X64Chunk := emitPrologue (pcLbl prog.entryPc) firstIsEntry allocHeader
  let mut coldChunks : Array X64Chunk := #[]
  let mut pcTableLabels : Array (Option String) := Array.replicate prog.numSlots none
  for bIdx in [0:irBlocks.size] do
    let (startPc, endPc, bOps) := irBlocks[bIdx]!
    let nextStartPc? : Option Nat :=
      match irBlocks[bIdx + 1]? with
      | some (ns, _, _) => some ns
      | none            => none
    let K : Nat := bOps.foldl (fun acc (_, op) => acc + op.cuCost) 0
    let slowBlkLbl := s!".slow_blk_{bIdx}"
    for j in [0:bOps.size] do
      let (ipc, _) := bOps[j]!
      pcTableLabels := pcTableLabels.set! ipc (some (if j == 0 then pcLbl ipc else slowPcLbl ipc))
    -- Fast path: single per-block CU check & deduction.
    chunks := chunks.push (.label (pcLbl startPc))
    if K > 0 then
      chunks := chunks.push (.raw (alu64ri32 .cmp r15 (Int32.ofInt K)))
      chunks := chunks.push (.jcc32 .l slowBlkLbl)
      chunks := chunks.push (.raw (alu64ri32 .sub r15 (Int32.ofInt K)))
    else
      chunks := chunks.push (.raw (emitStoreHaltPc startPc ++ test64rr r15 r15))
      chunks := chunks.push (.jcc32 .le ".halt_ooc")
    let mut win? : Option ActiveWin := none
    let mut swin? : Option ActiveStackWin := none
    let mut rcxC : RcxCache := .none
    let mut cumCu : Nat := 0
    for j in [0:bOps.size] do
      let (ipc, op) := bOps[j]!
      -- On `fusedCmpBranch`, if it ever faulted on step 1, 1 CU was consumed; for all other ops, `op.cuCost` CUs.
      let faultCu := match op with | .fusedCmpBranch _ _ => cumCu + 1 | _ => cumCu + op.cuCost
      let refund := K - faultCu
      cumCu := cumCu + op.cuCost
      let mkTramp (tag : String) : String := s!".rf_{bIdx}_{j}_{tag}"
      let fDiv     := mkTramp "div"
      let fAcc     := mkTramp "acc"
      let fDepth   := mkTramp "depth"
      let fInvCall := mkTramp "inv"
      let fSys     := mkTramp "sys"
      let isLast := j + 1 == bOps.size
      let (cs, coldOp, w1, sw1, rc1) := emitIrOp prog.version prog.numSlots ipc s!"f_{bIdx}_{j}" op win? swin? rcxC
        pcLbl fDiv fAcc fDepth fInvCall fSys hasCalls (if isLast then nextStartPc? else none)
      chunks := chunks ++ cs
      coldChunks := coldChunks ++ coldOp ++ emitOpTrampolines (cs ++ coldOp) ipc refund
          [(fDiv, ".halt_div"), (fAcc, ".halt_access"), (fDepth, ".halt_call_depth"),
           (fInvCall, ".halt_invalid_call"), (fSys, ".halt_syscall")]
      win? := w1
      swin? := sw1
      rcxC := rc1
    let needsFallthrough := match bOps.back? with
      | some (_, .sbpf (.ja _)) | some (_, .sbpf .exit) | some (_, .sbpf (.callImm _))
      | some (_, .sbpf (.callReg _)) | some (_, .sbpf (.callSyscall _))
      | some (_, .fusedCmpBranch _ _) => false
      | _ => true
    let nextStartsAtEnd : Bool := endPc < prog.numSlots && nextStartPc? == some endPc
    if needsFallthrough && !nextStartsAtEnd then
      chunks := chunks.push (.jmp32 (if endPc < prog.numSlots then pcLbl endPc else ".halt_overrun_check"))
    -- Cold slow path (exact per-op CU checks matching `Ir.stepIr`, including 2-step `fusedCmpBranch` OOC!).
    coldChunks := coldChunks.push (.label slowBlkLbl)
    let mut sWin? : Option ActiveWin := none
    let mut sSwin? : Option ActiveStackWin := none
    let mut sExtraCold : Array X64Chunk := #[]
    for j in [0:bOps.size] do
      let (ipc, op) := bOps[j]!
      coldChunks := coldChunks.push (.label (slowPcLbl ipc))
      match op with
      | .nop cost =>
        coldChunks := coldChunks.push (.raw (emitStoreHaltPc ipc ++ test64rr r15 r15))
        coldChunks := coldChunks.push (.jcc32 .le ".halt_ooc")
        coldChunks := coldChunks.push (.raw (alu64ri32 .sub r15 (Int32.ofInt cost)))
      | .fusedCmpBranch fb _ =>
        -- Exact match with `Ir.stepIr`: deduct 1 CU, check `cu ≤ 0`, deduct 2nd CU, branch!
        -- The second check halts at the branch's pc (`ipc + 1`); a fault halts at `ipc`.
        coldChunks := coldChunks.push (.raw (emitStoreHaltPc ipc ++ test64rr r15 r15))
        coldChunks := coldChunks.push (.jcc32 .le ".halt_ooc")
        coldChunks := coldChunks.push (.raw (alu64ri32 .sub r15 1 ++ emitStoreHaltPc (ipc + 1) ++
          test64rr r15 r15))
        coldChunks := coldChunks.push (.jcc32 .le ".halt_ooc")
        coldChunks := coldChunks.push (.raw (alu64ri32 .sub r15 1 ++ emitStoreHaltPc ipc))
        coldChunks := coldChunks ++ emitFusedBranch prog.version prog.numSlots fb pcLbl ".halt_div" none
        sWin? := none; sSwin? := none
      | _ =>
        -- Slow path: record the pc up front, so its faults branch to the shared halts directly.
        coldChunks := coldChunks.push (.raw (emitStoreHaltPc ipc ++ test64rr r15 r15))
        coldChunks := coldChunks.push (.jcc32 .le ".halt_ooc")
        coldChunks := coldChunks.push (.raw (alu64ri32 .sub r15 1))
        -- Always reload `[rsp+8/16]` on slow path (`RcxCache.none`) since interior PCs can be call targets.
        let (cs, c2, w1, sw1, _) := emitIrOp prog.version prog.numSlots ipc s!"s_{bIdx}_{j}" op sWin? sSwin? .none
          pcLbl ".halt_div" ".halt_access" ".halt_call_depth" ".halt_invalid_call" ".halt_syscall" hasCalls none
        coldChunks := coldChunks ++ cs
        sExtraCold := sExtraCold ++ c2
        sWin? := w1; sSwin? := sw1
    if needsFallthrough then
      coldChunks := coldChunks.push (.jmp32 (if endPc < prog.numSlots then pcLbl endPc else ".halt_overrun_check"))
    coldChunks := coldChunks ++ sExtraCold
  chunks := chunks ++ emitEpilogues prog.numSlots hasCalls allocHeader ++ coldChunks ++
    emitTranslateHelpers prog.version
  chunks := chunks.push (.label ".pc_table")
  chunks := chunks.push (.pcTable pcTableLabels)
  assembleChunks chunks

/-- Convenience total wrapper returning `ByteArray.empty` on error (for `DiffFuzz`/`Bench`). -/
def compileIrX64Bytes (prog : IrProg) : ByteArray :=
  match compileIrX64 prog with
  | .ok ba   => ba
  | .error _ => ByteArray.empty

end NativeCompiler

/-! ## 7. Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms Trjitt.Emit.X64.emitAluX64_zellic_sound
#trjitt_verify_axioms Trjitt.Emit.X64.emitGuardedDiv64Core_zellic_sound
#trjitt_verify_axioms Trjitt.Emit.X64.emitGuardedDiv32Core_zellic_sound
#trjitt_verify_axioms Trjitt.Emit.X64.emitGuardedDivX64_zellic_sound
#trjitt_verify_axioms Trjitt.Emit.X64.compileJccX64_zellic_sound
#trjitt_verify_axioms Trjitt.Emit.X64.compileAluBlockX64_zellic_sound

end Trjitt.Emit.X64
