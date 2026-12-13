import Trjitt.AxiomGate
import Trjitt.Emit.MemAndCallSim.Arena
import Trjitt.Emit.MemAndCallSim.Base
import Trjitt.Emit.MemAndCallSim.Arm64Mem
import Trjitt.Emit.MemAndCallSim.Arm64CallFrame
import Trjitt.Emit.MemAndCallSim.Arm64Syscall
import Trjitt.Emit.MemAndCallSim.X64

/-!
# Certified Native Byte-Memory, `WindowedRce`, `CallFrame`, and `SyscallHandler` Simulation (`Trjitt.Emit.MemAndCallSim`)

Top-level umbrella module re-exporting all universally quantified (`∀`), kernel-verified
machine-level memory, range-check elimination, internal BPF call-stack, and external Solana
syscall trampoline simulation proofs directly over unmodified vendored `leanprover/LNSym`
(`ArmState`, `stepi`, `run`) and `ZellicX86` (`ZellicX86.step`, `ZellicX86.run`, `ZellicX86.Memory`),
together with concrete non-vacuity witnesses and compile-time `#trjitt_verify_axioms` gates
enforcing the strict 3-axiom allowlist `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`):

- `Trjitt.Emit.MemAndCallSim.Arena`: Pure-kernel 8-lane LE roundtrip (`∀ x : UInt64`),
  `ByteArray` `writeBytesLE`/`readRegionBytes` bridge, canonical LA48 `NativeArenaDisjoint`, and
  `nativeArenaDisjoint_nonVacuous_witness`.
- `Trjitt.Emit.MemAndCallSim.Base`: `LNSym` byte-memory bridge, pure-kernel `LNSym` `LDR`/`STR`/
  `LDP`/`STP`/`BL`/`B`/`B.cc`/`CBZ`/`CBNZ`/`CMP`/`SUBS`/`ADD`/`SUB` step lemmas, extended
  `stepi_arm64_full` for `LDRH`/`STRH`, `writeRegionBytes_lnsym_preserves_arena`,
  `rodata_store_rejected`, and `GuestMem.load`/`store` byte correspondence.
- `Trjitt.Emit.MemAndCallSim.Arm64Mem`: 1-instruction `WindowedRce` `fastLoad`/`fastStore`
  soundness (`emitFastWindowedLoad_lnsym_sound`, `emitFastWindowedStore_lnsym_sound`) and full
  4-region `GuestMem` runtime translation + `LDX`/`STX` simulation (`emitLdx_4region_lnsym_sound`,
  `emitStx_4region_lnsym_sound`).
- `Trjitt.Emit.MemAndCallSim.Arm64Call`: Internal BPF `CallFrame` (`depth ≤ 64`) push/pop &
  `.callDepthExceeded` trap (`callFrame_push_pop_sound`) and external Solana `SyscallHandler`
  spill/reload trampoline (`syscallTrampoline_preserves_simRel`).
- `Trjitt.Emit.MemAndCallSim.X64`: `ZellicX86` LE byte bridge, `X86PrivNoAlias` disjoint-arena
  non-aliasing, 1-instruction `WindowedRce` `mov64rm`/`mov64mr` soundness
  (`emitFastWindowedLoad64_zellicX86_sound`, `emitFastWindowedStore64_zellicX86_sound`), 2-step
  `CALL rel32` + `RET` roundtrip (`x86_callRel32_ret_roundtrip_sound`), and
  `memAndCallSim_zellicX86_nonVacuous_witness`.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.Arm64Encoder hiding stepi_encodeLdr64 stepi_encodeStr64 stepi_encodeLdp64Signed stepi_encodeStp64Signed
open Trjitt.Emit.X64Encoder

/-! ## 8. Concrete `LNSym` Non-Vacuity Witness & Compile-Time `#trjitt_verify_axioms` Gates -/

section NonVacuityWitnessLnsym

private def witnessArmWords : List (BitVec 32) :=
  [emitFastWindowedLoadWord .b8 (sbpfGpr 0) xWin 0]

private def witnessArmStateMem : ArmState :=
  let s0 : ArmState := { ArmState.default with
    program := [(witnessArena.codeBase, emitFastWindowedLoadWord .b8 (sbpfGpr 0) xWin 0)] }
  let s1 := write_mem_bytes 8 (witnessArena.ctxBase + 104#64) witnessArena.rodataPtr s0
  let s2 := write_mem_bytes 8 (witnessArena.ctxBase + 112#64) (BitVec.ofNat 64 witnessArena.rodataLen) s1
  let s3 := write_mem_bytes 8 (witnessArena.ctxBase + 120#64) witnessArena.stackPtr s2
  let s4 := write_mem_bytes 8 (witnessArena.ctxBase + 128#64) (BitVec.ofNat 64 witnessArena.stackLen) s3
  let s5 := write_mem_bytes 8 (witnessArena.ctxBase + 136#64) witnessArena.heapPtr s4
  let s6 := write_mem_bytes 8 (witnessArena.ctxBase + 144#64) (BitVec.ofNat 64 witnessArena.heapLen) s5
  let s7 := write_mem_bytes 8 (witnessArena.ctxBase + 152#64) witnessArena.inputPtr s6
  write_mem_bytes 8 (witnessArena.ctxBase + 160#64) (BitVec.ofNat 64 witnessArena.inputLen) s7

private def witnessArmState : ArmState :=
  w .PC witnessArena.codeBase
    (w (.GPR xCtx) witnessArena.ctxBase
      (w (.GPR (sbpfGpr 10)) (0x200000000 : UInt64).toBitVec
        (w (.GPR xCu) witnessVm.cu.toBitVec
          (w (.GPR xWin) witnessArena.stackPtr
            (w (.GPR 31#5) (witnessArena.spBase + BitVec.ofNat 64 witnessArena.spSize)
              (w (.GPR 30#5) 0x00100100#64 witnessArmStateMem))))))

private theorem read_mem_bytes_8_write_self (s : ArmState) (a v : BitVec 64) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
    read_mem_bytes 8 a (write_mem_bytes 8 a v s) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.write_mem_bytes_eq_mem_write_bytes,
      Memory.getLsbD_read_bytes (by decide)]
  simp only [show j < 8 * 8 by omega, decide_true, Bool.true_and]
  have hlt8 : j / 8 < 8 := by omega
  have haddr : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hge : a.toNat ≤ (a + BitVec.ofNat 64 (j / 8)).toNat := by omega
  have hlt : (a + BitVec.ofNat 64 (j / 8)).toNat < a.toNat + 8 := by omega
  rw [Memory.write_bytes_eq_extractLsByte hge hlt hnw]
  have hsub : ((a + BitVec.ofNat 64 (j / 8)) - a).toNat = j / 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge), haddr]; omega
  rw [hsub, BitVec.getLsbD_extractLsByte]
  have hmod7 : j % 8 ≤ 7 := by omega
  have hrec : j / 8 * 8 + j % 8 = j := by omega
  simp [hmod7, hrec]

/-- **Concrete `LNSym` Non-Vacuity Witness (`memAndCallSim_lnsym_nonVacuous_witness`):**
Proves that ALL hypotheses of our ARMv8-A `LNSym` memory, `WindowedRce`, 4-region `LDX`/`STX`,
`CallFrame`, and `SyscallHandler` theorems are jointly satisfiable over unmodified `LNSym` `ArmState`! -/
theorem memAndCallSim_lnsym_nonVacuous_witness :
    ∃ (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : ArmState)
      (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64) (words : List (BitVec 32)),
      NativeArenaDisjoint arena ∧
      StandardGuestVaddrs vm.mem ∧
      WinValid vm lw ∧
      FullArm64SimRel arena pcToAddr rootLr words vm s ∧
      r (.GPR xWin) s = arena.regionPtr lw.region + BitVec.ofNat 64 lw.hostOff ∧
      r .PC s = arena.codeBase ∧
      fetch_inst arena.codeBase s = some (emitFastWindowedLoadWord .b8 (sbpfGpr 0) xWin 0) := by
  let s0 : ArmState := { ArmState.default with
    program := [(witnessArena.codeBase, emitFastWindowedLoadWord .b8 (sbpfGpr 0) xWin 0)] }
  let s1 := write_mem_bytes 8 (witnessArena.ctxBase + 104#64) witnessArena.rodataPtr s0
  let s2 := write_mem_bytes 8 (witnessArena.ctxBase + 112#64) (BitVec.ofNat 64 witnessArena.rodataLen) s1
  let s3 := write_mem_bytes 8 (witnessArena.ctxBase + 120#64) witnessArena.stackPtr s2
  let s4 := write_mem_bytes 8 (witnessArena.ctxBase + 128#64) (BitVec.ofNat 64 witnessArena.stackLen) s3
  let s5 := write_mem_bytes 8 (witnessArena.ctxBase + 136#64) witnessArena.heapPtr s4
  let s6 := write_mem_bytes 8 (witnessArena.ctxBase + 144#64) (BitVec.ofNat 64 witnessArena.heapLen) s5
  let s7 := write_mem_bytes 8 (witnessArena.ctxBase + 152#64) witnessArena.inputPtr s6
  let s8 := write_mem_bytes 8 (witnessArena.ctxBase + 160#64) (BitVec.ofNat 64 witnessArena.inputLen) s7
  have hs8_eq : witnessArmStateMem = s8 := rfl
  have hcanCtx : witnessArena.ctxSpan.canonicalLa48 := witnessArena_disjoint.ctx_canonical
  -- Step-by-step preservation of all 8 `ctxBase + 104..160` metadata fields
  have hdisj8 : ∀ (st : ArmState) (o1 o2 : Nat) (v : BitVec 64),
      o1 + 8 ≤ 168 → o2 + 8 ≤ 168 → (o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) →
      read_mem_bytes 8 (witnessArena.ctxBase + BitVec.ofNat 64 o2)
        (write_mem_bytes 8 (witnessArena.ctxBase + BitVec.ofNat 64 o1) v st) =
      read_mem_bytes 8 (witnessArena.ctxBase + BitVec.ofNat 64 o2) st :=
    fun st o1 o2 v h1 h2 hd => read_mem_bytes_of_write_mem_bytes_disjoint_offsets st witnessArena.ctxSpan o1 8 o2 8 v hcanCtx
      (by dsimp only [NativeArena.ctxSpan]; exact h1) (by dsimp only [NativeArena.ctxSpan]; exact h2) hd
  have hnw8 : ∀ o : Nat, o + 8 ≤ 168 → (witnessArena.ctxBase + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 := by
    intro o ho
    have hcan := hcanCtx
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    dsimp only [NativeArena.ctxSpan] at hcan
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hm_160 : read_mem_bytes 8 (witnessArena.ctxBase + 160#64) witnessArmStateMem = BitVec.ofNat 64 witnessArena.inputLen := by
    rw [hs8_eq]; exact read_mem_bytes_8_write_self s7 _ _ (hnw8 160 (by omega))
  have hm_152 : read_mem_bytes 8 (witnessArena.ctxBase + 152#64) witnessArmStateMem = witnessArena.inputPtr := by
    rw [hs8_eq, hdisj8 s7 160 152 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s6 _ _ (hnw8 152 (by omega))
  have hm_144 : read_mem_bytes 8 (witnessArena.ctxBase + 144#64) witnessArmStateMem = BitVec.ofNat 64 witnessArena.heapLen := by
    rw [hs8_eq, hdisj8 s7 160 144 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 144 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s5 _ _ (hnw8 144 (by omega))
  have hm_136 : read_mem_bytes 8 (witnessArena.ctxBase + 136#64) witnessArmStateMem = witnessArena.heapPtr := by
    rw [hs8_eq, hdisj8 s7 160 136 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 136 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s5 144 136 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s4 _ _ (hnw8 136 (by omega))
  have hm_128 : read_mem_bytes 8 (witnessArena.ctxBase + 128#64) witnessArmStateMem = BitVec.ofNat 64 witnessArena.stackLen := by
    rw [hs8_eq, hdisj8 s7 160 128 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 128 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s5 144 128 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s4 136 128 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s3 _ _ (hnw8 128 (by omega))
  have hm_120 : read_mem_bytes 8 (witnessArena.ctxBase + 120#64) witnessArmStateMem = witnessArena.stackPtr := by
    rw [hs8_eq, hdisj8 s7 160 120 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 120 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s5 144 120 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s4 136 120 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s3 128 120 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s2 _ _ (hnw8 120 (by omega))
  have hm_112 : read_mem_bytes 8 (witnessArena.ctxBase + 112#64) witnessArmStateMem = BitVec.ofNat 64 witnessArena.rodataLen := by
    rw [hs8_eq, hdisj8 s7 160 112 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 112 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s5 144 112 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s4 136 112 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s3 128 112 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s2 120 112 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s1 _ _ (hnw8 112 (by omega))
  have hm_104 : read_mem_bytes 8 (witnessArena.ctxBase + 104#64) witnessArmStateMem = witnessArena.rodataPtr := by
    rw [hs8_eq, hdisj8 s7 160 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s6 152 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s5 144 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s4 136 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s3 128 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s2 120 104 _ (by omega) (by omega) (Or.inr (by omega)),
        hdisj8 s1 112 104 _ (by omega) (by omega) (Or.inr (by omega))]
    exact read_mem_bytes_8_write_self s0 _ _ (hnw8 104 (by omega))
  -- Guest memory bytes in `witnessArmStateMem` are 0 everywhere (disjoint from `ctxSpan`!)
  have hmem_zero_reg : ∀ rid : MemRegionId, ∀ i, i < witnessArena.regionLen rid →
      witnessArmStateMem.mem (witnessArena.regionPtr rid + BitVec.ofNat 64 i) = 0#8 := by
    intro rid i hi
    have hpres := fun (st : ArmState) (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ 168) =>
      write_mem_bytes_preserves_disjoint_span st witnessArena.ctxSpan (witnessArena.regionSpan rid) o 8 v
        hcanCtx (witnessArena_disjoint.region_canonical rid) (witnessArena_disjoint.ctx_disjoint_region rid) ho i hi
    dsimp only [NativeArena.regionSpan, NativeArena.ctxSpan] at hpres
    rw [hs8_eq, hpres s7 160 _ (by omega), hpres s6 152 _ (by omega), hpres s5 144 _ (by omega),
        hpres s4 136 _ (by omega), hpres s3 128 _ (by omega), hpres s2 120 _ (by omega),
        hpres s1 112 _ (by omega), hpres s0 104 _ (by omega)]
    rfl
  have hmap_mem : GuestMemMapped witnessArena witnessVm.mem witnessArmStateMem := by
    have hsync : ∀ (rid : MemRegionId) (v : UInt64) (len : Nat) (wr : Bool),
        len = witnessArena.regionLen rid →
        RegionBytesSynced (witnessArena.regionPtr rid) ⟨v, ByteArray.mk (Array.replicate len 0), wr⟩ witnessArmStateMem := by
      intro rid v len wr hlen i hi
      have hsz : (ByteArray.mk (Array.replicate len 0)).size = len := by simp [ByteArray.size]
      rw [hsz] at hi
      have hbyte0 : ((ByteArray.mk (Array.replicate len 0)).get! i).toBitVec = 0#8 := by
        simp [ByteArray.get!, Array.getElem!_eq_getD, hi]
      rw [hbyte0]
      exact hmem_zero_reg rid i (by omega)
    exact ⟨by simp [witnessVm, witnessArena, ByteArray.size], rfl, hsync .rodata _ 64 false rfl,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hsync .stack _ 4096 true rfl,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hsync .heap _ 4096 true rfl,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hsync .input _ 4096 true rfl⟩
  have hmem_eq : witnessArmState.mem = witnessArmStateMem.mem := by
    unfold witnessArmState
    simp only [ArmState.mem_w_eq_mem]
  have hprog_eq : witnessArmState.program = s0.program := by
    unfold witnessArmState
    simp only [w_program, hs8_eq, s8, s7, s6, s5, s4, s3, s2, s1, write_mem_bytes_program]
  have hprogAll : ProgramLoadedAt witnessArmState witnessArena.codeBase witnessArmWords := by
    intro idx hidx
    have h0 : idx = 0 := by simp [witnessArmWords] at hidx; omega
    subst h0
    rw [fetch_inst_from_program, hprog_eq]
    simp [s0, witnessArmWords, fetch_inst_from_program, fetch_inst, Map.find?]
  have hrm_eq : ∀ a, read_mem_bytes 8 a witnessArmState = read_mem_bytes 8 a witnessArmStateMem := fun a => by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem_eq, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
  have herr : r .ERR witnessArmState = .None := by
    unfold witnessArmState
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
        r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
        r_of_w_different (by decide)]
    simp only [hs8_eq, s8, s7, s6, s5, s4, s3, s2, s1, r_of_write_mem_bytes]
    simp [s0, r, read_base_error, ArmState.default]
  have hreg : Arm64RegRel witnessVm witnessArmState := by
    refine ⟨herr, by simp [witnessVm], fun reg => ?_⟩
    rcases reg with ⟨rv, hrv⟩
    dsimp only
    match rv with
    | 10 =>
      unfold witnessArmState
      rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
      rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      unfold witnessArmState
      rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide)]
      simp only [hs8_eq, s8, s7, s6, s5, s4, s3, s2, s1, r_of_write_mem_bytes]
      simp [s0, r, read_base_gpr, read_store, ArmState.default, witnessVm, Sbpf.VmState.getReg]
    | _ + 11 => omega
  have hcu : r (.GPR xCu) witnessArmState = witnessVm.cu.toBitVec := by
    unfold witnessArmState
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  have hmap : GuestMemMapped witnessArena witnessVm.mem witnessArmState := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hmap_mem
    exact ⟨h1, h2, fun i hi => by rw [hmem_eq]; exact h3 i hi,
           h4, h5, fun i hi => by rw [hmem_eq]; exact h6 i hi,
           h7, h8, fun i hi => by rw [hmem_eq]; exact h9 i hi,
           h10, h11, fun i hi => by rw [hmem_eq]; exact h12 i hi⟩
  have hctx : CtxMetadataLoaded witnessArena witnessArmState :=
    ⟨by unfold witnessArmState; rw [r_of_w_different (by decide), r_of_w_same],
     (hrm_eq _).trans hm_104, (hrm_eq _).trans hm_112, (hrm_eq _).trans hm_120, (hrm_eq _).trans hm_128,
     (hrm_eq _).trans hm_136, (hrm_eq _).trans hm_144, (hrm_eq _).trans hm_152, (hrm_eq _).trans hm_160⟩
  have hcs : CallStackSynced witnessArena (fun _ => witnessArena.codeBase) 0x00100100#64 witnessVm.frames witnessArmState := by
    have hcd : r (.GPR xCallDepth) witnessArmState = 0#64 := by
      unfold witnessArmState
      rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide)]
      simp only [hs8_eq, s8, s7, s6, s5, s4, s3, s2, s1, r_of_write_mem_bytes]
      simp [s0, r, read_base_gpr, read_store, ArmState.default]
    have hsp : r (.GPR 31#5) witnessArmState = witnessArena.spBase + BitVec.ofNat 64 witnessArena.spSize := by
      unfold witnessArmState
      rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    have hlr : r (.GPR 30#5) witnessArmState = 0x00100100#64 := by
      unfold witnessArmState
      rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
          r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    refine ⟨by simp [witnessVm], by decide, by decide, hcd, by simpa [witnessVm] using hsp, ?_, hlr,
            fun k hk => by simp [witnessVm] at hk⟩
    unfold CheckSPAlignment read_gpr
    rw [hsp]; decide
  have hxWin : r (.GPR xWin) witnessArmState = witnessArena.regionPtr witnessWin.region + BitVec.ofNat 64 witnessWin.hostOff := by
    unfold witnessArmState
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
        r_of_w_different (by decide), r_of_w_same]
    rfl
  have hpc : r .PC witnessArmState = witnessArena.codeBase := by
    unfold witnessArmState; rw [r_of_w_same]
  have hfetch : fetch_inst witnessArena.codeBase witnessArmState = some (emitFastWindowedLoadWord .b8 (sbpfGpr 0) xWin 0) := by
    simpa [witnessArmWords] using hprogAll.fetch_at 0 (by simp [witnessArmWords])
  exact ⟨witnessArena, witnessVm, witnessWin, witnessArmState, fun _ => witnessArena.codeBase, 0x00100100#64, witnessArmWords,
         witnessArena_disjoint, ⟨rfl, rfl, rfl, rfl⟩, witnessWin_valid,
         ⟨hreg, hcu, hmap, hctx, hcs, hprogAll⟩, hxWin, hpc, hfetch⟩

end NonVacuityWitnessLnsym

/-! ### Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

-- Section 1: Pure-Kernel Little-Endian 8-Lane Roundtrip & Byte-Memory Bridge
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.u64_symbolic_8lane_roundtrip
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.u64_canonical_8byte_roundtrip
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.u64ByteLE_toBitVec
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.byteArray_get!_writeBytesLE
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.readRegionBytes_getLsbD
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.readRegionBytes_writeBytesLE
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.lnsym_read_mem_bytes_eq_readRegionBytes

-- Section 2: Pure-Kernel `LNSym` Memory, Pair, Branch & Extended `LDRH`/`STRH` Step Lemmas
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeLdrb
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeStrb
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeLdr32
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeStr32
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeLdr64
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeStr64
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_arm64_full_encodeLdrh
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_arm64_full_encodeStrh
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_arm64_full_eq_lnsym
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeBl
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Pre_sp
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Signed
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeLdp64Signed
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.stepi_encodeLdp64Post_sp

-- Section 3: Canonical LA48 `NativeArenaDisjoint` & 4-Region `GuestMem` Non-Aliasing
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.write_mem_bytes_preserves_disjoint_span
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.writeRegionBytes_lnsym_preserves_arena
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.rodata_store_rejected
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.guestMem_load_read_mem_bytes_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.guestMem_store_write_mem_bytes_sound

-- Section 4: 1-Instruction `WindowedRce` Fast Load/Store (`LNSym`)
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitFastWindowedLoad_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitFastWindowedStore_lnsym_sound

-- Section 5: Full 4-Region `GuestMem` Runtime Translation & `LDX`/`STX` (`LNSym`)
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitMemTranslate_read_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitMemTranslate_write_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitLdx_4region_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitStx_4region_lnsym_sound

-- Section 6: Internal BPF `CallFrame` (`depth ≤ 64`) & External `SyscallHandler` Trampolines (`LNSym`)
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitCallImm_depthExceeded_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitCallImm_push_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitExit_topLevel_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitExit_pop_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.callFrame_push_pop_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitSyscallSpill_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitSyscallReload_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.syscallTrampoline_preserves_simRel

-- Section 7: `ZellicX86` Byte Bridge, 1-Instruction `WindowedRce` Fast Load/Store & `CALL`/`RET`
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.zellicX86_ofBytesLE_toBytesLE_64
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.zellicX86_ofBytesLE_eq_readRegionBytes
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.x86_writeBytes_preserves_bytesAt_disjoint_span
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitFastWindowedLoad64_zellicX86_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.emitFastWindowedStore64_zellicX86_sound
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.x86_callRel32_ret_roundtrip_sound

-- Section 8: Concrete Non-Vacuity Witnesses (LA48 Arena, `LNSym`, `ZellicX86`)
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.nativeArenaDisjoint_nonVacuous_witness
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.memAndCallSim_lnsym_nonVacuous_witness
#trjitt_verify_axioms Trjitt.Emit.MemAndCallSim.memAndCallSim_zellicX86_nonVacuous_witness

end Trjitt.Emit.MemAndCallSim
