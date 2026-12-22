import Trjitt.Backend.Arm64ProgramSim

/-!
# The guest's final memory in the C caller's hands (ARM64)

`HostReads env m t`: in host state `t` the context points to every flat region and to the table of mapped accounts,
and the bytes behind those pointers are the bytes of the guest memory `m`. An account that a store made private is
read through its new pointer, the one the table holds now.

`ObservedMem` is `Observed` with `HostReads` after `ok`. `endsMem` shows that covered programs end there, so
`covered_run_mem` is `covered_whole_run` with the final memory.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.X64HostOracle (HostLayout HostSide ExtEntry flatPtrOff flatLenOff)

/-- **The host holds the guest memory `m`** where the context of `env` says. -/
structure HostReads (env : HostEnv) (m : GuestMem) (t : ArmState) : Prop where
  size    : ∀ rid, env.field64 t (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  bytes   : ∀ rid i, i < (getRegion m rid).data.size →
              t.mem (env.field64 t (flatPtrOff rid) + BitVec.ofNat 64 i) = ((getRegion m rid).data.get! i).toBitVec
  count   : env.field64 t 0x110 = BitVec.ofNat 64 m.extRegions.size
  /-- Account `i`, by entry `i` of the table: guest address, length, host pointer. -/
  account : ∀ i, i < m.extRegions.size → ∃ e : ExtEntry, EntryAt e t (env.field64 t 0x108 + BitVec.ofNat 64 (32 * i)) ∧
              e.vmAddr = (m.extRegions[i]!).vaddr.toBitVec ∧ e.len = BitVec.ofNat 64 (m.extRegions[i]!).data.size ∧
              ∀ k, k < (m.extRegions[i]!).data.size → t.mem (e.hostPtr + BitVec.ofNat 64 k) = ((m.extRegions[i]!).data.get! k).toBitVec

/-- What the C caller reads after a run: exit code, meter, halt pc, and after `ok` the result and the guest's memory. -/
def ObservedMem (env : HostEnv) (sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (t : ArmState) : Prop :=
  Observed env.ctx sp ra code vm t ∧ (code = .ok → HostReads env vm.mem t)

/-- One byte of a kept range. -/
theorem EndKept.byte {ctx : BitVec 64} {M : Memory} {t : ArmState} (h : EndKept ctx M t) {a : BitVec 64}
    (ha : a.toNat < ctx.toNat ∨ ctx.toNat + 200 ≤ a.toNat) : t.mem a = M a := by
  have e := h a 1 (by have := a.isLt; omega) (by omega)
  rw [read_state] at e
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun x => x.getLsbD j) e
  simp only [Memory.getLsbD_read_bytes (show 1 ≤ 2 ^ 64 by decide)] at e
  have h0 : j / 8 = 0 := by omega
  have h1 : j % 8 = j := by omega
  simpa [h0, h1, show j < 1 * 8 by omega] using e

/-- **At an `exit` of the outermost activation the host still holds the guest's memory.** -/
theorem hostReads_of_mapped {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s t : ArmState} (hwf : EnvWf env)
    (h : GuestMapped ver env L m s) (hf : L.Fixed m) (kept : EndKept env.ctx s.mem t) : HostReads env m t := by
  have hctx := hwf.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hctx
  dsimp only at hctx
  have field : ∀ off, 104 ≤ off → off + 8 ≤ 192 ∨ 200 ≤ off → off + 8 ≤ 0x118 → env.field64 t off = env.field64 s off := by
    intro off h1 h2 h3
    have e := hwf.ctx_add (i := off) (by omega)
    exact (kept (env.ctx + BitVec.ofNat 64 off) 8 (by omega) (by omega)).trans (read_state _ _ _).symm
  have own : ∀ sp, L.Owns m sp → ∀ i n, i + n ≤ sp.len → read_mem_bytes n (sp.base + BitVec.ofNat 64 i) t = read_mem_bytes n (sp.base + BitVec.ofNat 64 i) s := by
    intro sp hsp i n hi
    have hc := h.owned_canon sp hsp
    have hd := (h.owned_sep sp hsp).1
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    have e : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := add_toNat (by omega)
    exact (kept (sp.base + BitVec.ofNat 64 i) n (by omega) (by omega)).trans (read_state _ _ _).symm
  have byte : ∀ sp, L.Owns m sp → ∀ i, i < sp.len → t.mem (sp.base + BitVec.ofNat 64 i) = s.mem (sp.base + BitVec.ofNat 64 i) := by
    intro sp hsp i hi
    have hc := h.owned_canon sp hsp
    have hd := (h.owned_sep sp hsp).1
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    have e : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := add_toNat (by omega)
    exact EndKept.byte (ctx := env.ctx) kept (by omega)
  have len : ∀ i, i < m.extRegions.size → (L.ext i).len = BitVec.ofNat 64 (m.extRegions[i]!).data.size := fun i hi => by
    rw [← (h.ext_rel i hi).len_eq (hf i hi), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨fun rid => (field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_len rid), fun rid i hi => ?_,
    (field _ (by decide) (by decide) (by decide)).trans h.ext_count, fun i hi => ⟨L.ext i, ?_, (h.ext_rel i hi).vaddr_eq, ?_, fun k hk => ?_⟩⟩
  · rw [field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide), h.flat_ptr rid]
    exact (byte _ (.flat rid) i hi).trans (h.flat_sync rid i hi)
  · rw [field _ (by decide) (by decide) (by decide), h.ext_ptr]
    have tab : ∀ j n, j + n ≤ 32 → read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
      intro j n hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact own _ .table _ n (show 32 * i + j + n ≤ 32 * m.extRegions.size by omega)
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    have t0 := tab 0 8 (by omega)
    simp only [BitVec.add_zero] at t0
    exact ⟨t0.trans h1, (tab 8 8 (by omega)).trans h2, (tab 16 8 (by omega)).trans h3, (tab 24 4 (by omega)).trans h4⟩
  · exact len i hi
  · have hk' : k < (L.ext i).len.toNat := by rw [(h.ext_rel i hi).len_eq (hf i hi)]; exact hk
    exact (byte _ (.ext i hi) k hk').trans ((h.ext_rel i hi).synced k hk')

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64}

/-- Covered programs end with the guest's memory in the C caller's hands, if no syscall halts with `ok`. -/
theorem endsMem (hsys : SyscallsNotOk sys) : Ends (ObservedMem env sp ra) ir plan env sys base sp ra fb where
  observed := fun h => h.1
  halted := fun hs hc hz hx ho => ⟨ho, fun e => by
    subst e
    obtain ⟨h1, -, h2⟩ := stepPackedIr_ok hsys hz hs
    exact absurd (hx rfl (h2 hc)) (by omega)⟩
  exit := fun L kept ho => ⟨ho, fun _ => by
    obtain ⟨_, I⟩ := L.inv
    obtain ⟨_, -, hm⟩ := I.mapped
    exact hostReads_of_mapped I.site.wf hm.mapped hm.fixed kept⟩

/-- **Whole runs, with the final memory.** -/
theorem covered_run_mem {H : HostCallContract ir.version env sys} (X : Setting ir plan H base fb) (hsys : SyscallsNotOk sys)
    (hcold : ColdTo (ObservedMem env sp ra) ir plan H base sp ra fb) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : ArmState × HostSide} (he : EntryState ir vm) (hz : vm.regs.size = 11) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm)
    (hsp : r (.GPR 31#5) m.1 = sp) (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ ObservedMem env sp ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  covered_ends X (endsMem hsys) hcold fuel he hz hg hF hsp hat C hrun

end

#trjitt_verify_axioms hostReads_of_mapped
#trjitt_verify_axioms endsMem
#trjitt_verify_axioms covered_run_mem

end Trjitt.Backend.Arm64ProgramSim
