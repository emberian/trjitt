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
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.X64HostOracle (HostLayout HostSide ExtEntry flatPtrOff flatLenOff AccountsAt bytes_ext)

/-- **The host holds the guest memory `m`** where the context of `env` says. -/
structure HostReads (env : HostEnv) (m : GuestMem) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  size    : ∀ rid, env.field64 t (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  bytes   : ∀ rid i, i < (getRegion m rid).data.size →
              t.mem (env.field64 t (flatPtrOff rid) + BitVec.ofNat 64 i) = ((getRegion m rid).data.get! i).toBitVec
  /-- No length wraps, so what is read has one meaning. -/
  fit     : ∀ rid, (getRegion m rid).data.size < 2 ^ 64
  /-- The accounts, by the entries of the table: guest address, length, host pointer. -/
  accounts : ∃ L : HostLayout, AccountsAt (fun k e => EntryAt e t (env.field64 t 0x108 + BitVec.ofNat 64 (32 * k))) t.mem (env.field64 t 0x110) m L
  /-- The context still holds a nonnull host trampoline word. -/
  tramp   : env.tramp t ≠ 0#64

/-- A host state holds one guest memory: the same regions, up to what the context does not say about flat ones, and the same accounts. -/
theorem HostReads.unique {env : HostEnv} {m m' : GuestMem} {t : ArmState} (h : HostReads env m t X64HostOracle.TableOk) (h' : HostReads env m' t X64HostOracle.TableOk) :
    (∀ rid, (getRegion m' rid).data = (getRegion m rid).data) ∧ m'.extRegions = m.extRegions := by
  have hs : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size := fun rid => by
    have e := congrArg BitVec.toNat ((h'.size rid).symm.trans (h.size rid))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h'.fit rid), Nat.mod_eq_of_lt (h.fit rid)] at e
    exact e
  refine ⟨fun rid => (bytes_ext (hs rid) fun i hi => (h.bytes rid i hi).symm.trans (h'.bytes rid i (by rw [hs rid]; exact hi))).symm, ?_⟩
  obtain ⟨L, k⟩ := h.accounts
  obtain ⟨L', k'⟩ := h'.accounts
  refine k.unique (fun _ e e' ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ => ?_) k' fun rid _ => hs rid
  cases e; cases e'
  cases p1.symm.trans q1; cases p2.symm.trans q2; cases p3.symm.trans q3; cases p4.symm.trans q4
  rfl

/-- What the C caller reads after a run: exit code, meter, halt pc, and after `ok` the result, the guest's memory and, on the host's own
    side, the return data. -/
def ObservedMem (env : HostEnv) (sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (m : ArmState × HostSide) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Observed env.ctx sp ra code vm m.1 ∧ (code = .ok → HostReads env vm.mem m.1 ∧ m.2 = .of vm)

/-- The context and the memory, including the guest bytes on every successful return. -/
def ObservedAs (env : HostEnv) (sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Observed env.ctx sp ra code vm t ∧ (code = .ok → HostReads env vm.mem t)

/-- What is observed of a guest state is observed of any with the same halt, meter, memory and result. -/
theorem ObservedAs.congr {env : HostEnv} {sp ra : BitVec 64} {code : ExitCode} {vm vm' : VmState} {t : ArmState} (h : ObservedAs env sp ra code vm t)
    (hpc : vm'.pc = vm.pc) (hcu : vm'.cu = vm.cu) (hm : vm'.mem = vm.mem) (hr : code = .ok → vm'.getReg 0 = vm.getReg 0) : ObservedAs env sp ra code vm' t :=
  ⟨⟨h.1.err, h.1.pc, h.1.sp, h.1.exit, h.1.abort, by rw [hcu]; exact h.1.cu, by rw [hpc]; exact h.1.halt, fun e => by rw [hr e]; exact h.1.r0 e⟩,
    fun e => by rw [hm]; exact h.2 e⟩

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
    (h : GuestMapped ver env L m s) (htr : env.tramp s ≠ 0#64) (kept : EndKept env.ctx s.mem t) : HostReads env m t := by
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
  have fit : ∀ rid, (getRegion m rid).data.size < 2 ^ 64 := fun rid => by
    by_cases hr : rid = .rodata
    · subst hr; exact Nat.lt_of_le_of_lt h.rodata_size (by decide)
    · exact Nat.lt_of_le_of_lt (h.flat_size rid hr) (by decide)
  have small : L.count < 2 ^ 64 := by
    have hc := h.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    omega
  refine ⟨fun rid => (field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_len rid), fun rid i hi => ?_, fit,
    ⟨L, (field _ (by decide) (by decide) (by decide)).trans h.ext_count, small, fun i hi => ?_, h.ext_ok,
    ⟨h.flat_vaddr, h.flat_size, h.ext_sorted, h.ext_nowrap, h.ext_flat_disj⟩, fun i hi k hk => ?_⟩,
    by unfold HostEnv.tramp; rw [field 0xB0 (by decide) (by decide) (by decide)]; exact htr⟩
  · rw [field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide), h.flat_ptr rid]
    exact (byte _ (.flat rid) i hi).trans (h.flat_sync rid i hi)
  · rw [field _ (by decide) (by decide) (by decide), h.ext_ptr]
    have tab : ∀ j n, j + n ≤ 32 → read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
      intro j n hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact own _ .table _ n (show 32 * i + j + n ≤ 32 * L.count by omega)
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    have t0 := tab 0 8 (by omega)
    simp only [BitVec.add_zero] at t0
    exact ⟨t0.trans h1, (tab 8 8 (by omega)).trans h2, (tab 16 8 (by omega)).trans h3, (tab 24 4 (by omega)).trans h4⟩
  · exact (byte _ (.ext i hi) k hk).trans (h.ext_sync i k hi hk)

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {W : PackedIrState → ArmState → Prop}

/-- Covered programs end with the guest's memory in the C caller's hands on success. -/
theorem endsMem : Ends (ObservedMem env sp ra) ir plan env sys base sp ra fb where
  observed := fun h => h.1
  failed := fun hc ho => ⟨ho, fun e => absurd e hc⟩
  exit := fun hwf hm kept ho => ⟨ho, fun _ => ⟨hostReads_of_mapped hwf hm.mapped hm.ready.nonnull kept, rfl⟩⟩

/-- **Whole runs, with the final memory.** -/
theorem covered_run_mem {H : HostCallContract ir.version env sys} (X : Setting ir plan H base fb)
    (hcold : ColdTo (ObservedMem env sp ra) ir plan H base sp ra fb W) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : ArmState × HostSide} (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm)
    (hsp : r (.GPR 31#5) m.1 = sp) (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ ObservedMem env sp ra code vmF m') ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  covered_ends X endsMem hcold fuel he hz hg hF hsp hat C hrun

end

#trjitt_verify_axioms hostReads_of_mapped
#trjitt_verify_axioms HostReads.unique
#trjitt_verify_axioms endsMem
#trjitt_verify_axioms covered_run_mem

end Trjitt.Backend.Arm64ProgramSim
