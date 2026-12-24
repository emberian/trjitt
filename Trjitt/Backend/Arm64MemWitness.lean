-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64TxHost
import Trjitt.SolanaMemorySyscalls

/-!
# A host that lets the image answer memory calls exists

`answeringHost`: the built-in handler of any configuration without stack-frame gaps, in an environment that gives the leave.
`leave_state`: every state that holds a guest has a twin that differs in `ctx.halt_pc` only and asks for such answers.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle Trjitt.SvmSyscalls
open Trjitt.Backend.X64HostOracle (HostLayout flatPtrOff flatLenOff flatWptrOff flatWlenOff)

/-- The same environment with the leave. -/
def giving (env : HostEnv) : HostEnv := { env with answers := true }

theorem giving_wf {env : HostEnv} (h : EnvWf env) : EnvWf (giving env) := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

/-- **The host.** -/
def answeringHost (ver : Version) (env : HostEnv) (hw : EnvWf env) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) :
    HostCallContract ver (giving env) (solanaBuiltinSyscallHandler c) :=
  memoryHost ver (giving env) (giving_wf hw) (solanaBuiltin_memorySyscalls c) fun _ => ⟨c.vm, hg, MemSyscalls.builtin_answers c⟩

theorem answeringHost_serves (ver : Version) (env : HostEnv) (hw : EnvWf env) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) :
    ServesFaults (answeringHost ver env hw c hg) := memoryHost_serves ver _ _ _ _

/-- The state with the leave in `ctx.halt_pc`. -/
def leaveState (env : HostEnv) (s : ArmState) : ArmState := write_mem_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) memLeaveWord s

theorem leave_read {env : HostEnv} (s : ArmState) (h : env.ctx.toNat + 0x918 < 2 ^ 47) : env.field64 (leaveState env s) 0xC0 = memLeaveWord :=
  read_write_same (n := 8) (env.ctx + BitVec.ofNat 64 0xC0) memLeaveWord s (by rw [add_toNat (by omega)]; omega)

theorem leave_other {env : HostEnv} (s : ArmState) (h : env.ctx.toNat + 0x918 < 2 ^ 47) {x : BitVec 64} (hx : x.toNat < env.ctx.toNat + 0xC0 ∨ env.ctx.toNat + 0xC8 ≤ x.toNat) :
    (leaveState env s).mem x = s.mem x := by
  have ha : (env.ctx + BitVec.ofNat 64 0xC0).toNat = env.ctx.toNat + 0xC0 := add_toNat (by omega)
  exact mem_write_other (n := 8) (env.ctx + BitVec.ofNat 64 0xC0) x memLeaveWord s (by rw [ha]; omega) (by rw [ha]; omega)

attribute [local irreducible] leaveState

/-- **A state that asks for the answers.** -/
theorem leave_state {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState} (hw : EnvWf env) (hm : GuestMapped ver env L m s) :
    GuestMapped ver (giving env) L m (leaveState env s) ∧ (giving env).field64 (leaveState env s) 0xC0 = memLeaveWord := by
  have hc := hw.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hc
  dsimp only at hc
  have out : ∀ x : BitVec 64, x.toNat < env.ctx.toNat + 0xC0 ∨ env.ctx.toNat + 0xC8 ≤ x.toNat → (leaveState env s).mem x = s.mem x := fun x hx => leave_other s hc hx
  have fld : ∀ o, o + 8 ≤ 0xC0 ∨ (0xC8 ≤ o ∧ o + 8 ≤ 0x118) → (giving env).field64 (leaveState env s) o = env.field64 s o := fun o ho => by
    refine read_congr (by decide) fun k hk => out _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (giving env).ctx = env.ctx from rfl, hw.ctx_add (by omega)]; omega
  have own : ∀ sp, L.Owns m sp → ∀ i, i < sp.len → (leaveState env s).mem (sp.base + BitVec.ofNat 64 i) = s.mem (sp.base + BitVec.ofNat 64 i) := fun sp hsp i hi => by
    have h1 := hm.owned_canon sp hsp
    have h2 := (hm.owned_sep sp hsp).1
    unfold HostSpan.canonicalLa48 la48UserLimit at h1
    unfold HostSpan.disjoint HostEnv.ctxSpan at h2
    dsimp only at h2
    exact out _ (by rw [add_toNat (by omega)]; omega)
  refine ⟨{ hm with
    rodata_vaddr := ?_
    flat_ptr := fun rid => (fld _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
    flat_len := fun rid => (fld _ (by cases rid <;> decide)).trans (hm.flat_len rid)
    flat_wptr := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
    flat_wlen := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
    leave := fun _ => rfl
    flat_sync := fun rid i hi => (own _ (.flat rid) i hi).trans (hm.flat_sync rid i hi)
    ext_count := (fld _ (by decide)).trans hm.ext_count
    ext_ptr := (fld _ (by decide)).trans hm.ext_ptr
    ext_at := fun i hi => ?_
    ext_rel := fun i hi => { hm.ext_rel i hi with synced := fun k hk => (own _ (.ext i hi) k hk).trans ((hm.ext_rel i hi).synced k hk) } }, ?_⟩
  · have h0 := hm.rodata_vaddr
    split
    · rename_i h; simpa [h] using h0
    · rename_i h; rw [fld _ (by decide)]; simpa [h] using h0
  · have tab : ∀ j n, j + n ≤ 32 → read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) (leaveState env s) =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := fun j n hj => by
      refine read_congr (by omega) fun k hk => ?_
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact own _ .table _ (show 32 * i + (j + k) < 32 * m.extRegions.size by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
    have h0 := tab 0 8 (by omega)
    simp only [BitVec.add_zero] at h0
    exact ⟨h0.trans h1, (tab 8 8 (by omega)).trans h2, (tab 16 8 (by omega)).trans h3, (tab 24 4 (by omega)).trans h4⟩
  · exact leave_read s hc

#trjitt_verify_axioms answeringHost
#trjitt_verify_axioms answeringHost_serves
#trjitt_verify_axioms leave_state

end Trjitt.Backend.Arm64SlowMem
