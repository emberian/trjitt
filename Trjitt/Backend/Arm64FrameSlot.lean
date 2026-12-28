import Trjitt.Backend.Arm64OpSimFrame
import Trjitt.Backend.Arm64MemInv
import Trjitt.Backend.X64OpSimMem

/-!
# Unchecked frame accesses under the general memory invariant

`Arm64OpSimFrame` proves the fast-frame loads and stores for a host whose only memory is the arena. Here they
keep `MemInv`: the region tables, the ext regions and the C caller's side of the native stack too. A load is
`Quiet`, and a store has the effect of a slow store that found its region at once.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64OpSimFrame
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xFrameTop sbpfGpr_ne_31)

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool} {fb base : BitVec 64}
  {ret : Arm64Rel.Stk} {F n i : Nat} {s : ArmState} {b cb : CodeBuf} {offs : Array UInt32} {emv : EmitEnv}

/-- A run within the scratch footprint that spares the guest registers and the meter writes only temporaries. -/
theorem keeps_regs {m : UInt32} {s t : ArmState} (hf : Arm64Frame defaultZoneMap m 0 s t) (hk : Keeps m (fun _ => True)) {rn : BitVec 5} (h1 : rn ≠ xTmp1)
    (h2 : rn ≠ xTmp2) (h3 : rn ≠ xTmp3) : r (.GPR rn) t = r (.GPR rn) s := by
  have key : ∀ f : Fin 32, BitVec.ofFin f = xTmp1 ∨ BitVec.ofFin f = xTmp2 ∨ BitVec.ofFin f = xTmp3 ∨ BitVec.ofFin f = Arm64IsaLemmas.xCu ∨
      (∃ j : Fin 11, BitVec.ofFin f = Arm64IsaLemmas.sbpfGpr j.val) ∨ BitVec.ofFin f = 31#5 ∨
      ((scratchMask &&& Tactics.FrameSpec.regBit f.val) == 0) = true := by decide
  rcases key rn.toFin with h | h | h | h | ⟨j, h⟩ | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · have h : rn = Arm64IsaLemmas.xCu := h
    rw [h]; exact hf.gpr _ hk.1
  · have h : rn = Arm64IsaLemmas.sbpfGpr j.val := h
    rw [h]; exact hf.gpr _ (hk.2.1 j.val j.isLt trivial)
  · have h : rn = 31#5 := h
    rw [h]; exact hf.sp
  · exact hf.gpr _ (hk.2.2.spares h)

/-- Where a frame access lands: in the stack region, at an offset the pinned register reaches. -/
theorem MemInv.frameAt (I : MemInv ir.version arena env fixed calls fb ret st s) (P : FramePos F st) {mw : MemWidth} {off : Int16} (hfs : frameFits F mw off = true) :
    ∃ o, st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o ∧ o + mw.bytes.toNat ≤ st.vm.mem.stack.data.size ∧
      r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) = arena.stackPtr + BitVec.ofNat 64 o ∧
      ∃ L : HostLayout, (∀ rid, L.flatPtr rid = arena.regionPtr rid) ∧ HostMem ir.version env L st.vm.mem fb.toNat s := by
  obtain ⟨L, hp, hM⟩ := I.mapped
  have hv : st.vm.mem.stack.vaddr = stackBase := hM.mapped.flat_vaddr .stack (by decide)
  obtain ⟨o, ho⟩ := offsetOf_frame hfs hv P.lo P.hi
  exact ⟨o, ho, (offsetOf_some ho).2, frame_address_of I.inv.top hv ho, L, hp, hM⟩

/-- **A fast-frame load.** -/
theorem frameLoad_slot {mw : MemWidth} {dst : Reg} {off : Int16} (hop : ir.getSlot st.vm.pc = .fastFrameLoad mw dst off) (hfs : frameFits F mw off = true)
    (hd : dst.toNat < 10) (hfix : fixedFrame4K emv.ver emv.cfg = fixed) (hg : ir.cfg.enableStackFrameGaps = false) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.fastFrameLoad mw dst off)) cb) (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (I : MemInv ir.version arena env fixed calls fb ret st s) (P : FramePos F st) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1) (i + measureOpWords emv st.vm.pc (.fastFrameLoad mw dst off)) := by
  obtain ⟨o, ho, hb, ha, L, hp, hM⟩ := I.frameAt P hfs
  refine slot_of_alu hd hsize hrel (guest_frameLoad hcu hpc hcold hop hg ho) (frameLoad_host hfix hfs hd ⟨hrel.1, hw, hsz, hat⟩ ha ?_ ext)
  refine lnsym_read_mem_bytes_eq_readRegionBytes s arena.stackPtr st.vm.mem.stack mw o fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := I.inv.gmem.region_synced .stack
  exact h.2 (o + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk o) hb)

/-- A store straight to its host address: a store's effect, and the description `L` of the host's memory still fits. -/
structure DirectEff (ver : Version) (env : HostEnv) (L : HostLayout) (T : Nat) (st : PackedIrState) (s : ArmState) (st' : PackedIrState) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
    extends StoreEff ver env L T st s st' t where
  same : HostMem ver env L st'.vm.mem T t

/-- **What a store at a host address known in advance leaves**: the guest behind its own store. Scratch code took the host from `s` to `t`, and `u` is `t` but for the
    bytes at `A` and the program counter. -/
theorem direct_lands {t u : ArmState} {m : UInt32} {mw : MemWidth} {addr x : UInt64} {A : BitVec 64} {m' : GuestMem} (hfb : env.stack.base.toNat ≤ fb.toNat)
    (hg : ir.cfg.enableStackFrameGaps = false) (hrel : Boundary s st (n + 1)) (I : MemInv ir.version arena env fixed calls fb ret st s) {L : HostLayout}
    (hM : HostMem ir.version env L st.vm.mem fb.toNat s) (to : WritesTo L st.vm.mem addr mw A) (hst : st.vm.mem.storeWithCfg ir.cfg mw addr x = some m')
    (hf : Arm64Frame defaultZoneMap m 0 s t) (hk : Keeps m (fun _ => True)) (he : r .ERR u = r .ERR t) (hp : u.program = t.program) (hr : ∀ rn, r (.GPR rn) u = r (.GPR rn) t)
    (hm : u.mem = (write_mem_bytes mw.bytes.toNat A (setWidth (mw.bytes.toNat * 8) x.toBitVec) t).mem) :
    Boundary u { st with vm := { st.vm with cu := st.vm.cu - 1, mem := m', pc := st.vm.pc + 1 }, coldMidBlock := false } n ∧
      DirectEff ir.version env L fb.toNat st s { st with vm := { st.vm with cu := st.vm.cu - 1, mem := m', pc := st.vm.pc + 1 }, coldMidBlock := false } u := by
  have hbt : Boundary t (charged st (st.vm.pc + 1)) n := boundary_charged hrel hf hk
  have ht : t.mem = s.mem := hf.mem_eq_of_pure
  have hwf := I.site.wf
  have htp := I.site.top
  obtain ⟨m1, hst1, S⟩ := mapped_store (t := u) (hM.congr hwf ht).mapped hwf to x hg hm
  obtain rfl : m1 = m' := Option.some.inj (hst1.symm.trans hst)
  have hh := (hM.congr hwf ht).stored hwf hfb htp S
  refine ⟨⟨he.trans hbt.1, (hr _).trans hbt.2.1, fun i => (hr _).trans (hbt.2.2 i)⟩, ⟨⟨⟨he.trans hf.err, hp.trans hf.prog, fun rn a1 a2 a3 a4 => ?_, fun y a1 a2 a3 => ?_⟩, rfl, rfl, S.layout, L, rfl, hh⟩, hh⟩⟩
  · exact (hr rn).trans (keeps_regs hf hk a1 a2 a3)
  · have hsr := I.stackRoom
    refine (S.mem y (fun sp hos => ?_)).trans (congrFun ht y)
    have hd := (hM.mapped.owned_sep sp hos).2
    unfold HostSpan.disjoint at hd
    omega

/-- **A store at a host address known in advance**, given its guest step and its words. -/
theorem directStore_slot {im : ByteArray} {mw : MemWidth} {addr x : UInt64} {A : BitVec 64} {m' : GuestMem} {j : Nat} (hfb : env.stack.base.toNat ≤ fb.toNat)
    (hg : ir.cfg.enableStackFrameGaps = false) (hrel : Boundary s st (n + 1)) (I : MemInv ir.version arena env fixed calls fb ret st s) {L : HostLayout}
    (hM : HostMem ir.version env L st.vm.mem fb.toNat s) (to : WritesTo L st.vm.mem addr mw A) (hst : st.vm.mem.storeWithCfg ir.cfg mw addr x = some m')
    (guest : stepPackedIr ir sys st = .cont { st with vm := { st.vm with cu := st.vm.cu - 1, mem := m', pc := st.vm.pc + 1 }, coldMidBlock := false })
    (host : StoreHost base im s j mw.bytes.toNat A (setWidth (mw.bytes.toNat * 8) x.toBitVec)) :
    SlotStep (DirectEff ir.version env L fb.toNat) base im ir sys st s n (st.vm.pc + 1) j := by
  obtain ⟨m, k, t, hrun, hf, hk, h1, hat⟩ := host
  obtain ⟨hb, E⟩ := direct_lands hfb hg hrel I hM to hst hf hk
    ((r_of_w_different (by decide)).trans r_of_write_mem_bytes) (by rw [w_program, write_mem_bytes_program])
    (fun rn => (r_of_w_different (fun h => StateField.noConfusion h)).trans r_of_write_mem_bytes)
    (u := w .PC (wordAddr base j) (write_mem_bytes mw.bytes.toNat A (setWidth (mw.bytes.toNat * 8) x.toBitVec) t)) (by rw [ArmState.mem_w_eq_mem])
  exact ⟨_, _, k + 1, guest, rfl, rfl, rfl, rfl, hrun.trans h1, hb, hat, E⟩

/-- **A fast-frame store**, given its guest step and its words. -/
theorem frameStore_slot {im : ByteArray} {mw : MemWidth} {off : Int16} {o j : Nat} {x : UInt64} (hfb : env.stack.base.toNat ≤ fb.toNat)
    (hg : ir.cfg.enableStackFrameGaps = false) (hrel : Boundary s st (n + 1))
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o)
    (hw : st.vm.mem.stack.writable = true) (I : MemInv ir.version arena env fixed calls fb ret st s) {L : HostLayout}
    (hp : ∀ rid, L.flatPtr rid = arena.regionPtr rid) (hM : HostMem ir.version env L st.vm.mem fb.toNat s)
    (guest : stepPackedIr ir sys st = .cont (stored st o mw x))
    (host : StoreHost base im s j mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o) (setWidth (mw.bytes.toNat * 8) x.toBitVec)) :
    SlotStep (DirectEff ir.version env L fb.toNat) base im ir sys st s n (st.vm.pc + 1) j := by
  -- the store in the terms of the search the slow path makes
  have hin := X64StoreFaultGuest.offsetOf_eq_some_iff.mp ho
  have to : WritesTo L st.vm.mem (st.vm.getReg 10 + sextInt64 off.toInt) mw (arena.stackPtr + BitVec.ofNat 64 o) := by
    refine .flat .stack (by decide) hw hin.1 ?_ fun cfg x hg => ?_
    · rw [hp .stack, hin.2]; rfl
    · rw [store_stack hg hw ho, hin.2]; rfl
  exact directStore_slot hfb hg hrel I hM to (store_stack hg hw ho) guest host

#trjitt_verify_axioms frameLoad_slot
#trjitt_verify_axioms direct_lands
#trjitt_verify_axioms directStore_slot
#trjitt_verify_axioms frameStore_slot

end Trjitt.Backend.Arm64SlowMem
