import Trjitt.Emit.MemAndCallSim.Base
import Trjitt.Pass.WindowedRce

/-!
# Certified ARMv8-A `WindowedRce` Fast-Path & Full 4-Region `LDX`/`STX` Simulation (`Trjitt.Emit.MemAndCallSim.Arm64Mem`)

Sections 4–5 of `Trjitt.Emit.MemAndCallSim`:
4. Register-pinned `WindowedRce` 1-instruction `fastLoad`/`fastStore` soundness over `LNSym` (`emitFastWindowedLoad_lnsym_sound`, `emitFastWindowedStore_lnsym_sound`).
5. Full 4-region `GuestMem` runtime translation + `LDX`/`STX` simulation over unmodified `LNSym` (`emitMemTranslate_read_lnsym_sound`, `emitMemTranslate_write_lnsym_sound`, `emitLdx_4region_lnsym_sound`, `emitStx_4region_lnsym_sound`).
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder hiding stepi_encodeLdr64 stepi_encodeStr64 stepi_encodeLdp64Signed stepi_encodeStp64Signed

/-! ## 4. Register-Pinned `WindowedRce` 1-Instruction `fastLoad` / `fastStore` Native Soundness -/

section WindowedRceNativeSim

/-- Dedicated host ARMv8-A GPR holding sBPF register `r_i` (`r0..r10` pinned to `x1..x11`). -/
@[inline] def sbpfGpr (i : Nat) : BitVec 5 := BitVec.ofNat 5 (i + 1)

abbrev xCtx       : BitVec 5 := 0#5
abbrev xCu        : BitVec 5 := 12#5
abbrev xTmp1      : BitVec 5 := 13#5
abbrev xTmp2      : BitVec 5 := 14#5
abbrev xTmp3      : BitVec 5 := 15#5
abbrev xWin       : BitVec 5 := 16#5
abbrev xSWin      : BitVec 5 := 17#5
abbrev xCallDepth : BitVec 5 := 19#5

theorem sbpfGpr_ne_31 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ 31#5 := by
  unfold sbpfGpr; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xCtx {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xCtx := by
  unfold sbpfGpr xCtx; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xCu {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xCu := by
  unfold sbpfGpr xCu; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xTmp1 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp1 := by
  unfold sbpfGpr xTmp1; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xTmp2 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp2 := by
  unfold sbpfGpr xTmp2; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xTmp3 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp3 := by
  unfold sbpfGpr xTmp3; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xWin {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xWin := by
  unfold sbpfGpr xWin; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xSWin {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xSWin := by
  unfold sbpfGpr xSWin; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_xCallDepth {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xCallDepth := by
  unfold sbpfGpr xCallDepth; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_30 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ 30#5 := by
  unfold sbpfGpr; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem sbpfGpr_ne_of_ne {i j : Nat} (hi : i < 11) (hj : j < 11) (hne : i ≠ j) :
    sbpfGpr i ≠ sbpfGpr j := by
  unfold sbpfGpr; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

/-- Canonical register-pinned forward-simulation relation between `Sbpf.VmState` and `LNSym` `ArmState`. -/
def Arm64RegRel (vm : Sbpf.VmState) (s : ArmState) : Prop :=
  r .ERR s = .None ∧
  11 ≤ vm.regs.size ∧
  (∀ reg : Fin 11,
    r (.GPR (sbpfGpr reg.val)) s = (vm.getReg reg.val.toUInt8).toBitVec)

theorem arm64RegRel_read {vm : Sbpf.VmState} {s : ArmState}
    (h : Arm64RegRel vm s) {reg : Sbpf.Reg} (hreg : reg.toNat < 11) :
    r (.GPR (sbpfGpr reg.toNat)) s = (vm.getReg reg).toBitVec := by
  have h1 := h.2.2 ⟨reg.toNat, hreg⟩
  have hcast : reg.toNat.toUInt8 = reg := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change reg.toNat.toUInt8.toNat = reg.toNat
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hcast] using h1

theorem arm64RegRel_setReg {vm : Sbpf.VmState} {s s' : ArmState}
    (h : Arm64RegRel vm s) {dst : Sbpf.Reg} (hdst : dst.toNat < 11) (v : UInt64)
    (h_err : r .ERR s' = .None)
    (h_dst : r (.GPR (sbpfGpr dst.toNat)) s' = v.toBitVec)
    (h_other : ∀ reg : Fin 11, reg.val ≠ dst.toNat →
      r (.GPR (sbpfGpr reg.val)) s' = r (.GPR (sbpfGpr reg.val)) s) :
    Arm64RegRel (vm.setReg dst v) s' := by
  have hsz : 11 ≤ vm.regs.size := h.2.1
  refine ⟨h_err, by simp [Sbpf.VmState.setReg, hsz], ?_⟩
  intro reg
  have hreg_u8 : reg.val.toUInt8.toNat = reg.val := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases heq : reg.val = dst.toNat
  · have hget : (vm.setReg dst v).getReg reg.val.toUInt8 = v := by
      unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
      rw [hreg_u8, heq]
      simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, show dst.toNat < vm.regs.size by omega]
    rw [hget, heq, h_dst]
  · rw [h_other reg heq, h.2.2 reg]
    have hget : (vm.setReg dst v).getReg reg.val.toUInt8 = vm.getReg reg.val.toUInt8 := by
      unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
      rw [hreg_u8]
      simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds,
            show reg.val < vm.regs.size by omega, show dst.toNat < vm.regs.size by omega,
            show dst.toNat ≠ reg.val by omega]
    rw [hget]

/-- Single-instruction ARMv8-A scaled-immediate load for a `WindowedRce` fast access. -/
def emitFastWindowedLoadWord (w : MemWidth) (rd baseWin : BitVec 5) (delta : Nat) : BitVec 32 :=
  match w with
  | .b1 => encodeLdrb rd baseWin (BitVec.ofNat 12 delta)
  | .b2 => encodeLdrh rd baseWin (BitVec.ofNat 12 (delta / 2))
  | .b4 => encodeLdr32 rd baseWin (BitVec.ofNat 12 (delta / 4))
  | .b8 => encodeLdr64 rd baseWin (BitVec.ofNat 12 (delta / 8))

/-- Single-instruction ARMv8-A scaled-immediate store for a `WindowedRce` fast access. -/
def emitFastWindowedStoreWord (w : MemWidth) (valReg baseWin : BitVec 5) (delta : Nat) : BitVec 32 :=
  match w with
  | .b1 => encodeStrb valReg baseWin (BitVec.ofNat 12 delta)
  | .b2 => encodeStrh valReg baseWin (BitVec.ofNat 12 (delta / 2))
  | .b4 => encodeStr32 valReg baseWin (BitVec.ofNat 12 (delta / 4))
  | .b8 => encodeStr64 valReg baseWin (BitVec.ofNat 12 (delta / 8))

/-- Condition under which byte offset `delta` encodes natively in a single ARMv8-A unsigned
scaled-immediate `LDR`/`STR [baseWin, #delta]` instruction (`imm12 < 4096`, aligned to width). -/
def DeltaFitsArm64ScaledImm (w : MemWidth) (delta : Nat) : Prop :=
  delta % w.bytes.toNat = 0 ∧ delta / w.bytes.toNat < 4096

private theorem arm64_scaled_imm_eq (w : MemWidth) (delta : Nat)
    (hfit : DeltaFitsArm64ScaledImm w delta) :
    match w with
    | .b1 => BitVec.zeroExtend 64 (BitVec.ofNat 12 delta) = BitVec.ofNat 64 delta
    | .b2 => (BitVec.zeroExtend 64 (BitVec.ofNat 12 (delta / 2))) <<< 1 = BitVec.ofNat 64 delta
    | .b4 => (BitVec.zeroExtend 64 (BitVec.ofNat 12 (delta / 4))) <<< 2 = BitVec.ofNat 64 delta
    | .b8 => (BitVec.zeroExtend 64 (BitVec.ofNat 12 (delta / 8))) <<< 3 = BitVec.ofNat 64 delta := by
  obtain ⟨hmod, hdiv⟩ := hfit
  cases w with
  | b1 =>
    simp only [memWidth_bytes_b1] at hmod hdiv
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | b2 =>
    simp only [memWidth_bytes_b2] at hmod hdiv
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  | b4 =>
    simp only [memWidth_bytes_b4] at hmod hdiv
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  | b8 =>
    simp only [memWidth_bytes_b8] at hmod hdiv
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Composed `WindowedRce` 1-Instruction Fast Load Theorem (`emitFastWindowedLoad_lnsym_sound`):**
Composes `Trjitt.Pass.Ir.memRegion_window_subsumes` and `Trjitt.Pass.Ir.fastMemLoad_eq_slow` directly
with a SINGLE ARMv8-A `LDR` (`LDRB`/`LDRH`/`LDR32`/`LDR64`) instruction over `stepi_arm64_full`
(and identical to unmodified `LNSym.stepi` for `.b1`, `.b4`, `.b8`):
once a `checkedWindow` establishes `WinValid vm lw` with host base pointer cached in `xWin`,
executing **1 single native load instruction** simulates BOTH `execFastMemLoad` AND slow-path
`vm.mem.load w (vm.getReg lw.baseReg + sextInt64 off.toInt)` across ALL `2^64` values with
**zero runtime bounds checks**! -/
theorem emitFastWindowedLoad_lnsym_sound
    (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : ArmState)
    (addr : BitVec 64) (words : List (BitVec 32))
    (mw : MemWidth) (dst : Sbpf.Reg) (off : Int16)
    (hdst : dst.toNat < 11)
    (hwin : WinValid vm lw)
    (hlo : lw.minOff ≤ off.toInt)
    (hhi : off.toInt + (mw.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))
    (hfit : DeltaFitsArm64ScaledImm mw (off.toInt - lw.minOff).toNat)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hprog : ProgramLoadedAt s arena.codeBase words)
    (hxWin : r (.GPR xWin) s = arena.regionPtr lw.region + BitVec.ofNat 64 lw.hostOff)
    (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (emitFastWindowedLoadWord mw (sbpfGpr dst.toNat) xWin (off.toInt - lw.minOff).toNat)) :
    let delta := (off.toInt - lw.minOff).toNat
    let s' := stepi_arm64_full s
    (mw ≠ .b2 → s' = stepi s) ∧
    ∃ v : UInt64,
      execFastMemLoad vm (some lw) mw lw.baseReg off = some v ∧
      vm.mem.load mw (vm.getReg lw.baseReg + sextInt64 off.toInt) = some v ∧
      Arm64RegRel (vm.setReg dst v) s' ∧
      GuestMemMapped arena vm.mem s' ∧
      CtxMetadataLoaded arena s' ∧
      ProgramLoadedAt s' arena.codeBase words ∧
      r (.GPR xCu) s' = r (.GPR xCu) s ∧
      r (.GPR xWin) s' = r (.GPR xWin) s ∧
      r .PC s' = addr + 4#64 := by
  intro delta s'
  have hsub := Trjitt.Pass.Ir.memRegion_window_subsumes (getRegion vm.mem lw.region)
    lw.baseVal lw.minOff off.toInt lw.span mw lw.hostOff hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hlo hhi
  have hbounds := memRegion_offsetOf_bounds hsub
  have hv_fast : execFastMemLoad vm (some lw) mw lw.baseReg off =
      some (readRegionBytes (getRegion vm.mem lw.region) mw (lw.hostOff + delta)) := by
    simp [execFastMemLoad, hlo, hhi, delta]
  have hv_slow : vm.mem.load mw (vm.getReg lw.baseReg + sextInt64 off.toInt) =
      some (readRegionBytes (getRegion vm.mem lw.region) mw (lw.hostOff + delta)) := by
    rw [← fastMemLoad_eq_slow vm (some lw) (fun _ h => by injection h with h; subst h; exact hwin) mw lw.baseReg off]
    exact hv_fast
  have hread_eq :
      BitVec.setWidth 64 (read_mem_bytes mw.bytes.toNat (arena.regionPtr lw.region + BitVec.ofNat 64 (lw.hostOff + delta)) s) =
        (readRegionBytes (getRegion vm.mem lw.region) mw (lw.hostOff + delta)).toBitVec := by
    apply lnsym_read_mem_bytes_eq_readRegionBytes s (arena.regionPtr lw.region) (getRegion vm.mem lw.region) mw
      (lw.hostOff + delta)
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hmap.region_synced lw.region).2 (lw.hostOff + delta + k) (by omega)
  have haddr_eq : arena.regionPtr lw.region + BitVec.ofNat 64 lw.hostOff + BitVec.ofNat 64 delta =
      arena.regionPtr lw.region + BitVec.ofNat 64 (lw.hostOff + delta) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hscale := arm64_scaled_imm_eq mw delta hfit
  have hstep_eq : s' =
      w .PC (addr + 4#64)
        (w (.GPR (sbpfGpr dst.toNat))
          ((readRegionBytes (getRegion vm.mem lw.region) mw (lw.hostOff + delta)).toBitVec) s) ∧
      (mw ≠ .b2 → s' = stepi s) := by
    cases mw with
    | b1 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeLdrb _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeLdrb s addr (sbpfGpr dst.toNat) xWin (BitVec.ofNat 12 delta)
            (sbpfGpr_ne_31 hdst) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq]
      simpa [memWidth_bytes_b1] using congrArg (fun v => w .PC (addr + 4#64) (w (.GPR (sbpfGpr dst.toNat)) v s)) hread_eq
    | b2 =>
      refine ⟨?_, fun hne => absurd rfl hne⟩
      change stepi_arm64_full s = _
      rw [stepi_arm64_full_encodeLdrh s addr (sbpfGpr dst.toNat) xWin (BitVec.ofNat 12 (delta / 2))
            (sbpfGpr_ne_31 hdst) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq]
      simpa [memWidth_bytes_b2] using congrArg (fun v => w .PC (addr + 4#64) (w (.GPR (sbpfGpr dst.toNat)) v s)) hread_eq
    | b4 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeLdr32 _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeLdr32 s addr (sbpfGpr dst.toNat) xWin (BitVec.ofNat 12 (delta / 4))
            (sbpfGpr_ne_31 hdst) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq]
      simpa [memWidth_bytes_b4] using congrArg (fun v => w .PC (addr + 4#64) (w (.GPR (sbpfGpr dst.toNat)) v s)) hread_eq
    | b8 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeLdr64 _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeLdr64 s addr (sbpfGpr dst.toNat) xWin (BitVec.ofNat 12 (delta / 8))
            (sbpfGpr_ne_31 hdst) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq]
      have h64 : read_mem_bytes 8 (arena.regionPtr lw.region + BitVec.ofNat 64 (lw.hostOff + delta)) s =
          (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)).toBitVec := by
        simpa [memWidth_bytes_b8, BitVec.setWidth_eq] using hread_eq
      rw [h64]
  refine ⟨hstep_eq.2, readRegionBytes (getRegion vm.mem lw.region) mw (lw.hostOff + delta),
          hv_fast, hv_slow, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep_eq.1]
    apply arm64RegRel_setReg hreg hdst
    · rw [r_of_w_different (by simp), r_of_w_different (by simp)]; exact hreg.1
    · rw [r_of_w_different (by simp), r_of_w_same]
    · intro reg hne
      rw [r_of_w_different (by simp), r_of_w_different (fun h => sbpfGpr_ne_of_ne reg.isLt hdst hne (StateField.GPR.inj h))]
  · rw [hstep_eq.1]; exact (hmap.of_w _ _).of_w _ _
  · rw [hstep_eq.1]
    exact (hctx.of_w (fun h => sbpfGpr_ne_xCtx hdst (StateField.GPR.inj h))).of_w (by decide)
  · rw [hstep_eq.1]; exact programLoadedAt_w (programLoadedAt_w hprog)
  · rw [hstep_eq.1, r_of_w_different (by decide),
        r_of_w_different (fun h => (sbpfGpr_ne_xCu hdst).symm (StateField.GPR.inj h))]
  · rw [hstep_eq.1, r_of_w_different (by decide),
        r_of_w_different (fun h => (sbpfGpr_ne_xWin hdst).symm (StateField.GPR.inj h))]
  · rw [hstep_eq.1, r_of_w_same]

/-- **Composed `WindowedRce` 1-Instruction Fast Store Theorem (`emitFastWindowedStore_lnsym_sound`):**
Composes `Trjitt.Pass.Ir.memRegion_window_subsumes` and `Trjitt.Pass.Ir.fastMemStore_eq_slow`
directly with a SINGLE ARMv8-A `STR` (`STRB`/`STRH`/`STR32`/`STR64`) instruction:
once a writable `checkedWindow` establishes `WinValid vm lw` (`lw.writable = true`, hence
`lw.region ≠ .rodata`) with host base pointer cached in `xWin`, executing **1 single native store
instruction** simulates BOTH `execFastMemStore` AND slow-path `vm.mem.store` across ALL `2^64`
values with zero runtime bounds checks, preserving `ProgramLoadedAt`, `CtxMetadataLoaded`,
`Arm64RegRel`, all untouched guest regions, `codeSpan`, and `hostSpSpan`! -/
theorem emitFastWindowedStore_lnsym_sound
    (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : ArmState)
    (addr : BitVec 64) (words : List (BitVec 32))
    (mw : MemWidth) (src : Sbpf.Reg) (off : Int16)
    (hsrc : src.toNat < 11)
    (hdisj : NativeArenaDisjoint arena)
    (hwin : WinValid vm lw)
    (hwr : lw.writable = true)
    (hlo : lw.minOff ≤ off.toInt)
    (hhi : off.toInt + (mw.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))
    (hfit : DeltaFitsArm64ScaledImm mw (off.toInt - lw.minOff).toNat)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hprog : ProgramLoadedAt s arena.codeBase words)
    (hxWin : r (.GPR xWin) s = arena.regionPtr lw.region + BitVec.ofNat 64 lw.hostOff)
    (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (emitFastWindowedStoreWord mw (sbpfGpr src.toNat) xWin (off.toInt - lw.minOff).toNat)) :
    let delta := (off.toInt - lw.minOff).toNat
    let s' := stepi_arm64_full s
    (mw ≠ .b2 → s' = stepi s) ∧
    ∃ mem' : Sbpf.GuestMem,
      execFastMemStore vm (some lw) mw lw.baseReg off (vm.getReg src) = some mem' ∧
      vm.mem.store mw (vm.getReg lw.baseReg + sextInt64 off.toInt) (vm.getReg src) = some mem' ∧
      Arm64RegRel { vm with mem := mem' } s' ∧
      GuestMemMapped arena mem' s' ∧
      CtxMetadataLoaded arena s' ∧
      ProgramLoadedAt s' arena.codeBase words ∧
      r (.GPR xCu) s' = r (.GPR xCu) s ∧
      r (.GPR xWin) s' = r (.GPR xWin) s ∧
      r .PC s' = addr + 4#64 := by
  intro delta s'
  have hsub := Trjitt.Pass.Ir.memRegion_window_subsumes (getRegion vm.mem lw.region)
    lw.baseVal lw.minOff off.toInt lw.span mw lw.hostOff hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hlo hhi
  have hbounds := memRegion_offsetOf_bounds hsub
  have hnotRo : lw.region ≠ .rodata := (hwin.2.2.2.2.1 hwr).2
  let val := vm.getReg src
  have hv_fast : execFastMemStore vm (some lw) mw lw.baseReg off val =
      some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta) mw val) := by
    simp [execFastMemStore, hwr, hlo, hhi, delta]
  have hv_slow : vm.mem.store mw (vm.getReg lw.baseReg + sextInt64 off.toInt) val =
      some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta) mw val) := by
    rw [← fastMemStore_eq_slow vm (some lw) (fun _ h => by injection h with h; subst h; exact hwin) mw lw.baseReg off val]
    exact hv_fast
  have haddr_eq : arena.regionPtr lw.region + BitVec.ofNat 64 lw.hostOff + BitVec.ofNat 64 delta =
      arena.regionPtr lw.region + BitVec.ofNat 64 (lw.hostOff + delta) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hscale := arm64_scaled_imm_eq mw delta hfit
  have hsrc_val : r (.GPR (sbpfGpr src.toNat)) s = val.toBitVec := arm64RegRel_read hreg hsrc
  have hstep_eq : s' =
      w .PC (addr + 4#64)
        (write_mem_bytes mw.bytes.toNat (arena.regionPtr lw.region + BitVec.ofNat 64 (lw.hostOff + delta))
          (BitVec.setWidth (mw.bytes.toNat * 8) val.toBitVec) s) ∧
      (mw ≠ .b2 → s' = stepi s) := by
    cases mw with
    | b1 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeStrb _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeStrb s addr (sbpfGpr src.toNat) xWin (BitVec.ofNat 12 delta)
            (sbpfGpr_ne_31 hsrc) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq, hsrc_val]
      rfl
    | b2 =>
      refine ⟨?_, fun hne => absurd rfl hne⟩
      change stepi_arm64_full s = _
      rw [stepi_arm64_full_encodeStrh s addr (sbpfGpr src.toNat) xWin (BitVec.ofNat 12 (delta / 2))
            (sbpfGpr_ne_31 hsrc) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq, hsrc_val]
      rfl
    | b4 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeStr32 _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeStr32 s addr (sbpfGpr src.toNat) xWin (BitVec.ofNat 12 (delta / 4))
            (sbpfGpr_ne_31 hsrc) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq, hsrc_val]
      rfl
    | b8 =>
      have hnative : stepi_arm64_full s = stepi s :=
        stepi_arm64_full_eq_lnsym s addr _ _ hreg.1 hpc hfetch (decode_encodeStr64 _ _ _) ⟨trivial, by dsimp only; decide⟩
      refine ⟨?_, fun _ => hnative⟩
      change stepi_arm64_full s = _
      rw [hnative, stepi_encodeStr64 s addr (sbpfGpr src.toNat) xWin (BitVec.ofNat 12 (delta / 8))
            (sbpfGpr_ne_31 hsrc) (by decide) hreg.1 hpc hfetch, hxWin, hscale, haddr_eq, hsrc_val]
      simp [memWidth_bytes_b8, BitVec.setWidth_eq]
  obtain ⟨hmap', hctx', hprog', _, _⟩ := writeRegionBytes_lnsym_preserves_arena arena vm.mem s words
    lw.region hnotRo (lw.hostOff + delta) mw val hdisj hmap hctx hprog hbounds
  refine ⟨hstep_eq.2, writeRegionBytes vm.mem lw.region (lw.hostOff + delta) mw val,
          hv_fast, hv_slow, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep_eq.1]
    refine ⟨by rw [r_of_w_different (by simp), r_of_write_mem_bytes]; exact hreg.1, hreg.2.1, ?_⟩
    intro reg
    rw [r_of_w_different (by simp), r_of_write_mem_bytes]
    exact hreg.2.2 reg
  · rw [hstep_eq.1]; exact hmap'.of_w _ _
  · rw [hstep_eq.1]; exact hctx'.of_w (by decide)
  · rw [hstep_eq.1]; exact programLoadedAt_w hprog'
  · rw [hstep_eq.1, r_of_w_different (by decide), r_of_write_mem_bytes]
  · rw [hstep_eq.1, r_of_w_different (by decide), r_of_write_mem_bytes]
  · rw [hstep_eq.1, r_of_w_same]

end WindowedRceNativeSim

/-! ## 5. Full 4-Region `GuestMem` `LDX`/`STX` Runtime Translation & Simulation (`LNSym`) -/

section FourRegionMemSim

/-- Standard Solana VM virtual-memory base addresses (`MM_PROGRAM_START` .. `MM_INPUT_START`). -/
def StandardGuestVaddrs (m : Sbpf.GuestMem) : Prop :=
  m.rodata.vaddr = 0x100000000 ∧
  m.stack.vaddr  = 0x200000000 ∧
  m.heap.vaddr   = 0x300000000 ∧
  m.input.vaddr  = 0x400000000

theorem lnsym_run_zero (s : ArmState) : run 0 s = s := rfl

theorem lnsym_run_succ (n : Nat) (s : ArmState) : run (n + 1) s = run n (stepi s) := rfl

theorem lnsym_run_add (n1 n2 : Nat) (s : ArmState) : run (n1 + n2) s = run n2 (run n1 s) := by
  induction n1 generalizing s with
  | zero => simp [run]
  | succ k ih => rw [Nat.succ_add]; exact ih (stepi s)

/-- Frame invariant preserved across scratch-only address translation sequences (`xTmp1..3`, flags, PC):
all architectural sBPF registers (`r0..r10`), `xCtx`, `xCu`, `xWin`, `xSWin`, `xCallDepth`,
`x30`, `SP`, memory, and loaded program remain verbatim unchanged. -/
def ScratchFramePreserved (s s' : ArmState) : Prop :=
  r .ERR s' = .None ∧
  s'.mem = s.mem ∧
  s'.program = s.program ∧
  (∀ fld : StateField,
    fld ≠ .PC → fld ≠ .GPR xTmp1 → fld ≠ .GPR xTmp2 → fld ≠ .GPR xTmp3 →
    fld ≠ .FLAG .N → fld ≠ .FLAG .Z → fld ≠ .FLAG .C → fld ≠ .FLAG .V →
    r fld s' = r fld s)

theorem ScratchFramePreserved.refl {s : ArmState} (herr : r .ERR s = .None) :
    ScratchFramePreserved s s :=
  ⟨herr, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem ScratchFramePreserved.trans {s1 s2 s3 : ArmState}
    (h1 : ScratchFramePreserved s1 s2) (h2 : ScratchFramePreserved s2 s3) :
    ScratchFramePreserved s1 s3 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   fun fld h1f h2f h3f h4f h5f h6f h7f h8f =>
     (h2.2.2.2 fld h1f h2f h3f h4f h5f h6f h7f h8f).trans
       (h1.2.2.2 fld h1f h2f h3f h4f h5f h6f h7f h8f)⟩

theorem ScratchFramePreserved.preserves_regRel {vm : Sbpf.VmState} {s s' : ArmState}
    (hf : ScratchFramePreserved s s') (hreg : Arm64RegRel vm s) : Arm64RegRel vm s' := by
  refine ⟨hf.1, hreg.2.1, ?_⟩
  intro reg
  rw [hf.2.2.2 (.GPR (sbpfGpr reg.val)) (by simp)
        (fun h => sbpfGpr_ne_xTmp1 reg.isLt (StateField.GPR.inj h))
        (fun h => sbpfGpr_ne_xTmp2 reg.isLt (StateField.GPR.inj h))
        (fun h => sbpfGpr_ne_xTmp3 reg.isLt (StateField.GPR.inj h))
        (by simp) (by simp) (by simp) (by simp)]
  exact hreg.2.2 reg

theorem ScratchFramePreserved.preserves_guestMem {arena : NativeArena} {m : Sbpf.GuestMem} {s s' : ArmState}
    (hf : ScratchFramePreserved s s') (hmap : GuestMemMapped arena m s) : GuestMemMapped arena m s' := by
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  refine ⟨hroS, hroW, fun i hi => by rw [hf.2.1]; exact hroB i hi,
          hstS, hstW, fun i hi => by rw [hf.2.1]; exact hstB i hi,
          hhpS, hhpW, fun i hi => by rw [hf.2.1]; exact hhpB i hi,
          hinS, hinW, fun i hi => by rw [hf.2.1]; exact hinB i hi⟩

theorem ScratchFramePreserved.preserves_ctx {arena : NativeArena} {s s' : ArmState}
    (hf : ScratchFramePreserved s s') (hctx : CtxMetadataLoaded arena s) : CtxMetadataLoaded arena s' := by
  have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a => by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, hf.2.1]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hctx
  exact ⟨(hf.2.2.2 (.GPR 0#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0,
         (hrm _).trans h1, (hrm _).trans h2, (hrm _).trans h3, (hrm _).trans h4,
         (hrm _).trans h5, (hrm _).trans h6, (hrm _).trans h7, (hrm _).trans h8⟩

theorem ScratchFramePreserved.preserves_wlens {arena : NativeArena} {s s' : ArmState}
    (hf : ScratchFramePreserved s s') (hw : CtxWriteLensLoaded arena s) : CtxWriteLensLoaded arena s' := by
  have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a => by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, hf.2.1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  exact ⟨(hrm _).trans h1, (hrm _).trans h2, (hrm _).trans h3, (hrm _).trans h4,
    (hrm _).trans h5, (hrm _).trans h6⟩

theorem ScratchFramePreserved.preserves_prog {s s' : ArmState} {base : BitVec 64} {words : List (BitVec 32)}
    (hf : ScratchFramePreserved s s') (hprog : ProgramLoadedAt s base words) :
    ProgramLoadedAt s' base words :=
  hprog.of_program_eq hf.2.2.1

/-- 11-instruction overflow-free region bounds check and host-address translation sequence
(`vaddr` in `xTmp1`, host `ctx` in `xCtx = x0`, scratch `xTmp2`, `xTmp3`).
On hit: sets `xTmp1 := hostPtr + (vaddr - regionVaddr)` and jumps to `doneRel26`.
On miss: leaves `xTmp1` unchanged and falls through to `base + 44#64`. -/
def emitRegionCheckWords (baseHi : BitVec 16) (ptrOff12 lenOff12 accessBytes : BitVec 12)
    (doneRel26 : BitVec 26) : List (BitVec 32) :=
  [ encodeMovz64 xTmp2 baseHi 2#2,
    encodeSubsReg64 xTmp2 xTmp1 xTmp2,
    encodeBcond Cond.lo (BitVec.ofInt 19 9),
    encodeLdr64 xTmp3 xCtx lenOff12,
    encodeSubsImm64 xTmp3 xTmp3 accessBytes 0#1,
    encodeBcond Cond.lo (BitVec.ofInt 19 6),
    encodeCmpReg64 xTmp2 xTmp3,
    encodeBcond Cond.hi (BitVec.ofInt 19 4),
    encodeLdr64 xTmp3 xCtx ptrOff12,
    encodeAddReg64 xTmp1 xTmp3 xTmp2,
    encodeB doneRel26 ]

@[simp] theorem emitRegionCheckWords_length (baseHi : BitVec 16)
    (ptrOff12 lenOff12 accessBytes : BitVec 12) (doneRel26 : BitVec 26) :
    (emitRegionCheckWords baseHi ptrOff12 lenOff12 accessBytes doneRel26).length = 11 := rfl

private theorem regionCheck_fetch (s : ArmState) (base : BitVec 64)
    (baseHi : BitVec 16) (ptrOff12 lenOff12 accessBytes : BitVec 12) (doneRel26 : BitVec 26)
    (hprog : ProgramLoadedAt s base (emitRegionCheckWords baseHi ptrOff12 lenOff12 accessBytes doneRel26))
    (i : Nat) (hi : i < 11) :
    fetch_inst (base + BitVec.ofNat 64 (4 * i)) s =
      some (emitRegionCheckWords baseHi ptrOff12 lenOff12 accessBytes doneRel26)[i] :=
  hprog.fetch_at i hi

theorem bv64_add_assoc_const (base a b : BitVec 64) :
    base + a + b = base + (a + b) :=
  BitVec.add_assoc base a b

theorem r_write_pstate_other (p : PState) (s : ArmState) (fld : StateField)
    (hn : fld ≠ .FLAG .N) (hz : fld ≠ .FLAG .Z) (hc : fld ≠ .FLAG .C) (hv : fld ≠ .FLAG .V) :
    r fld (write_pstate p s) = r fld s := by
  unfold write_pstate
  rw [r_of_w_different hv, r_of_w_different hc, r_of_w_different hz, r_of_w_different hn]

theorem r_flag_c_write_pstate (p : PState) (s : ArmState) :
    r (.FLAG .C) (write_pstate p s) = p.c := by
  unfold write_pstate
  rw [r_of_w_different (by decide), r_of_w_same]

private theorem r_flag_z_write_pstate (p : PState) (s : ArmState) :
    r (.FLAG .Z) (write_pstate p s) = p.z := by
  unfold write_pstate
  rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]

theorem mem_write_pstate (p : PState) (s : ArmState) :
    (write_pstate p s).mem = s.mem := by
  unfold write_pstate; simp [ArmState.mem_w_eq_mem]

theorem program_write_pstate (p : PState) (s : ArmState) :
    (write_pstate p s).program = s.program := by
  unfold write_pstate; simp [w_program]

private theorem fetch_inst_write_pstate (addr : BitVec 64) (p : PState) (s : ArmState) :
    fetch_inst addr (write_pstate p s) = fetch_inst addr s := by
  rw [fetch_inst_from_program, program_write_pstate, ← fetch_inst_from_program]

/-- **Single-Region Check Simulation Theorem (`regionCheck_lnsym_sound`):**
For ANY guest region `r` (size `< 2^47`), ANY `vaddr : UInt64`, and ANY `mw : MemWidth`:
- **Hit (`r.offsetOf vaddr mw.bytes = some off`):** unmodified `LNSym` `run 11 s` reaches
  `doneAddr` with `xTmp1 = hostPtr + BitVec.ofNat 64 off` and full `ScratchFramePreserved`.
- **Miss (`r.offsetOf vaddr mw.bytes = none`):** unmodified `LNSym` reaches `base + 44#64` in
  `k ∈ {3, 6, 8}` steps with `xTmp1 = vaddr.toBitVec` unchanged and full `ScratchFramePreserved`. -/
theorem regionCheck_lnsym_sound
    (s : ArmState) (base : BitVec 64)
    (reg : Sbpf.MemRegion) (baseHi : BitVec 16) (ptrOff12 lenOff12 : BitVec 12)
    (hostPtr : BitVec 64) (mw : MemWidth) (doneRel26 : BitVec 26) (vaddr : UInt64)
    (hvaddr_hi : BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 baseHi (BitVec.zero 64) = reg.vaddr.toBitVec)
    (hsize_lt : reg.data.size < la48UserLimit)
    (herr : r .ERR s = .None)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hptr : read_mem_bytes 8 (r (.GPR xCtx) s + ((BitVec.zeroExtend 64 ptrOff12) <<< 3)) s = hostPtr)
    (hlen : read_mem_bytes 8 (r (.GPR xCtx) s + ((BitVec.zeroExtend 64 lenOff12) <<< 3)) s = BitVec.ofNat 64 reg.data.size)
    (hprog : ProgramLoadedAt s base (emitRegionCheckWords baseHi ptrOff12 lenOff12 (BitVec.ofNat 12 mw.bytes.toNat) doneRel26)) :
    match reg.offsetOf vaddr mw.bytes with
    | some off =>
      let s' := run 11 s
      ScratchFramePreserved s s' ∧
      r (.GPR xTmp1) s' = hostPtr + BitVec.ofNat 64 off ∧
      r .PC s' = (base + 40#64) + BitVec.signExtend 64 (doneRel26 ++ 0b00#2)
    | none =>
      ∃ k : Nat, (k = 3 ∨ k = 6 ∨ k = 8) ∧
        let s' := run k s
        ScratchFramePreserved s s' ∧
        r (.GPR xTmp1) s' = vaddr.toBitVec ∧
        r .PC s' = base + 44#64 := by
  have hmw_lt : mw.bytes.toNat < 16 := by cases mw <;> decide
  have hbytes_zext : (BitVec.zeroExtend 64 (BitVec.ofNat 12 mw.bytes.toNat)).toNat = mw.bytes.toNat := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlen_toNat : (BitVec.ofNat 64 reg.data.size).toNat = reg.data.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold la48UserLimit at hsize_lt; omega)]
  -- Step 0: MOVZ xTmp2, #baseHi, LSL #32
  have hf0 : fetch_inst base s = some (encodeMovz64 xTmp2 baseHi 2#2) := by
    simpa [emitRegionCheckWords] using hprog.fetch_at 0 (by simp [emitRegionCheckWords])
  have hs1 : stepi s = w .PC (base + 4#64) (w (.GPR xTmp2) reg.vaddr.toBitVec s) := by
    rw [stepi_encodeMovz64 s base xTmp2 baseHi 2#2 (by decide) herr hpc hf0, hvaddr_hi]
  let s1 := stepi s
  have h1_err : r .ERR s1 = .None := by
    change r .ERR (stepi s) = .None; rw [hs1, r_of_w_different (by decide), r_of_w_different (by decide)]; exact herr
  have h1_pc : r .PC s1 = base + 4#64 := by change r .PC (stepi s) = _; rw [hs1, r_of_w_same]
  have h1_t1 : r (.GPR xTmp1) s1 = vaddr.toBitVec := by
    change r (.GPR xTmp1) (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_different (by decide)]; exact hxTmp1
  have h1_t2 : r (.GPR xTmp2) s1 = reg.vaddr.toBitVec := by
    change r (.GPR xTmp2) (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_same]
  have h1_prog : s1.program = s.program := by change (stepi s).program = _; rw [hs1, w_program, w_program]
  have h1_mem : s1.mem = s.mem := by change (stepi s).mem = _; rw [hs1, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]
  have h1_fr : ScratchFramePreserved s s1 := by
    refine ⟨h1_err, h1_mem, h1_prog, fun fld hpc' ht1 ht2 ht3 hn hz hc hv => ?_⟩
    change r fld (stepi s) = _; rw [hs1, r_of_w_different hpc', r_of_w_different ht2]
  -- Step 1: SUBS xTmp2, xTmp1, xTmp2
  have hf1 : fetch_inst (base + 4#64) s1 = some (encodeSubsReg64 xTmp2 xTmp1 xTmp2) := by
    rw [fetch_inst_from_program, h1_prog, ← fetch_inst_from_program]
    simpa [emitRegionCheckWords] using hprog.fetch_at 1 (by simp [emitRegionCheckWords])
  have hs2 : stepi s1 = w (.GPR xTmp2) (vaddr.toBitVec - reg.vaddr.toBitVec)
      (write_pstate (AddWithCarry vaddr.toBitVec (~~~reg.vaddr.toBitVec) 1#1).snd
        (w .PC (base + 8#64) s1)) := by
    rw [stepi_encodeSubsReg64 s1 (base + 4#64) xTmp2 xTmp1 xTmp2 (by decide) (by decide) (by decide) h1_err h1_pc hf1,
        h1_t1, h1_t2, bv64_add_assoc_const]
    rfl
  let s2 := stepi s1
  have h2_err : r .ERR s2 = .None := by
    change r .ERR (stepi s1) = .None
    rw [hs2, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide),
        r_of_w_different (by decide)]; exact h1_err
  have h2_pc : r .PC s2 = base + 8#64 := by
    change r .PC (stepi s1) = _
    rw [hs2, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_same]
  have h2_t1 : r (.GPR xTmp1) s2 = vaddr.toBitVec := by
    change r (.GPR xTmp1) (stepi s1) = _
    rw [hs2, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide),
        r_of_w_different (by decide)]; exact h1_t1
  have h2_t2 : r (.GPR xTmp2) s2 = vaddr.toBitVec - reg.vaddr.toBitVec := by
    change r (.GPR xTmp2) (stepi s1) = _; rw [hs2, r_of_w_same]
  have h2_c : r (.FLAG .C) s2 = (AddWithCarry vaddr.toBitVec (~~~reg.vaddr.toBitVec) 1#1).snd.c := by
    change r (.FLAG .C) (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_flag_c_write_pstate]
  have h2_prog : s2.program = s.program := by
    change (stepi s1).program = _; rw [hs2, w_program, program_write_pstate, w_program]; exact h1_prog
  have h2_mem : s2.mem = s.mem := by
    change (stepi s1).mem = _; rw [hs2, ArmState.mem_w_eq_mem, mem_write_pstate, ArmState.mem_w_eq_mem]; exact h1_mem
  have h2_fr : ScratchFramePreserved s s2 := by
    refine h1_fr.trans ⟨h2_err, by rw [h2_mem, h1_mem], by rw [h2_prog, h1_prog], fun fld hpc' ht1 ht2 ht3 hn hz hc hv => ?_⟩
    change r fld (stepi s1) = _
    rw [hs2, r_of_w_different ht2, r_write_pstate_other _ _ _ hn hz hc hv, r_of_w_different hpc']
  -- Step 2: B.LO +9 (base + 8 + 36 = base + 44)
  have hf2 : fetch_inst (base + 8#64) s2 = some (encodeBcond Cond.lo (BitVec.ofInt 19 9)) := by
    rw [fetch_inst_from_program, h2_prog, ← fetch_inst_from_program]
    simpa [emitRegionCheckWords] using hprog.fetch_at 2 (by simp [emitRegionCheckWords])
  have hs3 : stepi s2 = w .PC (if r (.FLAG .C) s2 ≠ 1#1 then base + 44#64 else base + 12#64) s2 := by
    rw [stepi_encodeBlo s2 (base + 8#64) (BitVec.ofInt 19 9) h2_err h2_pc hf2]
    have hb9 : BitVec.signExtend 64 (BitVec.ofInt 19 9 ++ 0b00#2) = 36#64 := by decide
    rw [hb9, bv64_add_assoc_const, bv64_add_assoc_const]
    rfl
  -- Branch 1: `vaddr ≥ reg.vaddr`?
  unfold MemRegion.offsetOf
  by_cases hge : vaddr ≥ reg.vaddr
  · simp only [hge, ↓reduceIte]
    have hle_bv : reg.vaddr.toBitVec ≤ vaddr.toBitVec := BitVec.le_def.mpr hge
    have hc1 : r (.FLAG .C) s2 = 1#1 := by rw [h2_c]; exact (addWithCarry_sub_c_iff _ _).mpr hle_bv
    have hs3' : stepi s2 = w .PC (base + 12#64) s2 := by rw [hs3]; simp [hc1]
    let s3 := stepi s2
    have h3_err : r .ERR s3 = .None := by change r .ERR (stepi s2) = _; rw [hs3', r_of_w_different (by decide)]; exact h2_err
    have h3_pc : r .PC s3 = base + 12#64 := by change r .PC (stepi s2) = _; rw [hs3', r_of_w_same]
    have h3_t1 : r (.GPR xTmp1) s3 = vaddr.toBitVec := by
      change r (.GPR xTmp1) (stepi s2) = _; rw [hs3', r_of_w_different (by decide)]; exact h2_t1
    have h3_t2 : r (.GPR xTmp2) s3 = vaddr.toBitVec - reg.vaddr.toBitVec := by
      change r (.GPR xTmp2) (stepi s2) = _; rw [hs3', r_of_w_different (by decide)]; exact h2_t2
    have h3_fr : ScratchFramePreserved s s3 :=
      h2_fr.trans ⟨h3_err, by change (stepi s2).mem = _; rw [hs3', ArmState.mem_w_eq_mem],
                   by change (stepi s2).program = _; rw [hs3', w_program],
                   fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s2) = _; rw [hs3', r_of_w_different hpc']⟩
    -- Step 3: LDR xTmp3, [xCtx, #lenOff12]
    have hf3 : fetch_inst (base + 12#64) s3 = some (encodeLdr64 xTmp3 xCtx lenOff12) := by
      rw [fetch_inst_from_program, h3_fr.2.2.1, ← fetch_inst_from_program]
      simpa [emitRegionCheckWords] using hprog.fetch_at 3 (by simp [emitRegionCheckWords])
    have h3_ctx : r (.GPR xCtx) s3 = r (.GPR xCtx) s :=
      h3_fr.2.2.2 (.GPR xCtx) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3_len : read_mem_bytes 8 (r (.GPR xCtx) s3 + ((BitVec.zeroExtend 64 lenOff12) <<< 3)) s3 =
        BitVec.ofNat 64 reg.data.size := by
      rw [h3_ctx, Memory.State.read_mem_bytes_eq_mem_read_bytes, h3_fr.2.1, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
      exact hlen
    have hs4 : stepi s3 = w .PC (base + 16#64) (w (.GPR xTmp3) (BitVec.ofNat 64 reg.data.size) s3) := by
      rw [stepi_encodeLdr64 s3 (base + 12#64) xTmp3 xCtx lenOff12 (by decide) (by decide) h3_err h3_pc hf3,
          h3_len, bv64_add_assoc_const]
      rfl
    let s4 := stepi s3
    have h4_err : r .ERR s4 = .None := by
      change r .ERR (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_err
    have h4_pc : r .PC s4 = base + 16#64 := by change r .PC (stepi s3) = _; rw [hs4, r_of_w_same]
    have h4_t1 : r (.GPR xTmp1) s4 = vaddr.toBitVec := by
      change r (.GPR xTmp1) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_t1
    have h4_t2 : r (.GPR xTmp2) s4 = vaddr.toBitVec - reg.vaddr.toBitVec := by
      change r (.GPR xTmp2) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_t2
    have h4_t3 : r (.GPR xTmp3) s4 = BitVec.ofNat 64 reg.data.size := by
      change r (.GPR xTmp3) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_same]
    have h4_fr : ScratchFramePreserved s s4 :=
      h3_fr.trans ⟨h4_err, by change (stepi s3).mem = _; rw [hs4, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem],
                   by change (stepi s3).program = _; rw [hs4, w_program, w_program],
                   fun fld hpc' _ _ ht3 _ _ _ _ => by change r fld (stepi s3) = _; rw [hs4, r_of_w_different hpc', r_of_w_different ht3]⟩
    -- Step 4: SUBS xTmp3, xTmp3, #accessBytes
    have hf4 : fetch_inst (base + 16#64) s4 = some (encodeSubsImm64 xTmp3 xTmp3 (BitVec.ofNat 12 mw.bytes.toNat) 0#1) := by
      rw [fetch_inst_from_program, h4_fr.2.2.1, ← fetch_inst_from_program]
      simpa [emitRegionCheckWords] using hprog.fetch_at 4 (by simp [emitRegionCheckWords])
    let bytes64 := BitVec.zeroExtend 64 (BitVec.ofNat 12 mw.bytes.toNat)
    have hs5 : stepi s4 = w (.GPR xTmp3) (BitVec.ofNat 64 reg.data.size - bytes64)
        (write_pstate (AddWithCarry (BitVec.ofNat 64 reg.data.size) (~~~bytes64) 1#1).snd
          (w .PC (base + 20#64) s4)) := by
      rw [stepi_encodeSubsImm64 s4 (base + 16#64) xTmp3 xTmp3 (BitVec.ofNat 12 mw.bytes.toNat) (by decide) h4_err h4_pc hf4,
          h4_t3, bv64_add_assoc_const]
      rfl
    let s5 := stepi s4
    have h5_err : r .ERR s5 = .None := by
      change r .ERR (stepi s4) = _
      rw [hs5, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide),
          r_of_w_different (by decide)]; exact h4_err
    have h5_pc : r .PC s5 = base + 20#64 := by
      change r .PC (stepi s4) = _
      rw [hs5, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_same]
    have h5_t1 : r (.GPR xTmp1) s5 = vaddr.toBitVec := by
      change r (.GPR xTmp1) (stepi s4) = _
      rw [hs5, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide),
          r_of_w_different (by decide)]; exact h4_t1
    have h5_t2 : r (.GPR xTmp2) s5 = vaddr.toBitVec - reg.vaddr.toBitVec := by
      change r (.GPR xTmp2) (stepi s4) = _
      rw [hs5, r_of_w_different (by decide), r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide),
          r_of_w_different (by decide)]; exact h4_t2
    have h5_t3 : r (.GPR xTmp3) s5 = BitVec.ofNat 64 reg.data.size - bytes64 := by
      change r (.GPR xTmp3) (stepi s4) = _; rw [hs5, r_of_w_same]
    have h5_c : r (.FLAG .C) s5 = (AddWithCarry (BitVec.ofNat 64 reg.data.size) (~~~bytes64) 1#1).snd.c := by
      change r (.FLAG .C) (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_flag_c_write_pstate]
    have h5_fr : ScratchFramePreserved s s5 :=
      h4_fr.trans ⟨h5_err, by change (stepi s4).mem = _; rw [hs5, ArmState.mem_w_eq_mem, mem_write_pstate, ArmState.mem_w_eq_mem],
                   by change (stepi s4).program = _; rw [hs5, w_program, program_write_pstate, w_program],
                   fun fld hpc' _ _ ht3 hn hz hc hv => by
                     change r fld (stepi s4) = _
                     rw [hs5, r_of_w_different ht3, r_write_pstate_other _ _ _ hn hz hc hv, r_of_w_different hpc']⟩
    -- Step 5: B.LO +6 (base + 20 + 24 = base + 44)
    have hf5 : fetch_inst (base + 20#64) s5 = some (encodeBcond Cond.lo (BitVec.ofInt 19 6)) := by
      rw [fetch_inst_from_program, h5_fr.2.2.1, ← fetch_inst_from_program]
      simpa [emitRegionCheckWords] using hprog.fetch_at 5 (by simp [emitRegionCheckWords])
    have hs6 : stepi s5 = w .PC (if r (.FLAG .C) s5 ≠ 1#1 then base + 44#64 else base + 24#64) s5 := by
      rw [stepi_encodeBlo s5 (base + 20#64) (BitVec.ofInt 19 6) h5_err h5_pc hf5]
      have hb6 : BitVec.signExtend 64 (BitVec.ofInt 19 6 ++ 0b00#2) = 24#64 := by decide
      rw [hb6, bv64_add_assoc_const, bv64_add_assoc_const]
      rfl
    -- Branch 2: `mw.bytes.toNat ≤ reg.data.size`?
    by_cases hlen_ge : mw.bytes.toNat ≤ reg.data.size
    · have hle_len : bytes64 ≤ BitVec.ofNat 64 reg.data.size := BitVec.le_def.mpr (by rw [hbytes_zext, hlen_toNat]; exact hlen_ge)
      have hc5 : r (.FLAG .C) s5 = 1#1 := by rw [h5_c]; exact (addWithCarry_sub_c_iff _ _).mpr hle_len
      have hs6' : stepi s5 = w .PC (base + 24#64) s5 := by rw [hs6]; simp [hc5]
      let s6 := stepi s5
      have h6_err : r .ERR s6 = .None := by change r .ERR (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_err
      have h6_pc : r .PC s6 = base + 24#64 := by change r .PC (stepi s5) = _; rw [hs6', r_of_w_same]
      have h6_t1 : r (.GPR xTmp1) s6 = vaddr.toBitVec := by
        change r (.GPR xTmp1) (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_t1
      have h6_t2 : r (.GPR xTmp2) s6 = vaddr.toBitVec - reg.vaddr.toBitVec := by
        change r (.GPR xTmp2) (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_t2
      have h6_t3 : r (.GPR xTmp3) s6 = BitVec.ofNat 64 reg.data.size - bytes64 := by
        change r (.GPR xTmp3) (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_t3
      have h6_fr : ScratchFramePreserved s s6 :=
        h5_fr.trans ⟨h6_err, by change (stepi s5).mem = _; rw [hs6', ArmState.mem_w_eq_mem],
                     by change (stepi s5).program = _; rw [hs6', w_program],
                     fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s5) = _; rw [hs6', r_of_w_different hpc']⟩
      -- Step 6: CMP xTmp2, xTmp3
      have hf6 : fetch_inst (base + 24#64) s6 = some (encodeCmpReg64 xTmp2 xTmp3) := by
        rw [fetch_inst_from_program, h6_fr.2.2.1, ← fetch_inst_from_program]
        simpa [emitRegionCheckWords] using hprog.fetch_at 6 (by simp [emitRegionCheckWords])
      let diffBv := vaddr.toBitVec - reg.vaddr.toBitVec
      let maxOffBv := BitVec.ofNat 64 reg.data.size - bytes64
      have hs7 : stepi s6 = write_pstate (AddWithCarry diffBv (~~~maxOffBv) 1#1).snd (w .PC (base + 28#64) s6) := by
        rw [stepi_encodeCmpReg64 s6 (base + 24#64) xTmp2 xTmp3 (by decide) (by decide) h6_err h6_pc hf6,
            h6_t2, h6_t3, bv64_add_assoc_const]
        rfl
      let s7 := stepi s6
      have h7_err : r .ERR s7 = .None := by
        change r .ERR (stepi s6) = _
        rw [hs7, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_different (by decide)]; exact h6_err
      have h7_pc : r .PC s7 = base + 28#64 := by
        change r .PC (stepi s6) = _
        rw [hs7, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_same]
      have h7_t1 : r (.GPR xTmp1) s7 = vaddr.toBitVec := by
        change r (.GPR xTmp1) (stepi s6) = _
        rw [hs7, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_different (by decide)]; exact h6_t1
      have h7_t2 : r (.GPR xTmp2) s7 = diffBv := by
        change r (.GPR xTmp2) (stepi s6) = _
        rw [hs7, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_different (by decide)]; exact h6_t2
      have h7_c : r (.FLAG .C) s7 = (AddWithCarry diffBv (~~~maxOffBv) 1#1).snd.c := by
        change r (.FLAG .C) (stepi s6) = _; rw [hs7, r_flag_c_write_pstate]
      have h7_z : r (.FLAG .Z) s7 = (AddWithCarry diffBv (~~~maxOffBv) 1#1).snd.z := by
        change r (.FLAG .Z) (stepi s6) = _; rw [hs7, r_flag_z_write_pstate]
      have h7_fr : ScratchFramePreserved s s7 :=
        h6_fr.trans ⟨h7_err, by change (stepi s6).mem = _; rw [hs7, mem_write_pstate, ArmState.mem_w_eq_mem],
                     by change (stepi s6).program = _; rw [hs7, program_write_pstate, w_program],
                     fun fld hpc' _ _ _ hn hz hc hv => by
                       change r fld (stepi s6) = _
                       rw [hs7, r_write_pstate_other _ _ _ hn hz hc hv, r_of_w_different hpc']⟩
      -- Step 7: B.HI +4 (base + 28 + 16 = base + 44)
      have hf7 : fetch_inst (base + 28#64) s7 = some (encodeBcond Cond.hi (BitVec.ofInt 19 4)) := by
        rw [fetch_inst_from_program, h7_fr.2.2.1, ← fetch_inst_from_program]
        simpa [emitRegionCheckWords] using hprog.fetch_at 7 (by simp [emitRegionCheckWords])
      have hs8 : stepi s7 = w .PC (if r (.FLAG .C) s7 = 1#1 ∧ r (.FLAG .Z) s7 = 0#1 then base + 44#64 else base + 32#64) s7 := by
        rw [stepi_encodeBhi s7 (base + 28#64) (BitVec.ofInt 19 4) h7_err h7_pc hf7]
        have hb4 : BitVec.signExtend 64 (BitVec.ofInt 19 4 ++ 0b00#2) = 16#64 := by decide
        rw [hb4, bv64_add_assoc_const, bv64_add_assoc_const]
        rfl
      have hmax_toNat : maxOffBv.toNat = reg.data.size - mw.bytes.toNat := by
        change (BitVec.ofNat 64 reg.data.size - bytes64).toNat = _
        rw [BitVec.toNat_sub_of_le hle_len, hlen_toNat, hbytes_zext]
      have hdiff_toNat : diffBv.toNat = (vaddr - reg.vaddr).toNat := rfl
      -- Branch 3: `(vaddr - reg.vaddr).toNat + mw.bytes.toNat ≤ reg.data.size`?
      by_cases hin : (vaddr - reg.vaddr).toNat + mw.bytes.toNat ≤ reg.data.size
      · simp only [hin, ↓reduceIte]
        have hnot_hi : ¬ (r (.FLAG .C) s7 = 1#1 ∧ r (.FLAG .Z) s7 = 0#1) := by
          rw [h7_c, h7_z, addWithCarry_sub_hi_iff, BitVec.ult, decide_eq_true_eq, hmax_toNat, hdiff_toNat]
          omega
        have hs8' : stepi s7 = w .PC (base + 32#64) s7 := by rw [hs8]; simp [hnot_hi]
        let s8 := stepi s7
        have h8_err : r .ERR s8 = .None := by change r .ERR (stepi s7) = _; rw [hs8', r_of_w_different (by decide)]; exact h7_err
        have h8_pc : r .PC s8 = base + 32#64 := by change r .PC (stepi s7) = _; rw [hs8', r_of_w_same]
        have h8_t2 : r (.GPR xTmp2) s8 = diffBv := by
          change r (.GPR xTmp2) (stepi s7) = _; rw [hs8', r_of_w_different (by decide)]; exact h7_t2
        have h8_fr : ScratchFramePreserved s s8 :=
          h7_fr.trans ⟨h8_err, by change (stepi s7).mem = _; rw [hs8', ArmState.mem_w_eq_mem],
                       by change (stepi s7).program = _; rw [hs8', w_program],
                       fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s7) = _; rw [hs8', r_of_w_different hpc']⟩
        -- Step 8: LDR xTmp3, [xCtx, #ptrOff12]
        have hf8 : fetch_inst (base + 32#64) s8 = some (encodeLdr64 xTmp3 xCtx ptrOff12) := by
          rw [fetch_inst_from_program, h8_fr.2.2.1, ← fetch_inst_from_program]
          simpa [emitRegionCheckWords] using hprog.fetch_at 8 (by simp [emitRegionCheckWords])
        have h8_ctx : r (.GPR xCtx) s8 = r (.GPR xCtx) s :=
          h8_fr.2.2.2 (.GPR xCtx) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h8_ptr : read_mem_bytes 8 (r (.GPR xCtx) s8 + ((BitVec.zeroExtend 64 ptrOff12) <<< 3)) s8 = hostPtr := by
          rw [h8_ctx, Memory.State.read_mem_bytes_eq_mem_read_bytes, h8_fr.2.1, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
          exact hptr
        have hs9 : stepi s8 = w .PC (base + 36#64) (w (.GPR xTmp3) hostPtr s8) := by
          rw [stepi_encodeLdr64 s8 (base + 32#64) xTmp3 xCtx ptrOff12 (by decide) (by decide) h8_err h8_pc hf8,
              h8_ptr, bv64_add_assoc_const]
          rfl
        let s9 := stepi s8
        have h9_err : r .ERR s9 = .None := by
          change r .ERR (stepi s8) = _; rw [hs9, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h8_err
        have h9_pc : r .PC s9 = base + 36#64 := by change r .PC (stepi s8) = _; rw [hs9, r_of_w_same]
        have h9_t2 : r (.GPR xTmp2) s9 = diffBv := by
          change r (.GPR xTmp2) (stepi s8) = _; rw [hs9, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h8_t2
        have h9_t3 : r (.GPR xTmp3) s9 = hostPtr := by
          change r (.GPR xTmp3) (stepi s8) = _; rw [hs9, r_of_w_different (by decide), r_of_w_same]
        have h9_fr : ScratchFramePreserved s s9 :=
          h8_fr.trans ⟨h9_err, by change (stepi s8).mem = _; rw [hs9, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem],
                       by change (stepi s8).program = _; rw [hs9, w_program, w_program],
                       fun fld hpc' _ _ ht3 _ _ _ _ => by change r fld (stepi s8) = _; rw [hs9, r_of_w_different hpc', r_of_w_different ht3]⟩
        -- Step 9: ADD xTmp1, xTmp3, xTmp2
        have hf9 : fetch_inst (base + 36#64) s9 = some (encodeAddReg64 xTmp1 xTmp3 xTmp2) := by
          rw [fetch_inst_from_program, h9_fr.2.2.1, ← fetch_inst_from_program]
          simpa [emitRegionCheckWords] using hprog.fetch_at 9 (by simp [emitRegionCheckWords])
        have hs10 : stepi s9 = w (.GPR xTmp1) (hostPtr + diffBv) (w .PC (base + 40#64) s9) := by
          rw [stepi_encodeAddReg64 s9 (base + 36#64) xTmp1 xTmp3 xTmp2 (by decide) (by decide) (by decide) h9_err h9_pc hf9,
              h9_t3, h9_t2, bv64_add_assoc_const]
          rfl
        let s10 := stepi s9
        have h10_err : r .ERR s10 = .None := by
          change r .ERR (stepi s9) = _; rw [hs10, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h9_err
        have h10_pc : r .PC s10 = base + 40#64 := by
          change r .PC (stepi s9) = _; rw [hs10, r_of_w_different (by decide), r_of_w_same]
        have h10_t1 : r (.GPR xTmp1) s10 = hostPtr + diffBv := by
          change r (.GPR xTmp1) (stepi s9) = _; rw [hs10, r_of_w_same]
        have h10_fr : ScratchFramePreserved s s10 :=
          h9_fr.trans ⟨h10_err, by change (stepi s9).mem = _; rw [hs10, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem],
                       by change (stepi s9).program = _; rw [hs10, w_program, w_program],
                       fun fld hpc' ht1 _ _ _ _ _ _ => by change r fld (stepi s9) = _; rw [hs10, r_of_w_different ht1, r_of_w_different hpc']⟩
        -- Step 10: B doneRel26
        have hf10 : fetch_inst (base + 40#64) s10 = some (encodeB doneRel26) := by
          rw [fetch_inst_from_program, h10_fr.2.2.1, ← fetch_inst_from_program]
          simpa [emitRegionCheckWords] using hprog.fetch_at 10 (by simp [emitRegionCheckWords])
        have hs11 : stepi s10 = w .PC ((base + 40#64) + BitVec.signExtend 64 (doneRel26 ++ 0b00#2)) s10 :=
          stepi_encodeB s10 (base + 40#64) doneRel26 h10_err h10_pc hf10
        let s11 := stepi s10
        have h11_err : r .ERR s11 = .None := by
          change r .ERR (stepi s10) = _; rw [hs11, r_of_w_different (by decide)]; exact h10_err
        have h11_fr : ScratchFramePreserved s s11 :=
          h10_fr.trans ⟨h11_err, by change (stepi s10).mem = _; rw [hs11, ArmState.mem_w_eq_mem],
                        by change (stepi s10).program = _; rw [hs11, w_program],
                        fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s10) = _; rw [hs11, r_of_w_different hpc']⟩
        have hdiff_ofNat : diffBv = BitVec.ofNat 64 (vaddr - reg.vaddr).toNat := by
          apply BitVec.eq_of_toNat_eq
          have hlt : (vaddr - reg.vaddr).toNat < 2 ^ 64 := (vaddr - reg.vaddr).toBitVec.isLt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rfl
        refine ⟨h11_fr, ?_, ?_⟩
        · change r (.GPR xTmp1) (stepi s10) = _
          rw [hs11, r_of_w_different (by decide), h10_t1, hdiff_ofNat]
        · change r .PC (stepi s10) = _; rw [hs11, r_of_w_same]
      · -- Miss at Step 7 (`off > len - bytes`): k = 8
        simp only [hin, ↓reduceIte]
        have hhi_yes : r (.FLAG .C) s7 = 1#1 ∧ r (.FLAG .Z) s7 = 0#1 := by
          rw [h7_c, h7_z, addWithCarry_sub_hi_iff, BitVec.ult, decide_eq_true_eq, hmax_toNat, hdiff_toNat]
          omega
        have hs8' : stepi s7 = w .PC (base + 44#64) s7 := by rw [hs8]; simp [hhi_yes]
        refine ⟨8, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
        · exact h7_fr.trans ⟨by change r .ERR (stepi s7) = _; rw [hs8', r_of_w_different (by decide)]; exact h7_err,
                             by change (stepi s7).mem = _; rw [hs8', ArmState.mem_w_eq_mem],
                             by change (stepi s7).program = _; rw [hs8', w_program],
                             fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s7) = _; rw [hs8', r_of_w_different hpc']⟩
        · change r (.GPR xTmp1) (stepi s7) = _; rw [hs8', r_of_w_different (by decide)]; exact h7_t1
        · change r .PC (stepi s7) = _; rw [hs8', r_of_w_same]
    · -- Miss at Step 5 (`reg.data.size < mw.bytes.toNat`): k = 6
      have hnot_in : ¬ ((vaddr - reg.vaddr).toNat + mw.bytes.toNat ≤ reg.data.size) := by omega
      simp only [hnot_in, ↓reduceIte]
      have hnc5 : r (.FLAG .C) s5 ≠ 1#1 := by
        rw [h5_c]; intro h1
        have hle := (addWithCarry_sub_c_iff _ _).mp h1
        have := BitVec.le_def.mp hle
        rw [hbytes_zext, hlen_toNat] at this; omega
      have hs6' : stepi s5 = w .PC (base + 44#64) s5 := by rw [hs6]; simp [hnc5]
      refine ⟨6, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
      · exact h5_fr.trans ⟨by change r .ERR (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_err,
                           by change (stepi s5).mem = _; rw [hs6', ArmState.mem_w_eq_mem],
                           by change (stepi s5).program = _; rw [hs6', w_program],
                           fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s5) = _; rw [hs6', r_of_w_different hpc']⟩
      · change r (.GPR xTmp1) (stepi s5) = _; rw [hs6', r_of_w_different (by decide)]; exact h5_t1
      · change r .PC (stepi s5) = _; rw [hs6', r_of_w_same]
  · -- Miss at Step 2 (`vaddr < reg.vaddr`): k = 3
    simp only [hge, ↓reduceIte]
    have hnc2 : r (.FLAG .C) s2 ≠ 1#1 := by
      rw [h2_c]; intro h1
      have hle := (addWithCarry_sub_c_iff _ _).mp h1
      exact hge (BitVec.le_def.mp hle)
    have hs3' : stepi s2 = w .PC (base + 44#64) s2 := by rw [hs3]; simp [hnc2]
    refine ⟨3, Or.inl rfl, ?_, ?_, ?_⟩
    · exact h2_fr.trans ⟨by change r .ERR (stepi s2) = _; rw [hs3', r_of_w_different (by decide)]; exact h2_err,
                         by change (stepi s2).mem = _; rw [hs3', ArmState.mem_w_eq_mem],
                         by change (stepi s2).program = _; rw [hs3', w_program],
                         fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s2) = _; rw [hs3', r_of_w_different hpc']⟩
    · change r (.GPR xTmp1) (stepi s2) = _; rw [hs3', r_of_w_different (by decide)]; exact h2_t1
    · change r .PC (stepi s2) = _; rw [hs3', r_of_w_same]

/-- Full 4-region Solana sBPF runtime virtual-to-host address translation sequence:
checks `stack` → `input` → `heap` (and `rodata` iff `isWrite = false`), ending with `B trapRel26`.
Loads go through the regions (`*_ptr`, `*_len`), stores through the store views (`*_wptr`,
`*_wlen`; `wlen` is `0` for a read-only region).
Length = `34` words (`136` bytes) for writes (`isWrite = true`), `45` words (`180` bytes) for reads (`isWrite = false`). -/
def emitMemTranslateWords (isWrite : Bool) (mw : MemWidth) (trapRel26 : BitVec 26) : List (BitVec 32) :=
  let nb := BitVec.ofNat 12 mw.bytes.toNat
  if isWrite then
    emitRegionCheckWords 2#16 25#12 26#12 nb (BitVec.ofInt 26 24) ++
    emitRegionCheckWords 4#16 29#12 30#12 nb (BitVec.ofInt 26 13) ++
    emitRegionCheckWords 3#16 27#12 28#12 nb (BitVec.ofInt 26 2) ++
    [encodeB trapRel26]
  else
    emitRegionCheckWords 2#16 15#12 16#12 nb (BitVec.ofInt 26 35) ++
    emitRegionCheckWords 4#16 19#12 20#12 nb (BitVec.ofInt 26 24) ++
    emitRegionCheckWords 3#16 17#12 18#12 nb (BitVec.ofInt 26 13) ++
    emitRegionCheckWords 1#16 13#12 14#12 nb (BitVec.ofInt 26 2) ++
    [encodeB trapRel26]

@[simp] theorem emitMemTranslateWords_len_true (mw : MemWidth) (trapRel26 : BitVec 26) :
    (emitMemTranslateWords true mw trapRel26).length = 34 := by
  simp [emitMemTranslateWords]

@[simp] theorem emitMemTranslateWords_len_false (mw : MemWidth) (trapRel26 : BitVec 26) :
    (emitMemTranslateWords false mw trapRel26).length = 45 := by
  simp [emitMemTranslateWords]

private theorem partInstall_hi32_1 : BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 1#16 (BitVec.zero 64) = (0x100000000 : UInt64).toBitVec := by decide
private theorem partInstall_hi32_2 : BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 2#16 (BitVec.zero 64) = (0x200000000 : UInt64).toBitVec := by decide
private theorem partInstall_hi32_3 : BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 3#16 (BitVec.zero 64) = (0x300000000 : UInt64).toBitVec := by decide
private theorem partInstall_hi32_4 : BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 4#16 (BitVec.zero 64) = (0x400000000 : UInt64).toBitVec := by decide

private theorem ctx_off_13 : (BitVec.zeroExtend 64 13#12) <<< 3 = 104#64 := by decide
private theorem ctx_off_14 : (BitVec.zeroExtend 64 14#12) <<< 3 = 112#64 := by decide
private theorem ctx_off_15 : (BitVec.zeroExtend 64 15#12) <<< 3 = 120#64 := by decide
private theorem ctx_off_16 : (BitVec.zeroExtend 64 16#12) <<< 3 = 128#64 := by decide
private theorem ctx_off_17 : (BitVec.zeroExtend 64 17#12) <<< 3 = 136#64 := by decide
private theorem ctx_off_18 : (BitVec.zeroExtend 64 18#12) <<< 3 = 144#64 := by decide
private theorem ctx_off_19 : (BitVec.zeroExtend 64 19#12) <<< 3 = 152#64 := by decide
private theorem ctx_off_20 : (BitVec.zeroExtend 64 20#12) <<< 3 = 160#64 := by decide

private theorem guestMem_load_eq_readRegionBytes (m : Sbpf.GuestMem) (mw : MemWidth) (vaddr : UInt64) :
    m.load mw vaddr =
      match m.stack.offsetOf vaddr mw.bytes with
      | some off => some (readRegionBytes m.stack mw off)
      | none =>
        match m.input.offsetOf vaddr mw.bytes with
        | some off => some (readRegionBytes m.input mw off)
        | none =>
          match m.heap.offsetOf vaddr mw.bytes with
          | some off => some (readRegionBytes m.heap mw off)
          | none =>
            match m.rodata.offsetOf vaddr mw.bytes with
            | some off => some (readRegionBytes m.rodata mw off)
            | none => none := by
  unfold GuestMem.load
  dsimp only
  cases h1 : m.stack.offsetOf vaddr mw.bytes
  · cases h2 : m.input.offsetOf vaddr mw.bytes
    · cases h3 : m.heap.offsetOf vaddr mw.bytes
      · cases h4 : m.rodata.offsetOf vaddr mw.bytes
        · simp [h1, h2, h3, h4]
        · cases mw <;> simp [h1, h2, h3, h4, readRegionBytes]
      · cases mw <;> simp [h1, h2, h3, readRegionBytes]
    · cases mw <;> simp [h1, h2, readRegionBytes]
  · cases mw <;> simp [h1, readRegionBytes]

/-- **Universal 4-Region Read Translation Theorem (`emitMemTranslate_read_lnsym_sound`):**
For ALL `m : GuestMem` (with standard Solana virtual bases), `mw : MemWidth`, and `vaddr : UInt64`:
- If `m.load mw vaddr = some v`: unmodified `LNSym` `run k s` reaches `base + 180#64` with
  `xTmp1 = arena.regionPtr rid + off` whose host `read_mem_bytes` equals `v.toBitVec`!
- If `m.load mw vaddr = none`: unmodified `LNSym` `run k s` reaches `trapAddr` (`.accessViolation`)
  preserving all architectural registers and guest memory! -/
theorem emitMemTranslate_read_lnsym_sound
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) (base : BitVec 64)
    (mw : MemWidth) (trapRel26 : BitVec 26) (vaddr : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hvaddr : StandardGuestVaddrs m)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (herr : r .ERR s = .None)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hprog : ProgramLoadedAt s base (emitMemTranslateWords false mw trapRel26)) :
    let trapAddr := (base + 176#64) + BitVec.signExtend 64 (trapRel26 ++ 0b00#2)
    match m.load mw vaddr with
    | some v =>
      ∃ (k : Nat) (rid : MemRegionId) (off : Nat),
        let s' := run k s
        ScratchFramePreserved s s' ∧
        (getRegion m rid).offsetOf vaddr mw.bytes = some off ∧
        off + mw.bytes.toNat ≤ (getRegion m rid).data.size ∧
        r (.GPR xTmp1) s' = arena.regionPtr rid + BitVec.ofNat 64 off ∧
        BitVec.setWidth 64 (read_mem_bytes mw.bytes.toNat (r (.GPR xTmp1) s') s') = v.toBitVec ∧
        r .PC s' = base + 180#64
    | none =>
      ∃ k : Nat,
        let s' := run k s
        ScratchFramePreserved s s' ∧
        r .PC s' = trapAddr := by
  intro trapAddr
  obtain ⟨hroV, hstV, hhpV, hinV⟩ := hvaddr
  obtain ⟨hroS, _, hroB, hstS, _, hstB, hhpS, _, hhpB, hinS, _, hinB⟩ := hmap
  obtain ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩ := hctx
  have hro_lt : m.rodata.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .rodata; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hst_lt : m.stack.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .stack; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hhp_lt : m.heap.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .heap; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hin_lt : m.input.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .input; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  -- Split `ProgramLoadedAt` into the 4 region-check slices + final `B trapRel26`
  unfold emitMemTranslateWords at hprog
  simp only [Bool.false_eq_true, ↓reduceIte] at hprog
  have hp_st : ProgramLoadedAt s base (emitRegionCheckWords 2#16 15#12 16#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 35)) :=
    hprog.append_left.append_left.append_left.append_left
  have hp_in : ProgramLoadedAt s (base + 44#64) (emitRegionCheckWords 4#16 19#12 20#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 24)) := by
    simpa [List.length_append] using hprog.append_left.append_left.append_left.append_right
  have hp_hp : ProgramLoadedAt s (base + 88#64) (emitRegionCheckWords 3#16 17#12 18#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 13)) := by
    simpa [List.length_append] using hprog.append_left.append_left.append_right
  have hp_ro : ProgramLoadedAt s (base + 132#64) (emitRegionCheckWords 1#16 13#12 14#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 2)) := by
    simpa [List.length_append] using hprog.append_left.append_right
  have hp_tr : fetch_inst (base + 176#64) s = some (encodeB trapRel26) := by
    have h := hprog.append_right
    simp only [List.length_append, emitRegionCheckWords_length] at h
    simpa using h.fetch_zero
  -- Check 1: stack
  have hchk_st := regionCheck_lnsym_sound s base m.stack 2#16 15#12 16#12 arena.stackPtr mw (BitVec.ofInt 26 35) vaddr
    (by rw [hstV]; exact partInstall_hi32_2) hst_lt herr hpc hxTmp1
    (by rw [hctx0, ctx_off_15]; exact hstP) (by rw [hctx0, ctx_off_16, hstS]; exact hstL) hp_st
  rw [guestMem_load_eq_readRegionBytes]
  cases hst_off : m.stack.offsetOf vaddr mw.bytes with
  | some off =>
    simp only [hst_off] at hchk_st ⊢
    obtain ⟨hfr, hxt, hpc'⟩ := hchk_st
    have hb := memRegion_offsetOf_bounds hst_off
    have hpc_done : r .PC (run 11 s) = base + 180#64 := by
      rw [hpc', show BitVec.signExtend 64 (BitVec.ofInt 26 35 ++ 0b00#2) = 140#64 by decide, bv64_add_assoc_const]; rfl
    refine ⟨11, .stack, off, hfr, hst_off, hb, hxt, ?_, hpc_done⟩
    rw [hxt]
    exact lnsym_read_mem_bytes_eq_readRegionBytes (run 11 s) arena.stackPtr m.stack mw off
      (fun k hk => by rw [hfr.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstB (off + k) (by omega))
  | none =>
    simp only [hst_off] at hchk_st ⊢
    obtain ⟨k1, _, hfr1, hxt1, hpc1⟩ := hchk_st
    let s1 := run k1 s
    have h1_ctx := hfr1.preserves_ctx ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩
    -- Check 2: input
    have hchk_in := regionCheck_lnsym_sound s1 (base + 44#64) m.input 4#16 19#12 20#12 arena.inputPtr mw (BitVec.ofInt 26 24) vaddr
      (by rw [hinV]; exact partInstall_hi32_4) hin_lt hfr1.1 hpc1 hxt1
      (by rw [h1_ctx.1, ctx_off_19]; exact h1_ctx.2.2.2.2.2.2.2.1)
      (by rw [h1_ctx.1, ctx_off_20, hinS]; exact h1_ctx.2.2.2.2.2.2.2.2)
      (hfr1.preserves_prog hp_in)
    cases hin_off : m.input.offsetOf vaddr mw.bytes with
    | some off =>
      simp only [hin_off] at hchk_in ⊢
      obtain ⟨hfr2, hxt2, hpc2⟩ := hchk_in
      have hb := memRegion_offsetOf_bounds hin_off
      have hpc_done : r .PC (run (k1 + 11) s) = base + 180#64 := by
        rw [lnsym_run_add, hpc2, show BitVec.signExtend 64 (BitVec.ofInt 26 24 ++ 0b00#2) = 96#64 by decide,
            bv64_add_assoc_const, bv64_add_assoc_const]; rfl
      have hfr12 : ScratchFramePreserved s (run (k1 + 11) s) := by rw [lnsym_run_add]; exact hfr1.trans hfr2
      refine ⟨k1 + 11, .input, off, hfr12, hin_off, hb, by rw [lnsym_run_add]; exact hxt2, ?_, hpc_done⟩
      rw [lnsym_run_add, hxt2]
      exact lnsym_read_mem_bytes_eq_readRegionBytes (run 11 s1) arena.inputPtr m.input mw off
        (fun k hk => by rw [hfr2.2.1, hfr1.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hinB (off + k) (by omega))
    | none =>
      simp only [hin_off] at hchk_in ⊢
      obtain ⟨k2, _, hfr2, hxt2, hpc2⟩ := hchk_in
      let s2 := run k2 s1
      have hfr12 : ScratchFramePreserved s s2 := hfr1.trans hfr2
      have h2_ctx := hfr12.preserves_ctx ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩
      have hpc2' : r .PC s2 = base + 88#64 := by rw [hpc2, bv64_add_assoc_const]; rfl
      -- Check 3: heap
      have hchk_hp := regionCheck_lnsym_sound s2 (base + 88#64) m.heap 3#16 17#12 18#12 arena.heapPtr mw (BitVec.ofInt 26 13) vaddr
        (by rw [hhpV]; exact partInstall_hi32_3) hhp_lt hfr12.1 hpc2' hxt2
        (by rw [h2_ctx.1, ctx_off_17]; exact h2_ctx.2.2.2.2.2.1)
        (by rw [h2_ctx.1, ctx_off_18, hhpS]; exact h2_ctx.2.2.2.2.2.2.1)
        (hfr12.preserves_prog hp_hp)
      cases hhp_off : m.heap.offsetOf vaddr mw.bytes with
      | some off =>
        simp only [hhp_off] at hchk_hp ⊢
        obtain ⟨hfr3, hxt3, hpc3⟩ := hchk_hp
        have hb := memRegion_offsetOf_bounds hhp_off
        have hpc_done : r .PC (run (k1 + k2 + 11) s) = base + 180#64 := by
          rw [lnsym_run_add, lnsym_run_add, hpc3, show BitVec.signExtend 64 (BitVec.ofInt 26 13 ++ 0b00#2) = 52#64 by decide,
              bv64_add_assoc_const, bv64_add_assoc_const]; rfl
        have hfr123 : ScratchFramePreserved s (run (k1 + k2 + 11) s) := by
          rw [lnsym_run_add, lnsym_run_add]; exact hfr12.trans hfr3
        refine ⟨k1 + k2 + 11, .heap, off, hfr123, hhp_off, hb, by rw [lnsym_run_add, lnsym_run_add]; exact hxt3, ?_, hpc_done⟩
        rw [lnsym_run_add, lnsym_run_add, hxt3]
        exact lnsym_read_mem_bytes_eq_readRegionBytes (run 11 s2) arena.heapPtr m.heap mw off
          (fun k hk => by rw [hfr3.2.1, hfr12.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhpB (off + k) (by omega))
      | none =>
        simp only [hhp_off] at hchk_hp ⊢
        obtain ⟨k3, _, hfr3, hxt3, hpc3⟩ := hchk_hp
        let s3 := run k3 s2
        have hfr123 : ScratchFramePreserved s s3 := hfr12.trans hfr3
        have h3_ctx := hfr123.preserves_ctx ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩
        have hpc3' : r .PC s3 = base + 132#64 := by rw [hpc3, bv64_add_assoc_const]; rfl
        -- Check 4: rodata
        have hchk_ro := regionCheck_lnsym_sound s3 (base + 132#64) m.rodata 1#16 13#12 14#12 arena.rodataPtr mw (BitVec.ofInt 26 2) vaddr
          (by rw [hroV]; exact partInstall_hi32_1) hro_lt hfr123.1 hpc3' hxt3
          (by rw [h3_ctx.1, ctx_off_13]; exact h3_ctx.2.1)
          (by rw [h3_ctx.1, ctx_off_14, hroS]; exact h3_ctx.2.2.1)
          (hfr123.preserves_prog hp_ro)
        cases hro_off : m.rodata.offsetOf vaddr mw.bytes with
        | some off =>
          simp only [hro_off] at hchk_ro ⊢
          obtain ⟨hfr4, hxt4, hpc4⟩ := hchk_ro
          have hb := memRegion_offsetOf_bounds hro_off
          have hpc_done : r .PC (run (k1 + k2 + k3 + 11) s) = base + 180#64 := by
            rw [lnsym_run_add, lnsym_run_add, lnsym_run_add, hpc4,
                show BitVec.signExtend 64 (BitVec.ofInt 26 2 ++ 0b00#2) = 8#64 by decide,
                bv64_add_assoc_const, bv64_add_assoc_const]; rfl
          have hfr1234 : ScratchFramePreserved s (run (k1 + k2 + k3 + 11) s) := by
            rw [lnsym_run_add, lnsym_run_add, lnsym_run_add]; exact hfr123.trans hfr4
          refine ⟨k1 + k2 + k3 + 11, .rodata, off, hfr1234, hro_off, hb,
                  by rw [lnsym_run_add, lnsym_run_add, lnsym_run_add]; exact hxt4, ?_, hpc_done⟩
          rw [lnsym_run_add, lnsym_run_add, lnsym_run_add, hxt4]
          exact lnsym_read_mem_bytes_eq_readRegionBytes (run 11 s3) arena.rodataPtr m.rodata mw off
            (fun k hk => by rw [hfr4.2.1, hfr123.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hroB (off + k) (by omega))
        | none =>
          simp only [hro_off] at hchk_ro ⊢
          obtain ⟨k4, _, hfr4, _, hpc4⟩ := hchk_ro
          let s4 := run k4 s3
          have hfr1234 : ScratchFramePreserved s s4 := hfr123.trans hfr4
          have hpc4' : r .PC s4 = base + 176#64 := by rw [hpc4, bv64_add_assoc_const]; rfl
          have hf_tr4 : fetch_inst (base + 176#64) s4 = some (encodeB trapRel26) := by
            rw [fetch_inst_from_program, hfr1234.2.2.1, ← fetch_inst_from_program]; exact hp_tr
          have hs_tr : stepi s4 = w .PC trapAddr s4 :=
            stepi_encodeB s4 (base + 176#64) trapRel26 hfr1234.1 hpc4' hf_tr4
          refine ⟨k1 + k2 + k3 + k4 + 1, ?_, ?_⟩
          · rw [lnsym_run_add, lnsym_run_add, lnsym_run_add, lnsym_run_add]
            exact hfr1234.trans ⟨by change r .ERR (stepi s4) = _; rw [hs_tr, r_of_w_different (by decide)]; exact hfr1234.1,
                                 by change (stepi s4).mem = _; rw [hs_tr, ArmState.mem_w_eq_mem],
                                 by change (stepi s4).program = _; rw [hs_tr, w_program],
                                 fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s4) = _; rw [hs_tr, r_of_w_different hpc']⟩
          · rw [lnsym_run_add, lnsym_run_add, lnsym_run_add, lnsym_run_add]
            change r .PC (stepi s4) = _; rw [hs_tr, r_of_w_same]

/-! ### Store path: per-region write lengths

The store path checks the candidate regions against `TrjittNativeCtx.{stack,input,heap}_wlen`
(`CtxWriteLensLoaded`), which is `0` for a read-only region, so a read-only region is absent from
the store path. `writeView` is a region as the store path sees it and `nativeStoreTarget` the
region and offset the store path resolves an access to. `guestMem_store_eq_nativeStoreTarget`
proves that this is `GuestMem.store` for solana-sbpf's region layout (one 4 GiB slot per region,
`StandardGuestSizes`): a store into a read-only region misses every other region too. -/

/-- A guest region as the store path sees it: without bytes when it is not writable. -/
def writeView (r : Sbpf.MemRegion) (wr : Bool) : Sbpf.MemRegion :=
  if wr then r else { r with data := ByteArray.empty }

theorem writeView_vaddr (r : Sbpf.MemRegion) (wr : Bool) : (writeView r wr).vaddr = r.vaddr := by
  cases wr <;> rfl

theorem writeView_size (r : Sbpf.MemRegion) (wr : Bool) :
    (writeView r wr).data.size = if wr then r.data.size else 0 := by
  cases wr <;> simp [writeView]

theorem writeView_size_eq_regionWriteLen (arena : NativeArena) (rid : MemRegionId) (r : Sbpf.MemRegion)
    (hS : r.data.size = arena.regionLen rid) :
    (writeView r (arena.regionWritable rid)).data.size = arena.regionWriteLen rid := by
  unfold NativeArena.regionWriteLen; rw [writeView_size, hS]

theorem writeView_size_lt {r : Sbpf.MemRegion} (wr : Bool) (h : r.data.size < la48UserLimit) :
    (writeView r wr).data.size < la48UserLimit := by
  rw [writeView_size]; split <;> omega

/-- solana-sbpf maps every region in its own 4 GiB slot (`vaddr >> 32` selects it), so a region's
size fits its slot. -/
def StandardGuestSizes (m : Sbpf.GuestMem) : Prop :=
  m.stack.data.size ≤ 0x100000000 ∧ m.heap.data.size ≤ 0x100000000 ∧ m.input.data.size ≤ 0x100000000

theorem memRegion_offsetOf_some_iff (r : Sbpf.MemRegion) (vaddr len : UInt64) (off : Nat) :
    r.offsetOf vaddr len = some off ↔
      r.vaddr.toNat ≤ vaddr.toNat ∧ off = vaddr.toNat - r.vaddr.toNat ∧
      off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf
  by_cases hge : vaddr ≥ r.vaddr
  · have hle : r.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub : (vaddr - r.vaddr).toNat = vaddr.toNat - r.vaddr.toNat :=
      UInt64.toNat_sub_of_le _ _ hge
    simp only [hge, ↓reduceIte, hsub]
    by_cases hfit : vaddr.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size
    · simp only [hfit, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨hle, h.symm, h ▸ hfit⟩
      · intro ⟨_, h, _⟩; exact h.symm
    · simp only [hfit, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨_, h, h2⟩; subst h; exact hfit h2
  · have hlt : ¬ r.vaddr.toNat ≤ vaddr.toNat := fun h => hge (UInt64.le_iff_toNat_le.mpr h)
    simp only [hge, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨h, _⟩; exact hlt h

theorem memRegion_offsetOf_none_of_lt (r : Sbpf.MemRegion) (vaddr len : UInt64)
    (h : vaddr.toNat < r.vaddr.toNat) : r.offsetOf vaddr len = none := by
  cases hs : r.offsetOf vaddr len with
  | none => rfl
  | some off => have := (memRegion_offsetOf_some_iff r vaddr len off).mp hs; omega

theorem memRegion_offsetOf_none_of_size_le (r : Sbpf.MemRegion) (vaddr len : UInt64)
    (hlen : 0 < len.toNat) (h : r.vaddr.toNat + r.data.size ≤ vaddr.toNat) :
    r.offsetOf vaddr len = none := by
  cases hs : r.offsetOf vaddr len with
  | none => rfl
  | some off => have := (memRegion_offsetOf_some_iff r vaddr len off).mp hs; omega

theorem writeView_offsetOf (r : Sbpf.MemRegion) (wr : Bool) (vaddr len : UInt64)
    (hlen : 0 < len.toNat) :
    (writeView r wr).offsetOf vaddr len = if wr then r.offsetOf vaddr len else none := by
  cases wr with
  | true => rfl
  | false =>
    cases hs : (writeView r false).offsetOf vaddr len with
    | none => rfl
    | some off =>
      have := (memRegion_offsetOf_some_iff _ vaddr len off).mp hs
      simp [writeView] at this; omega

/-- The region and offset the native store path resolves `[vaddr, vaddr + len)` to. -/
def nativeStoreTarget (arena : NativeArena) (m : Sbpf.GuestMem) (vaddr len : UInt64) :
    Option (MemRegionId × Nat) :=
  match (writeView m.stack arena.stackWritable).offsetOf vaddr len with
  | some off => some (.stack, off)
  | none =>
    match (writeView m.input arena.inputWritable).offsetOf vaddr len with
    | some off => some (.input, off)
    | none =>
      match (writeView m.heap arena.heapWritable).offsetOf vaddr len with
      | some off => some (.heap, off)
      | none => none

theorem nativeStoreTarget_spec {arena : NativeArena} {m : Sbpf.GuestMem} {vaddr len : UInt64}
    {rid : MemRegionId} {off : Nat} (hlen : 0 < len.toNat)
    (h : nativeStoreTarget arena m vaddr len = some (rid, off)) :
    rid ≠ .rodata ∧ (getRegion m rid).offsetOf vaddr len = some off := by
  unfold nativeStoreTarget at h
  simp only [writeView_offsetOf _ _ _ _ hlen] at h
  split at h
  · rename_i o ho; injection h with h; injection h with h1 h2; subst h1; subst h2
    split at ho
    · exact ⟨by decide, ho⟩
    · cases ho
  · split at h
    · rename_i o ho; injection h with h; injection h with h1 h2; subst h1; subst h2
      split at ho
      · exact ⟨by decide, ho⟩
      · cases ho
    · split at h
      · rename_i o ho; injection h with h; injection h with h1 h2; subst h1; subst h2
        split at ho
        · exact ⟨by decide, ho⟩
        · cases ho
      · cases h

/-- `GuestMem.store` resolves exactly as the store path does: for solana-sbpf's region layout, a
store into a read-only region hits no other region, so dropping the read-only regions (their write
length is `0`) and falling through yields the same access violation. -/
theorem guestMem_store_eq_nativeStoreTarget (arena : NativeArena) (m : Sbpf.GuestMem)
    (mw : MemWidth) (vaddr val : UInt64)
    (hvaddr : StandardGuestVaddrs m) (hsizes : StandardGuestSizes m)
    (hstW : m.stack.writable = arena.stackWritable) (hhpW : m.heap.writable = arena.heapWritable)
    (hinW : m.input.writable = arena.inputWritable) :
    m.store mw vaddr val =
      match nativeStoreTarget arena m vaddr mw.bytes with
      | some (rid, off) => some (writeRegionBytes m rid off mw val)
      | none => none := by
  obtain ⟨_, hstV, hhpV, hinV⟩ := hvaddr
  obtain ⟨hstZ, hhpZ, hinZ⟩ := hsizes
  have hlen : 0 < mw.bytes.toNat := by cases mw <;> decide
  have hst8 : m.stack.vaddr.toNat = 0x200000000 := by rw [hstV]; rfl
  have hhp8 : m.heap.vaddr.toNat = 0x300000000 := by rw [hhpV]; rfl
  have hin8 : m.input.vaddr.toNat = 0x400000000 := by rw [hinV]; rfl
  unfold GuestMem.store nativeStoreTarget
  simp only [writeView_offsetOf _ _ _ _ hlen, ← hstW, ← hhpW, ← hinW]
  cases hst : m.stack.offsetOf vaddr mw.bytes with
  | some off =>
    have hb := (memRegion_offsetOf_some_iff _ _ _ _).mp hst
    have hin_none : m.input.offsetOf vaddr mw.bytes = none :=
      memRegion_offsetOf_none_of_lt _ _ _ (by omega)
    have hhp_none : m.heap.offsetOf vaddr mw.bytes = none :=
      memRegion_offsetOf_none_of_lt _ _ _ (by omega)
    cases hsw : m.stack.writable <;> simp [hsw, hin_none, hhp_none, writeRegionBytes]
  | none =>
    cases hin : m.input.offsetOf vaddr mw.bytes with
    | some off =>
      have hb := (memRegion_offsetOf_some_iff _ _ _ _).mp hin
      have hhp_none : m.heap.offsetOf vaddr mw.bytes = none :=
        memRegion_offsetOf_none_of_size_le _ _ _ hlen (by omega)
      cases hsw : m.stack.writable <;> cases hiw : m.input.writable <;>
        simp [hsw, hiw, hhp_none, writeRegionBytes]
    | none =>
      cases hsw : m.stack.writable <;> cases hiw : m.input.writable <;> cases hhw : m.heap.writable <;>
        cases hhp : m.heap.offsetOf vaddr mw.bytes <;> simp [hsw, hiw, hhw, hhp, writeRegionBytes]

private theorem ctx_off_25 : (BitVec.zeroExtend 64 25#12) <<< 3 = 200#64 := by decide
private theorem ctx_off_26 : (BitVec.zeroExtend 64 26#12) <<< 3 = 208#64 := by decide
private theorem ctx_off_27 : (BitVec.zeroExtend 64 27#12) <<< 3 = 216#64 := by decide
private theorem ctx_off_28 : (BitVec.zeroExtend 64 28#12) <<< 3 = 224#64 := by decide
private theorem ctx_off_29 : (BitVec.zeroExtend 64 29#12) <<< 3 = 232#64 := by decide
private theorem ctx_off_30 : (BitVec.zeroExtend 64 30#12) <<< 3 = 240#64 := by decide

/-- **Store-path translation over `LNSym` (`emitMemTranslate_write_native`):** for ALL `m`,
`mw`, `vaddr`, the 34-word store translation reaches `base + 136#64` with
`xTmp1 = arena.regionPtr rid + off` when `nativeStoreTarget` resolves the access to `(rid, off)`,
and branches to `trapAddr` when it resolves it to nothing. -/
theorem emitMemTranslate_write_native
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) (base : BitVec 64)
    (mw : MemWidth) (trapRel26 : BitVec 26) (vaddr : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hvaddr : StandardGuestVaddrs m)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (hwlen : CtxWriteLensLoaded arena s)
    (herr : r .ERR s = .None)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hprog : ProgramLoadedAt s base (emitMemTranslateWords true mw trapRel26)) :
    let trapAddr := (base + 132#64) + BitVec.signExtend 64 (trapRel26 ++ 0b00#2)
    match nativeStoreTarget arena m vaddr mw.bytes with
    | some (rid, off) =>
      ∃ k : Nat,
        let s' := run k s
        ScratchFramePreserved s s' ∧
        r (.GPR xTmp1) s' = arena.regionPtr rid + BitVec.ofNat 64 off ∧
        r .PC s' = base + 136#64
    | none =>
      ∃ k : Nat,
        let s' := run k s
        ScratchFramePreserved s s' ∧
        r .PC s' = trapAddr := by
  intro trapAddr
  obtain ⟨_, hstV, hhpV, hinV⟩ := hvaddr
  obtain ⟨_, _, _, hstS, _, _, hhpS, _, _, hinS, _, _⟩ := hmap
  obtain ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩ := hctx
  have hst_lt : m.stack.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .stack; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hhp_lt : m.heap.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .heap; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hin_lt : m.input.data.size < la48UserLimit := by
    have hc := hdisj.region_canonical .input; dsimp only [NativeArena.regionSpan, NativeArena.regionLen, HostSpan.canonicalLa48] at hc; omega
  have hwst : (writeView m.stack arena.stackWritable).data.size = arena.regionWriteLen .stack :=
    writeView_size_eq_regionWriteLen arena .stack m.stack hstS
  have hwhp : (writeView m.heap arena.heapWritable).data.size = arena.regionWriteLen .heap :=
    writeView_size_eq_regionWriteLen arena .heap m.heap hhpS
  have hwin : (writeView m.input arena.inputWritable).data.size = arena.regionWriteLen .input :=
    writeView_size_eq_regionWriteLen arena .input m.input hinS
  unfold emitMemTranslateWords at hprog
  simp only [↓reduceIte] at hprog
  have hp_st : ProgramLoadedAt s base (emitRegionCheckWords 2#16 25#12 26#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 24)) :=
    hprog.append_left.append_left.append_left
  have hp_in : ProgramLoadedAt s (base + 44#64) (emitRegionCheckWords 4#16 29#12 30#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 13)) := by
    simpa [List.length_append] using hprog.append_left.append_left.append_right
  have hp_hp : ProgramLoadedAt s (base + 88#64) (emitRegionCheckWords 3#16 27#12 28#12 (BitVec.ofNat 12 mw.bytes.toNat) (BitVec.ofInt 26 2)) := by
    simpa [List.length_append] using hprog.append_left.append_right
  have hp_tr : fetch_inst (base + 132#64) s = some (encodeB trapRel26) := by
    have h := hprog.append_right
    simp only [List.length_append, emitRegionCheckWords_length] at h
    simpa using h.fetch_zero
  -- Check 1: stack (against `stack_wlen`)
  obtain ⟨hwSP, hwSL, hwHP, hwHL, hwIP, hwIL⟩ := hwlen
  have hchk_st := regionCheck_lnsym_sound s base (writeView m.stack arena.stackWritable) 2#16 25#12 26#12
    arena.stackPtr mw (BitVec.ofInt 26 24) vaddr
    (by rw [writeView_vaddr, hstV]; exact partInstall_hi32_2) (writeView_size_lt _ hst_lt) herr hpc hxTmp1
    (by rw [hctx0, ctx_off_25]; exact hwSP) (by rw [hctx0, ctx_off_26, hwst]; exact hwSL) hp_st
  unfold nativeStoreTarget
  cases hst_off : (writeView m.stack arena.stackWritable).offsetOf vaddr mw.bytes with
  | some off =>
    simp only [hst_off] at hchk_st ⊢
    obtain ⟨hfr, hxt, hpc'⟩ := hchk_st
    have hpc_done : r .PC (run 11 s) = base + 136#64 := by
      rw [hpc', show BitVec.signExtend 64 (BitVec.ofInt 26 24 ++ 0b00#2) = 96#64 by decide, bv64_add_assoc_const]; rfl
    exact ⟨11, hfr, hxt, hpc_done⟩
  | none =>
    simp only [hst_off] at hchk_st ⊢
    obtain ⟨k1, _, hfr1, hxt1, hpc1⟩ := hchk_st
    let s1 := run k1 s
    have h1_ctx := hfr1.preserves_ctx ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩
    have h1_wl := hfr1.preserves_wlens ⟨hwSP, hwSL, hwHP, hwHL, hwIP, hwIL⟩
    -- Check 2: input (against `input_wlen`)
    have hchk_in := regionCheck_lnsym_sound s1 (base + 44#64) (writeView m.input arena.inputWritable) 4#16 29#12 30#12
      arena.inputPtr mw (BitVec.ofInt 26 13) vaddr
      (by rw [writeView_vaddr, hinV]; exact partInstall_hi32_4) (writeView_size_lt _ hin_lt) hfr1.1 hpc1 hxt1
      (by rw [h1_ctx.1, ctx_off_29]; exact h1_wl.2.2.2.2.1)
      (by rw [h1_ctx.1, ctx_off_30, hwin]; exact h1_wl.2.2.2.2.2)
      (hfr1.preserves_prog hp_in)
    cases hin_off : (writeView m.input arena.inputWritable).offsetOf vaddr mw.bytes with
    | some off =>
      simp only [hin_off] at hchk_in ⊢
      obtain ⟨hfr2, hxt2, hpc2⟩ := hchk_in
      have hpc_done : r .PC (run (k1 + 11) s) = base + 136#64 := by
        rw [lnsym_run_add, hpc2, show BitVec.signExtend 64 (BitVec.ofInt 26 13 ++ 0b00#2) = 52#64 by decide,
            bv64_add_assoc_const, bv64_add_assoc_const]; rfl
      exact ⟨k1 + 11, by rw [lnsym_run_add]; exact hfr1.trans hfr2, by rw [lnsym_run_add]; exact hxt2, hpc_done⟩
    | none =>
      simp only [hin_off] at hchk_in ⊢
      obtain ⟨k2, _, hfr2, hxt2, hpc2⟩ := hchk_in
      let s2 := run k2 s1
      have hfr12 : ScratchFramePreserved s s2 := hfr1.trans hfr2
      have h2_ctx := hfr12.preserves_ctx ⟨hctx0, hroP, hroL, hstP, hstL, hhpP, hhpL, hinP, hinL⟩
      have h2_wl := hfr12.preserves_wlens ⟨hwSP, hwSL, hwHP, hwHL, hwIP, hwIL⟩
      have hpc2' : r .PC s2 = base + 88#64 := by rw [hpc2, bv64_add_assoc_const]; rfl
      -- Check 3: heap (against `heap_wlen`)
      have hchk_hp := regionCheck_lnsym_sound s2 (base + 88#64) (writeView m.heap arena.heapWritable) 3#16 27#12 28#12
        arena.heapPtr mw (BitVec.ofInt 26 2) vaddr
        (by rw [writeView_vaddr, hhpV]; exact partInstall_hi32_3) (writeView_size_lt _ hhp_lt) hfr12.1 hpc2' hxt2
        (by rw [h2_ctx.1, ctx_off_27]; exact h2_wl.2.2.1)
        (by rw [h2_ctx.1, ctx_off_28, hwhp]; exact h2_wl.2.2.2.1)
        (hfr12.preserves_prog hp_hp)
      cases hhp_off : (writeView m.heap arena.heapWritable).offsetOf vaddr mw.bytes with
      | some off =>
        simp only [hhp_off] at hchk_hp ⊢
        obtain ⟨hfr3, hxt3, hpc3⟩ := hchk_hp
        have hpc_done : r .PC (run (k1 + k2 + 11) s) = base + 136#64 := by
          rw [lnsym_run_add, lnsym_run_add, hpc3, show BitVec.signExtend 64 (BitVec.ofInt 26 2 ++ 0b00#2) = 8#64 by decide,
              bv64_add_assoc_const, bv64_add_assoc_const]; rfl
        exact ⟨k1 + k2 + 11, by rw [lnsym_run_add, lnsym_run_add]; exact hfr12.trans hfr3,
               by rw [lnsym_run_add, lnsym_run_add]; exact hxt3, hpc_done⟩
      | none =>
        simp only [hhp_off] at hchk_hp ⊢
        obtain ⟨k3, _, hfr3, _, hpc3⟩ := hchk_hp
        let s3 := run k3 s2
        have hfr123 : ScratchFramePreserved s s3 := hfr12.trans hfr3
        have hpc3' : r .PC s3 = base + 132#64 := by rw [hpc3, bv64_add_assoc_const]; rfl
        have hf_tr3 : fetch_inst (base + 132#64) s3 = some (encodeB trapRel26) := by
          rw [fetch_inst_from_program, hfr123.2.2.1, ← fetch_inst_from_program]; exact hp_tr
        have hs_tr : stepi s3 = w .PC trapAddr s3 :=
          stepi_encodeB s3 (base + 132#64) trapRel26 hfr123.1 hpc3' hf_tr3
        refine ⟨k1 + k2 + k3 + 1, ?_, ?_⟩
        · rw [lnsym_run_add, lnsym_run_add, lnsym_run_add]
          exact hfr123.trans ⟨by change r .ERR (stepi s3) = _; rw [hs_tr, r_of_w_different (by decide)]; exact hfr123.1,
                              by change (stepi s3).mem = _; rw [hs_tr, ArmState.mem_w_eq_mem],
                              by change (stepi s3).program = _; rw [hs_tr, w_program],
                              fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s3) = _; rw [hs_tr, r_of_w_different hpc']⟩
        · rw [lnsym_run_add, lnsym_run_add, lnsym_run_add]
          change r .PC (stepi s3) = _; rw [hs_tr, r_of_w_same]

/-- **Universal 4-Region Write Translation Theorem (`emitMemTranslate_write_lnsym_sound`):**
For ALL `m : GuestMem` (standard Solana virtual bases, one 4 GiB slot per region, `stack`/`heap`/
`input` writable as `arena` says, `rodata` read-only), `mw : MemWidth`, and `vaddr val : UInt64`:
- If `m.store mw vaddr val = some m'`: unmodified `LNSym` `run k s` reaches `base + 136#64` with
  `xTmp1 = arena.regionPtr rid + off` (`rid ≠ .rodata`), and `m' = writeRegionBytes m rid off mw val`!
- If `m.store mw vaddr val = none` (any address in `rodata` or in a read-only region included):
  unmodified `LNSym` `run k s` branches directly to `trapAddr` (`.accessViolation`) without mutating
  a single byte of memory! -/
theorem emitMemTranslate_write_lnsym_sound
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) (base : BitVec 64)
    (mw : MemWidth) (trapRel26 : BitVec 26) (vaddr val : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hvaddr : StandardGuestVaddrs m)
    (hsizes : StandardGuestSizes m)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (hwlen : CtxWriteLensLoaded arena s)
    (herr : r .ERR s = .None)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hprog : ProgramLoadedAt s base (emitMemTranslateWords true mw trapRel26)) :
    let trapAddr := (base + 132#64) + BitVec.signExtend 64 (trapRel26 ++ 0b00#2)
    match m.store mw vaddr val with
    | some m' =>
      ∃ (k : Nat) (rid : MemRegionId) (off : Nat),
        let s' := run k s
        rid ≠ .rodata ∧
        ScratchFramePreserved s s' ∧
        (getRegion m rid).offsetOf vaddr mw.bytes = some off ∧
        off + mw.bytes.toNat ≤ (getRegion m rid).data.size ∧
        m' = writeRegionBytes m rid off mw val ∧
        r (.GPR xTmp1) s' = arena.regionPtr rid + BitVec.ofNat 64 off ∧
        r .PC s' = base + 136#64
    | none =>
      ∃ k : Nat,
        let s' := run k s
        ScratchFramePreserved s s' ∧
        r .PC s' = trapAddr := by
  intro trapAddr
  have hlen : 0 < mw.bytes.toNat := by cases mw <;> decide
  have hnat := emitMemTranslate_write_native arena m s base mw trapRel26 vaddr hdisj hvaddr hmap hctx
    hwlen herr hpc hxTmp1 hprog
  obtain ⟨_, _, _, _, hstW, _, _, hhpW, _, _, hinW, _⟩ := hmap
  rw [guestMem_store_eq_nativeStoreTarget arena m mw vaddr val hvaddr hsizes hstW hhpW hinW]
  cases ht : nativeStoreTarget arena m vaddr mw.bytes with
  | none => simp only [ht] at hnat ⊢; exact hnat
  | some p =>
    obtain ⟨rid, off⟩ := p
    simp only [ht] at hnat ⊢
    obtain ⟨k, hfr, hxt, hpc'⟩ := hnat
    obtain ⟨hnotRo, hoff⟩ := nativeStoreTarget_spec hlen ht
    exact ⟨k, rid, off, hnotRo, hfr, hoff, memRegion_offsetOf_bounds hoff, rfl, hxt, hpc'⟩

/-- Complete 4-region `LDX` sequence (46 words): 4-region translation + `[xTmp1, #0]` native load. -/
def emitLdx4RegionWords (mw : MemWidth) (dst : Sbpf.Reg) (trapRel26 : BitVec 26) : List (BitVec 32) :=
  emitMemTranslateWords false mw trapRel26 ++ [emitFastWindowedLoadWord mw (sbpfGpr dst.toNat) xTmp1 0]

/-- Complete 4-region `STX` sequence (35 words): 3-writable-region translation + `[xTmp1, #0]` native store. -/
def emitStx4RegionWords (mw : MemWidth) (src : Sbpf.Reg) (trapRel26 : BitVec 26) : List (BitVec 32) :=
  emitMemTranslateWords true mw trapRel26 ++ [emitFastWindowedStoreWord mw (sbpfGpr src.toNat) xTmp1 0]

/-- **End-to-End 4-Region Native `LDX` Simulation Theorem (`emitLdx_4region_lnsym_sound`):**
Universally (`∀ arena vm s mw dst vaddr`) proves that executing `emitLdx4RegionWords` over `LNSym`
(`run k s` followed by `stepi_arm64_full`, identical to unmodified `LNSym.stepi` for `.b1/.b4/.b8`)
faithfully simulates `vm.mem.load mw vaddr` — updating `r_dst` on hit and branching to `trapAddr`
on `.accessViolation`! -/
theorem emitLdx_4region_lnsym_sound
    (arena : NativeArena) (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (mw : MemWidth) (dst : Sbpf.Reg) (trapRel26 : BitVec 26) (vaddr : UInt64)
    (hdst : dst.toNat < 11)
    (hdisj : NativeArenaDisjoint arena)
    (hvaddr : StandardGuestVaddrs vm.mem)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hprog : ProgramLoadedAt s base (emitLdx4RegionWords mw dst trapRel26)) :
    let trapAddr := (base + 176#64) + BitVec.signExtend 64 (trapRel26 ++ 0b00#2)
    match vm.mem.load mw vaddr with
    | some v =>
      ∃ k : Nat,
        let sMid := run k s
        let s' := stepi_arm64_full sMid
        (mw ≠ .b2 → s' = run (k + 1) s) ∧
        Arm64RegRel (vm.setReg dst v) s' ∧
        GuestMemMapped arena vm.mem s' ∧
        CtxMetadataLoaded arena s' ∧
        ProgramLoadedAt s' arena.codeBase words ∧
        r .PC s' = base + 184#64
    | none =>
      ∃ k : Nat,
        let s' := run k s
        Arm64RegRel vm s' ∧
        GuestMemMapped arena vm.mem s' ∧
        CtxMetadataLoaded arena s' ∧
        ProgramLoadedAt s' arena.codeBase words ∧
        r .PC s' = trapAddr := by
  intro trapAddr
  have htr := emitMemTranslate_read_lnsym_sound arena vm.mem s base mw trapRel26 vaddr
    hdisj hvaddr hmap hctx hreg.1 hpc hxTmp1 hprog.append_left
  have hfetch_ld : fetch_inst (base + 180#64) s = some (emitFastWindowedLoadWord mw (sbpfGpr dst.toNat) xTmp1 0) := by
    have hr := hprog.append_right
    simp only [emitMemTranslateWords_len_false] at hr
    simpa using hr.fetch_zero
  cases hload : vm.mem.load mw vaddr with
  | none =>
    simp only [hload] at htr ⊢
    obtain ⟨k, hfr, hpc'⟩ := htr
    exact ⟨k, hfr.preserves_regRel hreg, hfr.preserves_guestMem hmap, hfr.preserves_ctx hctx, hfr.preserves_prog hprogAll, hpc'⟩
  | some v =>
    simp only [hload] at htr ⊢
    obtain ⟨k, rid, off, hfr, _, _, hxt, hread, hpcMid⟩ := htr
    let sMid := run k s
    have hfetchMid : fetch_inst (base + 180#64) sMid = some (emitFastWindowedLoadWord mw (sbpfGpr dst.toNat) xTmp1 0) := by
      rw [fetch_inst_from_program, hfr.2.2.1, ← fetch_inst_from_program]; exact hfetch_ld
    have hstep_eq : stepi_arm64_full sMid = w .PC (base + 184#64) (w (.GPR (sbpfGpr dst.toNat)) v.toBitVec sMid) ∧
        (mw ≠ .b2 → stepi_arm64_full sMid = stepi sMid) := by
      cases mw with
      | b1 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 180#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeLdrb _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeLdrb sMid (base + 180#64) (sbpfGpr dst.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hdst) (by decide) hfr.1 hpcMid hfetchMid]
        have h0 : BitVec.zeroExtend 64 0#12 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]
        simpa [memWidth_bytes_b1] using congrArg (fun x => w .PC (base + 184#64) (w (.GPR (sbpfGpr dst.toNat)) x sMid)) hread
      | b2 =>
        refine ⟨?_, fun h => absurd rfl h⟩
        rw [stepi_arm64_full_encodeLdrh sMid (base + 180#64) (sbpfGpr dst.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hdst) (by decide) hfr.1 hpcMid hfetchMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 1 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]
        simpa [memWidth_bytes_b2] using congrArg (fun x => w .PC (base + 184#64) (w (.GPR (sbpfGpr dst.toNat)) x sMid)) hread
      | b4 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 180#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeLdr32 _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeLdr32 sMid (base + 180#64) (sbpfGpr dst.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hdst) (by decide) hfr.1 hpcMid hfetchMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]
        simpa [memWidth_bytes_b4] using congrArg (fun x => w .PC (base + 184#64) (w (.GPR (sbpfGpr dst.toNat)) x sMid)) hread
      | b8 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 180#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeLdr64 _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeLdr64 sMid (base + 180#64) (sbpfGpr dst.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hdst) (by decide) hfr.1 hpcMid hfetchMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 3 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]
        have h64 : read_mem_bytes 8 (r (.GPR xTmp1) sMid) sMid = v.toBitVec := by
          simpa [memWidth_bytes_b8, BitVec.setWidth_eq] using hread
        rw [h64]; rfl
    refine ⟨k, fun hne => by rw [lnsym_run_add]; exact hstep_eq.2 hne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_eq.1]
      apply arm64RegRel_setReg (hfr.preserves_regRel hreg) hdst
      · rw [r_of_w_different (by simp), r_of_w_different (by simp)]; exact hfr.1
      · rw [r_of_w_different (by simp), r_of_w_same]
      · intro reg hne
        rw [r_of_w_different (by simp), r_of_w_different (fun h => sbpfGpr_ne_of_ne reg.isLt hdst hne (StateField.GPR.inj h))]
    · rw [hstep_eq.1]; exact ((hfr.preserves_guestMem hmap).of_w _ _).of_w _ _
    · rw [hstep_eq.1]; exact ((hfr.preserves_ctx hctx).of_w (fun h => sbpfGpr_ne_xCtx hdst (StateField.GPR.inj h))).of_w (by decide)
    · rw [hstep_eq.1]; exact programLoadedAt_w (programLoadedAt_w (hfr.preserves_prog hprogAll))
    · rw [hstep_eq.1, r_of_w_same]

/-- **End-to-End 4-Region Native `STX` Simulation Theorem (`emitStx_4region_lnsym_sound`):**
Universally (`∀ arena vm s mw src vaddr`) proves that executing `emitStx4RegionWords` over `LNSym`
faithfully simulates `vm.mem.store mw vaddr (vm.getReg src)` — updating the exact guest region bytes
while preserving `ProgramLoadedAt`, `CtxMetadataLoaded`, `Arm64RegRel`, untouched guest regions,
`codeSpan`, and `hostSpSpan` on hit, and strictly rejecting out-of-bounds or `rodata` stores by
branching to `trapAddr` without mutating any memory! -/
theorem emitStx_4region_lnsym_sound
    (arena : NativeArena) (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (mw : MemWidth) (src : Sbpf.Reg) (trapRel26 : BitVec 26) (vaddr : UInt64)
    (hsrc : src.toNat < 11)
    (hdisj : NativeArenaDisjoint arena)
    (hvaddr : StandardGuestVaddrs vm.mem)
    (hsizes : StandardGuestSizes vm.mem)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hwlen : CtxWriteLensLoaded arena s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hxTmp1 : r (.GPR xTmp1) s = vaddr.toBitVec)
    (hprog : ProgramLoadedAt s base (emitStx4RegionWords mw src trapRel26)) :
    let trapAddr := (base + 132#64) + BitVec.signExtend 64 (trapRel26 ++ 0b00#2)
    match vm.mem.store mw vaddr (vm.getReg src) with
    | some mem' =>
      ∃ k : Nat,
        let sMid := run k s
        let s' := stepi_arm64_full sMid
        (mw ≠ .b2 → s' = run (k + 1) s) ∧
        Arm64RegRel { vm with mem := mem' } s' ∧
        GuestMemMapped arena mem' s' ∧
        CtxMetadataLoaded arena s' ∧
        ProgramLoadedAt s' arena.codeBase words ∧
        (∀ i, i < arena.codeBytes → s'.mem (arena.codeBase + BitVec.ofNat 64 i) = s.mem (arena.codeBase + BitVec.ofNat 64 i)) ∧
        (∀ i, i < arena.spSize → s'.mem (arena.spBase + BitVec.ofNat 64 i) = s.mem (arena.spBase + BitVec.ofNat 64 i)) ∧
        r .PC s' = base + 140#64
    | none =>
      ∃ k : Nat,
        let s' := run k s
        s'.mem = s.mem ∧
        Arm64RegRel vm s' ∧
        GuestMemMapped arena vm.mem s' ∧
        CtxMetadataLoaded arena s' ∧
        ProgramLoadedAt s' arena.codeBase words ∧
        r .PC s' = trapAddr := by
  intro trapAddr
  let val := vm.getReg src
  have htr := emitMemTranslate_write_lnsym_sound arena vm.mem s base mw trapRel26 vaddr val
    hdisj hvaddr hsizes hmap hctx hwlen hreg.1 hpc hxTmp1 hprog.append_left
  have hfetch_st : fetch_inst (base + 136#64) s = some (emitFastWindowedStoreWord mw (sbpfGpr src.toNat) xTmp1 0) := by
    have hr := hprog.append_right
    simp only [emitMemTranslateWords_len_true] at hr
    simpa using hr.fetch_zero
  cases hstore : vm.mem.store mw vaddr val with
  | none =>
    simp only [hstore] at htr ⊢
    obtain ⟨k, hfr, hpc'⟩ := htr
    exact ⟨k, hfr.2.1, hfr.preserves_regRel hreg, hfr.preserves_guestMem hmap, hfr.preserves_ctx hctx, hfr.preserves_prog hprogAll, hpc'⟩
  | some mem' =>
    simp only [hstore] at htr ⊢
    obtain ⟨k, rid, off, hnotRo, hfr, _, hb, hm'_eq, hxt, hpcMid⟩ := htr
    subst hm'_eq
    let sMid := run k s
    have hregMid : Arm64RegRel vm sMid := hfr.preserves_regRel hreg
    have hsrcMid : r (.GPR (sbpfGpr src.toNat)) sMid = val.toBitVec := arm64RegRel_read hregMid hsrc
    have hfetchMid : fetch_inst (base + 136#64) sMid = some (emitFastWindowedStoreWord mw (sbpfGpr src.toNat) xTmp1 0) := by
      rw [fetch_inst_from_program, hfr.2.2.1, ← fetch_inst_from_program]; exact hfetch_st
    have hstep_eq : stepi_arm64_full sMid =
        w .PC (base + 140#64)
          (write_mem_bytes mw.bytes.toNat (arena.regionPtr rid + BitVec.ofNat 64 off)
            (BitVec.setWidth (mw.bytes.toNat * 8) val.toBitVec) sMid) ∧
        (mw ≠ .b2 → stepi_arm64_full sMid = stepi sMid) := by
      cases mw with
      | b1 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 136#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeStrb _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeStrb sMid (base + 136#64) (sbpfGpr src.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hsrc) (by decide) hfr.1 hpcMid hfetchMid,
            hxt, hsrcMid]
        have h0 : BitVec.zeroExtend 64 0#12 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]; rfl
      | b2 =>
        refine ⟨?_, fun h => absurd rfl h⟩
        rw [stepi_arm64_full_encodeStrh sMid (base + 136#64) (sbpfGpr src.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hsrc) (by decide) hfr.1 hpcMid hfetchMid,
            hxt, hsrcMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 1 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]; rfl
      | b4 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 136#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeStr32 _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeStr32 sMid (base + 136#64) (sbpfGpr src.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hsrc) (by decide) hfr.1 hpcMid hfetchMid,
            hxt, hsrcMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]; rfl
      | b8 =>
        have hnat : stepi_arm64_full sMid = stepi sMid :=
          stepi_arm64_full_eq_lnsym sMid (base + 136#64) _ _ hfr.1 hpcMid hfetchMid (decode_encodeStr64 _ _ _) ⟨trivial, by dsimp only; decide⟩
        refine ⟨?_, fun _ => hnat⟩
        rw [hnat, stepi_encodeStr64 sMid (base + 136#64) (sbpfGpr src.toNat) xTmp1 0#12 (sbpfGpr_ne_31 hsrc) (by decide) hfr.1 hpcMid hfetchMid,
            hxt, hsrcMid]
        have h0 : (BitVec.zeroExtend 64 0#12) <<< 3 = 0#64 := by decide
        rw [h0, BitVec.add_zero, bv64_add_assoc_const]
        simp [memWidth_bytes_b8, BitVec.setWidth_eq]
    obtain ⟨hmap', hctx', hprog', hcode', hsp'⟩ := writeRegionBytes_lnsym_preserves_arena arena vm.mem sMid words
      rid hnotRo off mw val hdisj (hfr.preserves_guestMem hmap) (hfr.preserves_ctx hctx) (hfr.preserves_prog hprogAll) hb
    refine ⟨k, fun hne => by rw [lnsym_run_add]; exact hstep_eq.2 hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_eq.1]
      refine ⟨by rw [r_of_w_different (by simp), r_of_write_mem_bytes]; exact hfr.1, hreg.2.1, ?_⟩
      intro reg
      rw [r_of_w_different (by simp), r_of_write_mem_bytes]
      exact hregMid.2.2 reg
    · rw [hstep_eq.1]; exact hmap'.of_w _ _
    · rw [hstep_eq.1]; exact hctx'.of_w (by decide)
    · rw [hstep_eq.1]; exact programLoadedAt_w hprog'
    · intro i hi; rw [hstep_eq.1, ArmState.mem_w_eq_mem, hcode' i hi, hfr.2.1]
    · intro i hi; rw [hstep_eq.1, ArmState.mem_w_eq_mem, hsp' i hi, hfr.2.1]
    · rw [hstep_eq.1, r_of_w_same]

end FourRegionMemSim

end Trjitt.Emit.MemAndCallSim
