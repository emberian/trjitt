import Trjitt.Backend.Arm64CallSlot
import Trjitt.Backend.Arm64Reload

/-!
# The resolver of indirect calls on ARM64

`callx_host` runs `emitCallxHelperToBuf`, which turns the target address of a `callx` into a native
address: 0 for an address outside the text, the block's entry for a leader, and for any other slot the
shared cold entry, with the slot and its position in the cold pool in the window registers.

LNSym keeps instructions apart from data memory. The resolver reads the pc table from the image, so
`PcEntry` asks for the entry's bytes in data memory.
-/

namespace Trjitt.Backend.Arm64Call
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64FaultPath (run_adr)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat} {s t : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- Entry `tgt` of the pc table at word `jt`, in data memory. -/
def PcEntry (M : Memory) (base : BitVec 64) (jt tgt : Nat) (e : BitVec 32) : Prop :=
  Memory.read_bytes 4 (wordAddr base jt + BitVec.ofNat 64 (4 * tgt)) M = e

/-- `CBNZ` over the next `n - 1` words. -/
theorem run_cbnzSkip {rt : BitVec 5} (hr : rt ≠ 31#5) (n : Nat) (hn : n < 2 ^ 18) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word (encodeCbnz64 rt (BitVec.ofNat 19 n))) cb) :
    (r (.GPR rt) s ≠ 0#64 → Jumps base img 0 s (i + n)) ∧
    (r (.GPR rt) s = 0#64 →
      ∃ t, HostRun base img 0 s (b.emitArm64Word (encodeCbnz64 rt (BitVec.ofNat 19 n))) (i + 1) t) := by
  obtain ⟨hf, hp⟩ := (stepSpec_cbnz64 defaultZoneMap (wordAddr base i) rt (BitVec.ofNat 19 n) hr).sound s h.err
    ⟨h.at'.2, fetch_emitted_word h.wf h.pos ext h.at'.1⟩
  have hrun := stepN_arm64HostMachine_of_runSteps 1 s
  constructor <;> intro hc
  · rw [ite_eq_left hc] at hp
    exact ⟨1, _, hrun, hf, loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (branch19 base i n hn)⟩
  · rw [ite_eq_right (fun h => h hc)] at hp
    exact ⟨_, ⟨1, hrun⟩, hf, hf.err, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega,
      loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (wordAddr_succ _ _)⟩

/-- `RET`. -/
theorem run_ret (h : Here base img b i s) (ext : CodeBufExtends (b.emitArm64Word (encodeRet 30#5)) cb) :
    ∃ t, StepN arm64HostMachine 1 s t ∧ Arm64Frame defaultZoneMap 0 0 s t ∧ r .PC t = r (.GPR 30#5) s := by
  obtain ⟨hf, hp⟩ := (stepSpec_ret defaultZoneMap (wordAddr base i) 30#5).sound s h.err
    ⟨h.at'.2, fetch_emitted_word h.wf h.pos ext h.at'.1⟩
  exact ⟨_, stepN_arm64HostMachine_of_runSteps 1 s, hf, hp⟩

/-! ## The resolver, in four parts -/

/-- Offset from the text base, and the exit for an address below it. -/
def callxLow (b : CodeBuf) (cfg : AgaveConfig) (n : Nat) : CodeBuf :=
  ((emitMovImm64ToBuf b xTmp2 cfg.textVaddr).emitArm64Word (encodeSubsReg64 xTmp1 xTmp1 xTmp2)).emitArm64Word
    (encodeBcond Cond.cc (BitVec.ofNat 19 (21 + measureMovImm64Words (UInt64.ofNat n))))

/-- The slot, and the exit past the last one. -/
def callxHigh (b : CodeBuf) (n : Nat) : CodeBuf :=
  ((emitMovImm64ToBuf (b.emitArm64Word (encodeLsrImm64 xTmp1 xTmp1 3#6)) xTmp2 (UInt64.ofNat n)).emitArm64Word
    (encodeCmpReg64 xTmp1 xTmp2)).emitArm64Word (encodeBcond Cond.cs 18#19)

/-- The table entry and its tag. -/
def callxEntry (b : CodeBuf) (table : UInt32) : CodeBuf :=
  ((((emitFixupWord b (encodeAdr xTmp2 0#21) table fixupAdr21).emitArm64Word (encodeAddReg64 xTmp3 xTmp2 xTmp1 0#2 2#6)).emitArm64Word
    (encodeLdr32 xTmp3 xTmp3 0#12)).emitArm64Word (encodeUbfx64 xWin0 xTmp3 31 1)).emitArm64Word (encodeCbnz64 xWin0 8#19)

/-- A leader: its entry offset from the start of the image. -/
def callxHot (b : CodeBuf) (off : UInt64) : CodeBuf :=
  ((((((b.emitArm64Word (encodeMovz64 xWin0 (BitVec.ofNat 16 (off.toNat % 65536)) 0#2)).emitArm64Word
    (encodeMovk64 xWin0 (BitVec.ofNat 16 ((off.toNat / 65536) % 65536)) 1#2)).emitArm64Word
    (encodeMovk64 xWin0 (BitVec.ofNat 16 ((off.toNat / 4294967296) % 65536)) 2#2)).emitArm64Word
    (encodeMovk64 xWin0 (BitVec.ofNat 16 ((off.toNat / 281474976710656) % 65536)) 3#2)).emitArm64Word
    (encodeSubReg64 xTmp2 xTmp2 xWin0)).emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp3)).emitArm64Word (encodeRet 30#5)

/-- Any other slot: the cold entry. -/
def callxCold (b : CodeBuf) (cold : UInt32) : CodeBuf :=
  (emitFixupWord (((b.emitArm64Word (encodeUbfx64 xWin0 xTmp3 0 31)).emitArm64Word (encodeLslImm64 xWin0 xWin0 3)).emitArm64Word
    (encodeMovReg64 xWin1 xTmp1)) (encodeAdr xTmp1 0#21) cold fixupAdr21).emitArm64Word (encodeRet 30#5)

theorem callx_eq (b : CodeBuf) (cfg : AgaveConfig) (n : Nat) (table cold : UInt32) (off : UInt64) :
    emitCallxHelperToBuf b cfg n table cold off =
      ((callxCold (callxHot (callxEntry (callxHigh (callxLow b cfg n) n) table) off) cold).emitArm64Word
        (encodeMovz64 xTmp1 0#16 0#2)).emitArm64Word (encodeRet 30#5) := by
  have e : BitVec.ofInt 19 (Int.ofNat (21 + measureMovImm64Words (UInt64.ofNat n))) =
      BitVec.ofNat 19 (21 + measureMovImm64Words (UInt64.ofNat n)) := BitVec.ofInt_natCast ..
  unfold emitCallxHelperToBuf callxLow
  dsimp only
  rw [e]
  rfl

/-! ## What it returns -/

/-- Registers the resolver may write. -/
def callxMask : UInt32 := lookupMask

/-- The slot a target address names, if it is one of the program's `n`. -/
def callxSlot (text : UInt64) (n : Nat) (v : UInt64) : Option Nat :=
  if v < text then none else if (v - text).toNat / 8 ≥ n then none else some ((v - text).toNat / 8)

/-- **The resolver's answer** for target address `v`, returned to its caller. `jc` is the cold entry and
    `entry tgt` the table's word for slot `tgt`. -/
structure Resolved (base : BitVec 64) (im : ByteArray) (jc : Nat) (entry : Nat → BitVec 32) (o : Option Nat)
    (s t : ArmState) : Prop where
  run    : ∃ k, StepN arm64HostMachine k s t
  frame  : Arm64Frame defaultZoneMap callxMask 0 s t
  pc     : r .PC t = r (.GPR 30#5) s
  answer : match o with
    | none => r (.GPR xTmp1) t = 0#64
    | some tgt =>
      ((entry tgt).msb = false → r (.GPR xTmp1) t = base + (entry tgt).setWidth 64) ∧
      ((entry tgt).msb = true → r (.GPR xTmp1) t = wordAddr base jc ∧ r (.GPR xWin1) t = BitVec.ofNat 64 tgt ∧
        r (.GPR xWin0) t = ((entry tgt &&& 0x7FFFFFFF#32).setWidth 64) <<< 3)

theorem ubfx_tag (e : BitVec 32) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (e.setWidth 64)) 31 1).toBitVec = if e.msb then 1#64 else 0#64 := by
  have he := e.isLt
  have h1 : ((BitVecBridges.evalUbfx64 (UInt64.ofBitVec (e.setWidth 64)) 31 1).toBitVec).toNat = e.toNat / 2 ^ 31 := by
    simp only [BitVecBridges.evalUbfx64]
    simp
    rw [Nat.shiftRight_eq_div_pow]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [h1, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ e.toNat
  · simp only [Nat.reduceSub, Nat.reducePow] at h ⊢
    rw [decide_eq_true h]; simp; omega
  · simp only [Nat.reduceSub, Nat.reducePow] at h ⊢
    rw [decide_eq_false h]; simp; omega

theorem ubfx_low31 (e : BitVec 32) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (e.setWidth 64)) 0 31).toBitVec = (e &&& 0x7FFFFFFF#32).setWidth 64 := by
  have he := e.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVecBridges.evalUbfx64]
  simp

/-- One bit of a value with 16 bits installed. -/
theorem bit_install (pos : Nat) (v : BitVec 16) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (BitVec.partInstall pos 16 v x).getLsbD i = if pos ≤ i ∧ i < pos + 16 then v.getLsbD (i - pos) else x.getLsbD i := by
  unfold BitVec.partInstall
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h1 : pos ≤ i
  · by_cases h2 : i < pos + 16
    · simp [h1, h2, show ¬ i < pos by omega, show i - pos < 16 by omega, show i - pos < 64 by omega]
    · simp [h1, h2, show ¬ i < pos by omega, show ¬ i - pos < 16 by omega,
        BitVec.getLsbD_of_ge v (i - pos) (by omega)]
  · simp [h1, show i < pos by omega]

/-- The four 16-bit pieces make the whole constant. -/
theorem movPieces (u : UInt64) :
    BitVec.partInstall 48 16 (BitVec.ofNat 16 ((u.toNat / 281474976710656) % 65536))
      (BitVec.partInstall 32 16 (BitVec.ofNat 16 ((u.toNat / 4294967296) % 65536))
        (BitVec.partInstall 16 16 (BitVec.ofNat 16 ((u.toNat / 65536) % 65536))
          (BitVec.partInstall 0 16 (BitVec.ofNat 16 (u.toNat % 65536)) 0#64))) = u.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have piece : ∀ (k d : Nat), 16 * k ≤ j → j < 16 * k + 16 → d = 2 ^ (16 * k) →
      (BitVec.ofNat 16 ((u.toNat / d) % 65536)).getLsbD (j - 16 * k) = u.toBitVec.getLsbD j := by
    intro k d h1 h2 hd
    subst hd
    rw [BitVec.getLsbD_ofNat, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      decide_eq_true (show j - 16 * k < 16 by omega), Bool.true_and, Bool.true_and, show j - 16 * k + 16 * k = j by omega]
    rfl
  rw [bit_install _ _ _ _ hj, bit_install _ _ _ _ hj, bit_install _ _ _ _ hj, bit_install _ _ _ _ hj]
  by_cases h3 : 48 ≤ j
  · rw [ite_eq_left (by omega)]; exact piece 3 _ (by omega) (by omega) (by decide)
  rw [ite_eq_right (by omega)]
  by_cases h2 : 32 ≤ j
  · rw [ite_eq_left (by omega)]; exact piece 2 _ (by omega) (by omega) (by decide)
  rw [ite_eq_right (by omega)]
  by_cases h1 : 16 ≤ j
  · rw [ite_eq_left (by omega)]; exact piece 1 _ (by omega) (by omega) (by decide)
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h := piece 0 1 (by omega) (by omega) (by decide)
  rwa [Nat.div_one] at h

theorem emit3 (b : CodeBuf) (x y z : BitVec 32) :
    CodeBufExtends b (((b.emitArm64Word x).emitArm64Word y).emitArm64Word z) :=
  ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans (CodeBufExtends.emitArm64Word _ _)

/-! ## The parts, run -/

/-- **The bound checks.** An address outside the text ends at the exit `i + W`, any other at the table lookup
    with its slot in `xTmp1`. -/
theorem callx_bounds {cfg : AgaveConfig} {n : Nat} {v : UInt64} (hn : n < 2 ^ 64) (h : Here base img b i s)
    (ext : CodeBufExtends (callxHigh (callxLow b cfg n) n) cb) (hv : r (.GPR xTmp1) s = v.toBitVec) :
    let W := measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat n)
    (callxSlot cfg.textVaddr n v = none → ∃ m, ((m &&& (regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| flagsBit)) == m) = true ∧
      Jumps base img m s (i + W + 22)) ∧
    (∀ tgt, callxSlot cfg.textVaddr n v = some tgt →
      ∃ m t, ((m &&& (regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| flagsBit)) == m) = true ∧
        HostRun base img m s (callxHigh (callxLow b cfg n) n) (i + W + 5) t ∧ r (.GPR xTmp1) t = BitVec.ofNat 64 tgt) := by
  intro W
  have hN : (UInt64.ofNat n).toBitVec.toNat = n := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt hn)
  have hm4 : measureMovImm64Words (UInt64.ofNat n) ≤ 4 := by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega
  unfold callxHigh at ext ⊢
  have e6 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (ext_mov _ _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  unfold callxLow at e3 e4 e5 e6 ext ⊢
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  obtain ⟨t1, h1, v1⟩ := run_mov (rd := xTmp2) (by decide) cfg.textVaddr h e1
  -- the offset, with the borrow
  obtain ⟨hf2, hp2, a2, _, q2⟩ := (stepSpec_subsReg64 defaultZoneMap (wordAddr base (i + measureMovImm64Words cfg.textVaddr))
    xTmp1 xTmp1 xTmp2 (by decide) (by decide) (by decide)).sound t1 h1.here.err
    ⟨h1.here.at'.2, fetch_emitted_word h1.here.wf h1.here.pos e2 h1.here.at'.1⟩
  have r2 := stepN_arm64HostMachine_of_runSteps 1 t1
  generalize runSteps stepi_arm64_ext 1 t1 = t2 at hf2 hp2 a2 q2 r2
  have h2 : HostRun base img _ t1 _ (i + measureMovImm64Words cfg.textVaddr + 1) t2 :=
    ⟨⟨1, r2⟩, hf2, next h1.here (encodeSubsReg64 xTmp1 xTmp1 xTmp2) hf2.err hf2.prog (hp2.trans (wordAddr_succ _ _))⟩
  rw [v1, h1.frame.gpr xTmp1 (by decide), hv] at a2 q2
  have a2 : r (.GPR xTmp1) t2 = (v - cfg.textVaddr).toBitVec := a2
  have c2 : ConditionHolds Cond.cc t2 = decide (v < cfg.textVaddr) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, q2, ← decide_not, decide_eq_decide]
    exact Nat.not_le
  obtain ⟨j1, j2⟩ := run_skip (21 + measureMovImm64Words (UInt64.ofNat n)) (by omega) h2.here e3
  unfold callxSlot
  by_cases hlo : v < cfg.textVaddr
  · rw [ite_eq_left hlo]
    refine ⟨fun _ => ?_, fun _ h => nomatch h⟩
    have hj := HostRun.jumps (h1.trans h2) (j1 (by rw [c2, decide_eq_true hlo]))
    rw [show i + measureMovImm64Words cfg.textVaddr + 1 + (21 + measureMovImm64Words (UInt64.ofNat n)) = i + W + 22 by omega] at hj
    exact ⟨_, by decide, hj⟩
  rw [ite_eq_right hlo]
  obtain ⟨t3, h3⟩ := j2 (by rw [c2, decide_eq_false hlo])
  obtain ⟨t4, h4, v4⟩ := run_word (word_lsrImm64 (rd := xTmp1) (rn := xTmp1) 3#6 (by decide) (by decide)) h3.here e4
  have v4 : r (.GPR xTmp1) t4 = BitVec.ofNat 64 ((v - cfg.textVaddr).toNat / 8) := by
    rw [v4, h3.frame.gpr _ (by decide), a2]
    apply BitVec.eq_of_toNat_eq
    have := (v - cfg.textVaddr).toNat_lt
    have e : (v - cfg.textVaddr).toBitVec.toNat = (v - cfg.textVaddr).toNat := rfl
    rw [BitVec.toNat_ushiftRight, e, show (3#6 : BitVec 6).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  obtain ⟨t5, h5, v5⟩ := run_mov (rd := xTmp2) (by decide) (UInt64.ofNat n) h4.here e5
  obtain ⟨t6, h6, q6⟩ := run_flag (flag_cmp64 (rn := xTmp1) (rm := xTmp2) (by decide) (by decide) (cond := .ge) (by decide)) h5.here e6
  have c6 : ConditionHolds Cond.cs t6 = decide (n ≤ (v - cfg.textVaddr).toNat / 8) := by
    refine q6.trans ?_
    rw [Arm64Call.uge, v5, h5.frame.gpr _ (by decide), v4, hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := (v - cfg.textVaddr).toNat_lt; omega)]
  have run6 := (((h1.trans h2).trans h3).trans h4).trans (h5.trans h6)
  obtain ⟨j5, j6⟩ := run_skip 18 (by decide) h6.here ext
  by_cases hhi : (v - cfg.textVaddr).toNat / 8 ≥ n
  · rw [ite_eq_left hhi]
    refine ⟨fun _ => ?_, fun _ h => nomatch h⟩
    have hj := HostRun.jumps run6 (j5 (by rw [c6, decide_eq_true hhi]))
    rw [show i + measureMovImm64Words cfg.textVaddr + 1 + 1 + 1 + measureMovImm64Words (UInt64.ofNat n) + 1 + 18 = i + W + 22 by omega] at hj
    exact ⟨_, by decide, hj⟩
  · rw [ite_eq_right hhi]
    refine ⟨(fun h => nomatch h), fun tgt ht => ?_⟩
    injection ht with ht
    subst ht
    obtain ⟨t7, h7⟩ := j6 (by rw [c6, decide_eq_false hhi])
    have hr := run6.trans h7
    rw [show i + measureMovImm64Words cfg.textVaddr + 1 + 1 + 1 + measureMovImm64Words (UInt64.ofNat n) + 1 + 1 = i + W + 5 by omega] at hr
    refine ⟨_, t7, ?_, hr, ?_⟩
    · decide
    · rw [h7.frame.gpr _ (by decide), h6.frame.gpr _ (by decide), h5.frame.gpr _ (by decide), v4]

/-- **The resolver.** `off` is the byte offset of the table from the start of the image. -/
theorem callx_host {cfg : AgaveConfig} {n : Nat} {v : UInt64} {table cold : UInt32} {off : UInt64} {jt jc : Nat}
    {entry : Nat → BitVec 32} (hn : n < 2 ^ 62) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCallxHelperToBuf b cfg n table cold off) cb) (hv : r (.GPR xTmp1) s = v.toBitVec)
    (small : cb.bytes.size < 2 ^ 32)
    -- the two `ADR`s: the table and the cold entry
    (St : ∀ b' : CodeBuf, b'.bytes.size = 4 * (i + measureCallxHelperWords cfg n - 19) →
      BranchSite b' cb offs table (i + measureCallxHelperWords cfg n - 19) jt 18)
    (Sc : ∀ b' : CodeBuf, b'.bytes.size = 4 * (i + measureCallxHelperWords cfg n - 4) →
      BranchSite b' cb offs cold (i + measureCallxHelperWords cfg n - 4) jc 18)
    (hoff : off.toNat = 4 * jt) (htab : ∀ tgt, tgt < n → PcEntry s.mem base jt tgt (entry tgt)) :
    ∃ t, Resolved base img jc entry (callxSlot cfg.textVaddr n v) s t := by
  have hW : measureCallxHelperWords cfg n = measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat n) + 24 := rfl
  rw [callx_eq] at ext
  have e9 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have e8 := (CodeBufExtends.emitArm64Word _ _).trans e9
  have hz := h.pos
  -- sizes of the parts
  have z1 : (callxHigh (callxLow b cfg n) n).bytes.size = 4 * (i + (measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat n)) + 5) := by
    simp only [callxHigh, callxLow, emitArm64Word_size, emitMovImm64ToBuf_size, hz]; omega
  generalize hW' : measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat n) = W at *
  rw [hW, show i + (W + 24) - 19 = i + W + 5 by omega] at St
  rw [hW, show i + (W + 24) - 4 = i + W + 20 by omega] at Sc
  have hle := e8.bytesPrefix.1
  generalize hB1 : callxHigh (callxLow b cfg n) n = B1 at *
  have z2 : (callxEntry B1 table).bytes.size = 4 * (i + W + 10) := by
    simp only [callxEntry, emitArm64Word_size, emitFixupWord_size, z1]; omega
  have z3 : (callxHot (callxEntry B1 table) off).bytes.size = 4 * (i + W + 17) := by
    simp only [callxHot, emitArm64Word_size, z2]; omega
  have z4 : (callxCold (callxHot (callxEntry B1 table) off) cold).bytes.size = 4 * (i + W + 22) := by
    simp only [callxCold, emitArm64Word_size, emitFixupWord_size, z3]; omega
  rw [z4] at hle
  -- prefixes
  have xCold : CodeBufExtends (callxHot (callxEntry B1 table) off) (callxCold (callxHot (callxEntry B1 table) off) cold) := by
    unfold callxCold
    exact (emit3 _ _ _ _).trans ((CodeBufExtends.emitFixupWord _ _ _ _ (by simp only [emitArm64Word_size, z3]; omega)).trans
      (CodeBufExtends.emitArm64Word _ _))
  have xHot : CodeBufExtends (callxEntry B1 table) (callxHot (callxEntry B1 table) off) := by
    unfold callxHot
    exact ((emit3 _ _ _ _).trans (emit3 _ _ _ _)).trans (CodeBufExtends.emitArm64Word _ _)
  have xEntry : CodeBufExtends B1 (callxEntry B1 table) := by
    unfold callxEntry
    exact (CodeBufExtends.emitFixupWord _ _ _ _ (by omega)).trans ((emit3 _ _ _ _).trans (CodeBufExtends.emitArm64Word _ _))
  have eHot := xCold.trans e8
  have eEntry := xHot.trans eHot
  have e1 := xEntry.trans eEntry
  obtain ⟨none1, some1⟩ := callx_bounds (cfg := cfg) (n := n) (v := v) (by omega) h (hB1 ▸ e1) hv
  simp only [hB1] at none1 some1
  rw [hW'] at none1 some1
  have maskW : ((( regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| flagsBit) &&& callxMask) == (regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| flagsBit)) = true := by decide
  have pB1 : CodeBufFixupsWf B1 → CodeBufFixupsWf (callxEntry B1 table) := fun hw => by
    unfold callxEntry
    exact (((( hw.emitFixupWord _ _ _ (by omega)).emitArm64Word _).emitArm64Word _).emitArm64Word _).emitArm64Word _
  have pHot : ∀ {B : CodeBuf}, CodeBufFixupsWf B → CodeBufFixupsWf (callxHot B off) := fun hw => by
    unfold callxHot
    exact ((((((hw.emitArm64Word _).emitArm64Word _).emitArm64Word _).emitArm64Word _).emitArm64Word _).emitArm64Word _).emitArm64Word _
  have pCold : ∀ {B : CodeBuf}, B.bytes.size = 4 * (i + W + 17) → CodeBufFixupsWf B → CodeBufFixupsWf (callxCold B cold) := fun hs hw => by
    unfold callxCold
    exact ((((hw.emitArm64Word _).emitArm64Word _).emitArm64Word _).emitFixupWord _ _ _ (by simp only [emitArm64Word_size, hs]; omega)).emitArm64Word _
  have wB1 : CodeBufFixupsWf B1 := by
    rw [← hB1]
    unfold callxHigh callxLow
    exact ((((((h.wf.of_appendBytes (mov_fixups _ _ _) (by rw [emitMovImm64ToBuf_size]; omega)).emitArm64Word _).emitArm64Word _).emitArm64Word _).of_appendBytes
      (mov_fixups _ _ _) (by rw [emitMovImm64ToBuf_size]; omega)).emitArm64Word _).emitArm64Word _
  cases hsl : callxSlot cfg.textVaddr n v with
  | none =>
    obtain ⟨m, hm, hj⟩ := none1 hsl
    obtain ⟨t1, h1⟩ := fall hj (pCold z3 (pHot (pB1 wB1))) z4
    obtain ⟨t2, h2, v2⟩ := run_word (word_movz64 (rd := xTmp1) (by decide) 0#16 0#2) h1.here e9
    obtain ⟨t3, r3, f3, p3⟩ := run_ret h2.here ext
    obtain ⟨k, hk⟩ := (h1.trans h2).run
    have f2 : Arm64Frame defaultZoneMap callxMask 0 s t2 := by
      have fa := within h1.frame hm
      exact within (fa.trans h2.frame) (by decide)
    refine ⟨t3, ⟨_, hk.trans r3⟩, within (f2.trans f3) (by decide), ?_, ?_⟩
    · rw [p3, f2.gpr _ (by decide)]
    · show r (.GPR xTmp1) t3 = 0#64
      rw [f3.gpr _ (by simp), v2]; decide
  | some tgt =>
    obtain ⟨m, t1, hm, h1, v1⟩ := some1 tgt hsl
    have htn : tgt < n := by
      unfold callxSlot at hsl
      split at hsl
      · cases hsl
      · split at hsl
        · cases hsl
        · injection hsl with hsl; omega
    have mem1 : t1.mem = s.mem := h1.frame.mem_eq_of_pure
    -- the table entry
    unfold callxEntry at eEntry
    have x4 := (CodeBufExtends.emitArm64Word _ _).trans eEntry
    have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
    have x2 := (CodeBufExtends.emitArm64Word _ _).trans x3
    have x1 := (CodeBufExtends.emitArm64Word _ _).trans x2
    obtain ⟨t2, h2, v2⟩ := run_adr (rd := xTmp2) (by decide) h1.here x1 (St _ h1.here.pos)
    obtain ⟨t3, h3, v3⟩ := run_word (.of_step fun a => stepSpec_addReg64Lsl _ a xTmp3 xTmp2 xTmp1 2#6 (by decide) (by decide) (by decide)) h2.here x2
    have v3 : r (.GPR xTmp3) t3 = wordAddr base jt + BitVec.ofNat 64 (4 * tgt) := by
      rw [v3, v2, h2.frame.gpr _ (by decide), v1]
      refine congrArg (wordAddr base jt + ·) ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
      omega
    obtain ⟨t4, h4, v4⟩ := run_word (Arm64FaultPath.word_load .b4 (rt := xTmp3) (rn := xTmp3) (by decide) (by decide) 0#12) h3.here x3
    have v4 : r (.GPR xTmp3) t4 = (entry tgt).setWidth 64 := by
      rw [v4, v3, read_state, h3.frame.mem_eq_of_pure, h2.frame.mem_eq_of_pure, mem1,
        show wordAddr base jt + BitVec.ofNat 64 (4 * tgt) + BitVec.zeroExtend 64 0#12 <<< 2 = wordAddr base jt + BitVec.ofNat 64 (4 * tgt) by simp]
      exact congrArg _ (htab tgt htn)
    obtain ⟨t5, h5, v5⟩ := run_word (.of_step fun a => stepSpec_ubfx64 _ a xWin0 xTmp3 31 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h4.here x4
    have v5 : r (.GPR xWin0) t5 = if (entry tgt).msb then 1#64 else 0#64 := by rw [v5, v4]; exact ubfx_tag _
    have run5 := ((h2.trans h3).trans h4).trans h5
    have a5 : r (.GPR xTmp1) t5 = BitVec.ofNat 64 tgt := (run5.frame.gpr _ (by decide)).trans v1
    have b5 : r (.GPR xTmp2) t5 = wordAddr base jt := by
      rw [h5.frame.gpr _ (by decide), h4.frame.gpr _ (by decide), h3.frame.gpr _ (by decide), v2]
    have d5 : r (.GPR xTmp3) t5 = (entry tgt).setWidth 64 := (h5.frame.gpr _ (by decide)).trans v4
    obtain ⟨j1, j2⟩ := run_cbnzSkip (rt := xWin0) (by decide) 8 (by decide) h5.here eEntry
    have fs1 := within h1.frame hm
    cases hb : (entry tgt).msb with
    | false =>
      obtain ⟨t6, h6⟩ := j2 (by rw [v5, hb]; rfl)
      -- a leader
      unfold callxHot at eHot
      have y6 := (CodeBufExtends.emitArm64Word _ _).trans eHot
      have y5 := (CodeBufExtends.emitArm64Word _ _).trans y6
      have y4 := (CodeBufExtends.emitArm64Word _ _).trans y5
      have y3 := (CodeBufExtends.emitArm64Word _ _).trans y4
      have y2 := (CodeBufExtends.emitArm64Word _ _).trans y3
      have y1 := (CodeBufExtends.emitArm64Word _ _).trans y2
      obtain ⟨u1, k1, w1⟩ := run_word (word_movz64 (rd := xWin0) (by decide) (BitVec.ofNat 16 (off.toNat % 65536)) 0#2) h6.here y1
      obtain ⟨u2, k2, w2⟩ := run_word (.of_step fun a => stepSpec_movk64 _ a xWin0 (BitVec.ofNat 16 ((off.toNat / 65536) % 65536)) 1#2 (by decide)) k1.here y2
      obtain ⟨u3, k3, w3⟩ := run_word (.of_step fun a => stepSpec_movk64 _ a xWin0 (BitVec.ofNat 16 ((off.toNat / 4294967296) % 65536)) 2#2 (by decide)) k2.here y3
      obtain ⟨u4, k4, w4⟩ := run_word (.of_step fun a => stepSpec_movk64 _ a xWin0 (BitVec.ofNat 16 ((off.toNat / 281474976710656) % 65536)) 3#2 (by decide)) k3.here y4
      have w4 : r (.GPR xWin0) u4 = off.toBitVec := by
        rw [w4, w3, w2, w1]; exact movPieces off
      obtain ⟨u5, k5, w5⟩ := run_word (.of_step fun a => stepSpec_subReg64 _ a xTmp2 xTmp2 xWin0 (by decide) (by decide) (by decide)) k4.here y5
      obtain ⟨u6, k6, w6⟩ := run_word (.of_step fun a => stepSpec_addReg64 _ a xTmp1 xTmp2 xTmp3 (by decide) (by decide) (by decide)) k5.here y6
      obtain ⟨u7, r7, f7, p7⟩ := run_ret k6.here eHot
      have run4 := (((h6.trans k1).trans k2).trans k3).trans k4
      have b4 : r (.GPR xTmp2) u4 = wordAddr base jt := (run4.frame.gpr _ (by decide)).trans b5
      have d5' : r (.GPR xTmp3) u5 = (entry tgt).setWidth 64 := by
        rw [k5.frame.gpr _ (by decide), run4.frame.gpr _ (by decide), d5]
      have whole := (run5.trans run4).trans (k5.trans k6)
      have f6 : Arm64Frame defaultZoneMap callxMask 0 s u6 := within (fs1.trans whole.frame) (by decide)
      obtain ⟨ka, ra⟩ := h1.run
      obtain ⟨kb, rb⟩ := whole.run
      refine ⟨u7, ⟨_, (ra.trans rb).trans r7⟩, within (f6.trans f7) (by decide), by rw [p7, f6.gpr _ (by decide)], ?_⟩
      refine ⟨fun _ => ?_, fun h => absurd (hb.symm.trans h) (by decide)⟩
      rw [f7.gpr _ (by simp), w6, w5, b4, w4, d5']
      refine congrArg (· + (entry tgt).setWidth 64) ?_
      apply BitVec.eq_of_toNat_eq
      have e : off.toBitVec.toNat = 4 * jt := hoff
      have := base.isLt
      have := off.toNat_lt
      unfold wordAddr
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, e]
      omega
    | true =>
      obtain ⟨t6, h6⟩ := fall (j1 (by rw [v5, hb]; decide)) (pHot (pB1 wB1)) z3
      -- any other slot
      unfold callxCold at e8
      have y4 := (CodeBufExtends.emitArm64Word _ _).trans e8
      have y3 := (CodeBufExtends.emitFixupWord _ (encodeAdr xTmp1 0#21) cold fixupAdr21 (by simp only [emitArm64Word_size, z3]; omega)).trans y4
      have y2 := (CodeBufExtends.emitArm64Word _ _).trans y3
      have y1 := (CodeBufExtends.emitArm64Word _ _).trans y2
      obtain ⟨u1, k1, w1⟩ := run_word (.of_step fun a => stepSpec_ubfx64 _ a xWin0 xTmp3 0 31 (by decide) (by decide) (by decide) (by decide) (by decide)) h6.here y1
      rw [h6.frame.gpr _ (by simp), d5, ubfx_low31] at w1
      obtain ⟨u2, k2, w2⟩ := run_word (word_lslImm64 (rd := xWin0) (rn := xWin0) 3 (by decide) (by decide) (by decide) (by decide)) k1.here y2
      rw [w1] at w2
      obtain ⟨u3, k3, w3⟩ := run_word (.of_step fun a => stepSpec_movReg64 _ a xWin1 xTmp1 (by decide) (by decide)) k2.here y3
      rw [k2.frame.gpr _ (by decide), k1.frame.gpr _ (by decide), h6.frame.gpr _ (by simp), a5] at w3
      obtain ⟨u4, k4, w4⟩ := run_adr (rd := xTmp1) (by decide) k3.here y4
        (Sc _ k3.here.pos)
      obtain ⟨u5, r5, f5, p5⟩ := run_ret k4.here e8
      have whole := (run5.trans h6).trans (((k1.trans k2).trans k3).trans k4)
      have f4 : Arm64Frame defaultZoneMap callxMask 0 s u4 := within (fs1.trans whole.frame) (by decide)
      obtain ⟨ka, ra⟩ := h1.run
      obtain ⟨kb, rb⟩ := whole.run
      refine ⟨u5, ⟨_, (ra.trans rb).trans r5⟩, within (f4.trans f5) (by decide), by rw [p5, f4.gpr _ (by decide)], ?_⟩
      refine ⟨fun h => absurd (hb.symm.trans h) (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [f5.gpr _ (by simp), w4]
      · rw [f5.gpr _ (by simp), k4.frame.gpr _ (by decide), w3]
      · rw [f5.gpr _ (by simp), k4.frame.gpr _ (by decide), k3.frame.gpr _ (by decide), w2]

end

#trjitt_verify_axioms callx_eq
#trjitt_verify_axioms ubfx_tag
#trjitt_verify_axioms ubfx_low31
#trjitt_verify_axioms movPieces
#trjitt_verify_axioms callx_bounds
#trjitt_verify_axioms callx_host

end Trjitt.Backend.Arm64Call
