import Trjitt.Backend.X64OpSimSlow
import Trjitt.Backend.X64OpSimLatch
import Trjitt.Backend.X64DriverWalk
import Trjitt.Backend.X64SsePubkey
import Trjitt.Ir.MacroLiveness

/-!
# `winLoadPair64`, `winStorePair64` and `pubkeyEqBranch` on x86-64

The three macros that read or write guest memory through a window register. The guest step takes
the bytes from its cached window when it has one and from the address of the replaced accesses
otherwise; the host always goes through the window register. `win_word` is where the two meet: under
the window fact of the slot (`WinExpectHolds`) and the host pointer of the slice (`WinAt`), both
name the same 8 bytes.
-/

namespace Trjitt.Backend.X64OpSimWinMacro

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64SsePubkey
open Trjitt.Backend.X64StoreFault (Is St)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-! ## One 8-byte word of a window -/

/-- `x + off` for an offset inside a window that does not wrap. -/
theorem word_addr {x : UInt64} {minOff off : Int} {k span : Nat}
    (hnw : (x + sextInt64 minOff).toNat + span ≤ 2 ^ 64) (hk : k < span) (he : minOff + (k : Int) = off) :
    (x + sextInt64 off).toNat = (x + sextInt64 minOff).toNat + k := by
  have e : x + sextInt64 off = x + sextInt64 minOff + UInt64.ofNat k := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add]
    show x.toBitVec + BitVec.ofInt 64 off =
      x.toBitVec + BitVec.ofInt 64 minOff + BitVec.ofNat 64 k
    rw [← he, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc]
  rw [e, UInt64.toNat_add]
  have : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

/-- What a window slot knows on both sides: the guest's cached window, if any, is the one `wf`
    describes, and the window register points at the same range. -/
structure WinHere (HL : HostLayout) (st : PackedIrState) (s : State) (ws : UInt8) (wf : WinFact)
    (wr : Bool) : Prop where
  guest : WinExpectHolds st ws (.exact wf)
  host  : WinAt HL st s (winHostReg ws) wf.baseReg wf.minOff.toInt wf.span.toNat wr

section Word

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {st : PackedIrState} {s : State} {ws : UInt8} {wf : WinFact} {wr : Bool}

theorem getWin_valid (hV : PackedIrStateValid st) {lw : LiveWindow} (h : st.getWin ws = some lw) :
    WinValid st.vm lw := by
  unfold PackedIrState.getWin at h
  split at h
  · exact hV.1 lw h
  · exact hV.2 lw h

/-- **The word at offset `k` of a window.** The guest load at its address, the bytes of the cached
    window and the host bytes behind the window register are the same value. -/
theorem win_word (h : WinHere HL st s ws wf wr) (hV : PackedIrStateValid st)
    (hm : GuestMapped ver feat env HL st.vm.mem s) (hg : cfg.enableStackFrameGaps = false)
    {k : Nat} {off : Int} (hk : k + 8 ≤ wf.span.toNat) (ho : wf.minOff.toInt + (k : Int) = off) :
    ∃ v, st.vm.mem.loadWithCfg cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off) = some v ∧
      (∀ lw, st.getWin ws = some lw →
        readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + k) = v) ∧
      X86SpanPerm feat s ⟨Addr.add (s.cpu.gpr.get (winHostReg ws)) k, 8⟩ .read ∧
      rd64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get (winHostReg ws)) k) = v.toBitVec := by
  obtain ⟨v, hl, hp, hr⟩ := h.host.2.load (cfg := cfg) (w := .b8) hm hg hk
    (word_addr h.host.1 (by omega) ho)
  refine ⟨v, hl, fun lw hlw => ?_, hp, ?_⟩
  · have hm' := h.guest lw hlw
    have e := winFact_load_eq_loadWithCfg (cfg := cfg) hg (getWin_valid hV hlw)
      ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩ k off ho (by rw [hm'.2.2.1]; exact hk)
    exact Option.some.inj (e.trans hl)
  · rw [← hr]
    exact (BitVec.setWidth_eq _).symm

/-- The 32 bytes at offset `k` of a window, one permission for the range. -/
theorem win_perm32 (h : WinHere HL st s ws wf wr)
    (hm : GuestMapped ver feat env HL st.vm.mem s) {k : Nat} (hk : k + 32 ≤ wf.span.toNat) :
    X86SpanPerm feat s ⟨Addr.add (s.cpu.gpr.get (winHostReg ws)) k, 32⟩ .read := by
  intro i hi
  have hi' : i < 32 := hi
  obtain ⟨v, -, hp, -⟩ := h.host.2.load (cfg := {}) (w := .b8) (δ := k + 8 * (i / 8)) hm rfl
    (show k + 8 * (i / 8) + 8 ≤ _ by omega) (word_addr h.host.1 (by omega) rfl)
  have h1 := hp (i % 8) (Nat.mod_lt _ (by decide))
  simp only [addr_add_add] at h1 ⊢
  rw [show k + 8 * (i / 8) + i % 8 = k + i by omega] at h1
  exact h1

theorem sext_add (x : UInt64) (off : Int) (k : Nat) :
    x + sextInt64 (off + (k : Int)) = x + sextInt64 off + UInt64.ofNat k := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add]
  show x.toBitVec + BitVec.ofInt 64 (off + (k : Int)) =
    x.toBitVec + BitVec.ofInt 64 off + BitVec.ofNat 64 k
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc]

/-- The four words at offset `k0` of a window. -/
theorem win_words32 (h : WinHere HL st s ws wf wr) (hV : PackedIrStateValid st)
    (hm : GuestMapped ver feat env HL st.vm.mem s) (hg : cfg.enableStackFrameGaps = false)
    {k0 : Nat} {off : Int} (hk : k0 + 32 ≤ wf.span.toNat) (ho : wf.minOff.toInt + (k0 : Int) = off) :
    ∃ x : Nat → UInt64,
      (∀ k, k < 4 → st.vm.mem.loadWithCfg cfg .b8
        (st.vm.getReg wf.baseReg + sextInt64 off + UInt64.ofNat (8 * k)) = some (x k)) ∧
      (∀ lw, st.getWin ws = some lw → k0 + 32 ≤ lw.span ∧ ∀ k, k < 4 →
        readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + k0 + 8 * k) = x k) ∧
      ∀ k, k < 4 → rd64 s.proc.mm.mem
        (Addr.add (s.cpu.gpr.get (winHostReg ws)) (k0 + 8 * k)) = (x k).toBitVec := by
  have W := fun (k : Nat) (hk4 : k < 4) => win_word (cfg := cfg) h hV hm hg (k := k0 + 8 * k)
    (off := off + ((8 * k : Nat) : Int)) (by omega) (by omega)
  refine ⟨fun k => if h4 : k < 4 then (W k h4).choose else 0, fun k h4 => ?_, fun lw hlw => ⟨?_,
    fun k h4 => ?_⟩, fun k h4 => ?_⟩
  · simp only [h4, ↓reduceDIte]
    rw [← sext_add]
    exact (W k h4).choose_spec.1
  · rw [(h.guest lw hlw).2.2.1]
    exact hk
  · simp only [h4, ↓reduceDIte]
    rw [Nat.add_assoc]
    exact (W k h4).choose_spec.2.1 lw hlw
  · simp only [h4, ↓reduceDIte]
    exact (W k h4).choose_spec.2.2.2

/-- **A store at offset `k` of a writable window**, on both sides. -/
theorem win_store (h : WinHere HL st s ws wf true) (hV : PackedIrStateValid st)
    (hm : GuestMapped ver feat env HL st.vm.mem s) (henv : EnvOk feat env s)
    (hg : cfg.enableStackFrameGaps = false) (hwr : wf.writable = true) {k : Nat} {off : Int}
    (hk : k + 8 ≤ wf.span.toNat) (ho : wf.minOff.toInt + (k : Int) = off) (v : UInt64) :
    ∃ m' sp o, st.vm.mem.storeWithCfg cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off) v = some m' ∧
      (∀ lw, st.getWin ws = some lw →
        writeRegionBytes st.vm.mem lw.region (lw.hostOff + k) .b8 v = m') ∧
      Addr.add (s.cpu.gpr.get (winHostReg ws)) k = Addr.add sp.base o ∧
      StoreSite ver feat env HL st.vm.mem m' sp o .b8 v s := by
  obtain ⟨m', sp, o, hs, he, S⟩ := h.host.2.store (cfg := cfg) (w := .b8) hm henv hg hk
    (word_addr h.host.1 (by omega) ho) v
  refine ⟨m', sp, o, hs, fun lw hlw => ?_, he, S⟩
  have hm' := h.guest lw hlw
  have e := winFact_store_eq_storeWithCfg (cfg := cfg) hg (getWin_valid hV hlw)
    ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩ (hm'.2.2.2.trans hwr) k off v ho (by rw [hm'.2.2.1]; exact hk)
  exact Option.some.inj (e.trans hs)

end Word

/-! ## The guest steps -/

section Guest

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

/-- The guest state after `winLoadPair64`. -/
def pairLoaded (st : PackedIrState) (r1 r2 : Sbpf.Reg) (v1 v2 : UInt64) (next : Nat) :
    PackedIrState :=
  { st with vm := { st.vm with cu := st.vm.cu - 2 }, coldMidBlock := false }.setReg2 r1 v1 r2 v2 next

theorem guest_winLoadPair {ws ws' cuT cuA r1 r2 r3 t : UInt8} {a0 a1 : UInt32} {off2 : Int16}
    {d2 : UInt16} {base : Sbpf.Reg} {v1 v2 : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winLoadPair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t base off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (h1 : st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg base + sextInt64 (off2.toInt - 8)) = some v1)
    (h2 : st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg base + sextInt64 off2.toInt) = some v2)
    (w1 : ∀ lw, st.getWin ws = some lw →
      readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + a0.toNat) = v1)
    (w2 : ∀ lw, st.getWin ws = some lw →
      readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + a0.toNat + 8) = v2) :
    ∃ short, stepPackedIr ir sys st =
      .contSpan 1 (pairLoaded st r1 r2 v1 v2 (st.vm.pc + 2)) short := by
  have hf : ¬ st.vm.cu.toInt < 2 := by omega
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show ∃ short, stepMacroOp ir { st with coldMidBlock := false } .winLoadPair64 2 cuT cuA ws r1 r2 r3
    a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = st.getWin ws := rfl
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw]
  cases hw : st.getWin ws with
  | none =>
    simp only [hin, h1, h2, hf, ↓reduceIte]
    exact ⟨_, rfl⟩
  | some lw =>
    by_cases hs : a0.toNat + 16 ≤ lw.span
    · simp only [hs, ↓reduceIte, w1 lw hw, w2 lw hw, hf]
      exact ⟨_, rfl⟩
    · simp only [hs, ↓reduceIte, hin, h1, h2, hf]
      exact ⟨_, rfl⟩

/-- The guest state after `winStorePair64`. -/
def pairStored (st : PackedIrState) (m : GuestMem) (next : Nat) : PackedIrState :=
  { st with vm := { st.vm with cu := st.vm.cu - 2, pc := next, mem := m }, coldMidBlock := false }

theorem guest_winStorePair {ws ws' cuT cuA r1 r2 r3 t : UInt8} {a0 a1 : UInt32} {off2 : Int16}
    {d2 : UInt16} {base : Sbpf.Reg} {m1 m2 : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 base t off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (h1 : st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg base + sextInt64 (off2.toInt - 8))
      (st.vm.getReg r1) = some m1)
    (h2 : m1.storeWithCfg ir.cfg .b8 (st.vm.getReg base + sextInt64 off2.toInt)
      (st.vm.getReg r2) = some m2)
    (w1 : ∀ lw, st.getWin ws = some lw → writeRegionBytes st.vm.mem lw.region
      (lw.hostOff + a0.toNat) .b8 (st.vm.getReg r1) = m1)
    (w2 : ∀ lw, st.getWin ws = some lw → writeRegionBytes m1 lw.region
      (lw.hostOff + a0.toNat + 8) .b8 (st.vm.getReg r2) = m2) :
    ∃ short, stepPackedIr ir sys st =
      .contSpan 1 (pairStored st m2 (st.vm.pc + 2)) short := by
  have hf : ¬ st.vm.cu.toInt < 2 := by omega
  have cold : ∃ short, stepWinStorePairCold ir { st with coldMidBlock := false } r1 r2
      (st.vm.pc + 2) = .contSpan 1 (pairStored st m2 (st.vm.pc + 2)) short := by
    unfold stepWinStorePairCold
    simp only [hin, h1, h2, hf, ↓reduceIte]
    exact ⟨_, rfl⟩
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show ∃ short, stepMacroOp ir { st with coldMidBlock := false } .winStorePair64 2 cuT cuA ws r1 r2
    r3 a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = st.getWin ws := rfl
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw]
  cases hw : st.getWin ws with
  | none => exact cold
  | some lw =>
    by_cases hs : (lw.writable && decide (a0.toNat + 16 ≤ lw.span)) = true
    · have e1 := w1 lw hw
      have e2 := w2 lw hw
      subst e1
      subst e2
      simp only [hs, ↓reduceIte, hf]
      exact ⟨_, rfl⟩
    · simp only [hs]
      exact cold

/-- The verdict of `pubkeyEqBranch` on four pairs of words. -/
def pkTaken (isNe : Bool) (a b : Nat → UInt64) : Bool :=
  let eq := (a 0 == b 0) && (a 1 == b 1) && (a 2 == b 2) && (a 3 == b 3)
  if isNe then !eq else eq

/-- The branch target of `pubkeyEqBranch`. -/
def pkTarget (pc : Nat) (span : UInt8) (a1 : UInt32) : Nat :=
  ((pc : Int) + (if span == 0 then 1 else span.toNat : Nat) +
    (Int16.ofUInt16 a1.toUInt16).toInt).toNat

theorem guest_pubkey {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {bA bB : Sbpf.Reg} {a b : Nat → UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1)
    (hinA : ir.getSlot (st.vm.pc + 3) = .fastWinLoad wa .b8 ta bA offA dA)
    (hinB : ir.getSlot (st.vm.pc + 1) = .fastWinLoad wb .b8 tb bB offB dB)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (lA : ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg bA + sextInt64 (offA.toInt - 8) + UInt64.ofNat (8 * k)) = some (a k))
    (lB : ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg bB + sextInt64 offB.toInt + UInt64.ofNat (8 * k)) = some (b k))
    (wA : ∀ lw, st.getWin wsA = some lw → (a0 &&& 0xFFFF).toNat + 32 ≤ lw.span ∧ ∀ k, k < 4 →
      readRegionBytes (getRegion st.vm.mem lw.region) .b8
        (lw.hostOff + (a0 &&& 0xFFFF).toNat + 8 * k) = a k)
    (wB : ∀ lw, st.getWin wsB = some lw → (a0 >>> 16).toNat + 32 ≤ lw.span ∧ ∀ k, k < 4 →
      readRegionBytes (getRegion st.vm.mem lw.region) .b8
        (lw.hostOff + (a0 >>> 16).toNat + 8 * k) = b k) :
    stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false }
      (if pkTaken (r2 != 0) a b then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA)
      (fun k => st.vm.pc + k)
      (PackedIrState.clearWins { st.vm with
        cu := st.vm.cu - Int64.ofInt
          ((if pkTaken (r2 != 0) a b then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA : Nat) : Int)
        pc := if pkTaken (r2 != 0) a b then pkTarget st.vm.pc span a1
          else st.vm.pc + (if span == 0 then 1 else span.toNat) }) := by
  have lA0 := lA 0 (by decide); have lA1 := lA 1 (by decide)
  have lA2 := lA 2 (by decide); have lA3 := lA 3 (by decide)
  have lB0 := lB 0 (by decide); have lB1 := lB 1 (by decide)
  have lB2 := lB 2 (by decide); have lB3 := lB 3 (by decide)
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show stepMacroOp ir { st with coldMidBlock := false } .pubkeyEqBranch span cuT cuA wsA wsB r2 r3
    a0 a1 = _
  have hgwA : PackedIrState.getWin { st with coldMidBlock := false } wsA = st.getWin wsA := rfl
  have hgwB : PackedIrState.getWin { st with coldMidBlock := false } wsB = st.getWin wsB := rfl
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgwA, hgwB]
  cases hwA : st.getWin wsA with
  | none =>
    simp only [hinA, hinB, lA0, lA1, lA2, lA3, lB0, lB1, lB2, lB3]
    rfl
  | some lA' =>
    cases hwB : st.getWin wsB with
    | none =>
      simp only [hinA, hinB, lA0, lA1, lA2, lA3, lB0, lB1, lB2, lB3]
      rfl
    | some lB' =>
      obtain ⟨sA, eA⟩ := wA lA' hwA
      obtain ⟨sB, eB⟩ := wB lB' hwB
      have a0 := eA 0 (by decide); have a1 := eA 1 (by decide)
      have a2 := eA 2 (by decide); have a3 := eA 3 (by decide)
      have b0 := eB 0 (by decide); have b1 := eB 1 (by decide)
      have b2 := eB 2 (by decide); have b3 := eB 3 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at a0 a1 a2 a3 b0 b1 b2 b3
      simp only [sA, sB, a0, a1, a2, a3, b0, b1, b2, b3]
      rfl

end Guest

/-! ## `winLoadPair64` in a guarded slice -/

/-- The effect of `winLoadPair64` and `pubkeyEqBranch`: the invariant again, every general register
    outside `rs` and every vector register but `xmm0..xmm4`. -/
def WinEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (L : X64Site) (top : Nat) (rs : List X64Reg) : Effect := fun _ s st' t =>
  MemInv ver cfg feat env HL L top st' t ∧ X64StoreFault.Keep rs s.cpu.gpr t.cpu.gpr ∧
    VecKeep s.cpu.vec t.cpu.vec

theorem disp_nat {p : Addr} {k : Nat} (hk : k < 2 ^ 31) :
    p + (Int32.ofInt k).toBitVec.signExtend 64 = Addr.add p k := by
  rw [int32_ofNat_lt31_sext64 k hk]
  rfl

theorem disp_add (n k : Nat) : Int32.ofInt n + Int32.ofNat k = Int32.ofInt (n + k : Nat) := by
  show Int32.ofInt n + Int32.ofInt k = _
  rw [← Int32.ofInt_add]
  rfl

/-- What `emitX64Op` appends for `winLoadPair64` in a guarded slice. -/
def loadPairBuf (b : CodeBuf) (ws r1 r2 : UInt8) (a0 : UInt32) : CodeBuf :=
  emitMov64rm (emitMov64rm b (hostRegOf r1) (winHostReg ws) (Int32.ofInt a0.toNat)) (hostRegOf r2)
    (winHostReg ws) (Int32.ofInt a0.toNat + 8)

theorem emit_winLoadPair {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc bmax cuB : Nat} {w0 w1 : Bool} {redirect : Option (UInt32 × Bool)} {span cuT cuA ws r3 : UInt8}
    {d1 d2 : Fin 10} {a0 a1 : UInt32} :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .winLoadPair64 span cuT cuA ws d1.val.toUInt8
      d2.val.toUInt8 r3 a0 a1) bmax cuB w0 w1 false redirect).cb =
      loadPairBuf b ws d1.val.toUInt8 d2.val.toUInt8 a0 := by
  have h : emitX64MacroStraightLine b .winLoadPair64 cuT cuA ws d1.val.toUInt8 d2.val.toUInt8 r3 a0
      a1 = (loadPairBuf b ws d1.val.toUInt8 d2.val.toUInt8 a0, false, false) := by
    simp only [emitX64MacroStraightLine, fin10_lt10 d1, fin10_lt10 d2, ↓reduceIte]
    rfl
  show emitX64MacroStraightLineToBuf b .winLoadPair64 cuT cuA ws d1.val.toUInt8 d2.val.toUInt8 r3
    a0 a1 w0 w1 = _
  rw [emitX64MacroStraightLineToBuf, h]
  rfl

section Slots

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top : Nat} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {ir : PackedIrProg}
  {sys : SyscallHandler} {n : Nat} {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}
  {plan : MachPlan} {tk : EmitTasks} {bmax cuB : Nat} {w0 w1 : Bool}
  {redirect : Option (UInt32 × Bool)}

/-- **`winLoadPair64`**: two loads off the window register. Under the macro's own window facts the
    guest charges two units and writes both registers, and so does the host. -/
theorem sim_winLoadPair {ws ws' cuT cuA r3 t : UInt8} {d1 d2 : Fin 10} {a0 a1 : UInt32}
    {off2 : Int16} {dt : UInt16} {wf : WinFact} {wr : Bool}
    (hop : ir.getSlot st.vm.pc = .macroOp .winLoadPair64 2 cuT cuA ws d1.val.toUInt8 d2.val.toUInt8
      r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t wf.baseReg off2 dt)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hW : WinHere HL st ms.1 ws wf wr) (hoff : wf.minOff.toInt + (a0.toNat : Int) + 8 = off2.toInt)
    (hspan : a0.toNat + 16 ≤ wf.span.toNat) (hdisp : a0.toNat < 2 ^ 16)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .winLoadPair64 2 cuT cuA ws
      d1.val.toUInt8 d2.val.toUInt8 r3 a0 a1) bmax cuB w0 w1 false redirect).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (MemEff ver cfg a.profile.feat env HL L top [hostReg d1, hostReg d2]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms 2 n (st.vm.pc + 2)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .winLoadPair64 2 cuT cuA ws
        d1.val.toUInt8 d2.val.toUInt8 r3 a0 a1) bmax cuB w0 w1 false redirect).cb.bytes.size) := by
  rw [emit_winLoadPair] at ext ⊢
  obtain ⟨v1, l1, g1, p1, m1⟩ := win_word (cfg := ir.cfg) hW hV hI.mapped hg (k := a0.toNat)
    (off := off2.toInt - 8) (by omega) (by omega)
  obtain ⟨v2, l2, g2, p2, m2⟩ := win_word (cfg := ir.cfg) hW hV hI.mapped hg (k := a0.toNat + 8)
    (off := off2.toInt) (by omega) (by omega)
  obtain ⟨short, guest⟩ := guest_winLoadPair (sys := sys) hcu hpc hcold hop hin hg hfund l1 l2 g1 g2
  -- the bytes
  let i1 := mov64rm (hostReg d1) (winHostReg ws) (Int32.ofInt a0.toNat)
  let i2 := mov64rm (hostReg d2) (winHostReg ws) (Int32.ofInt a0.toNat + 8)
  have hbytes : (loadPairBuf b ws d1.val.toUInt8 d2.val.toUInt8 a0).bytes =
      CodeBuf.pushBytes b.bytes ((i1 ++ i2).map byteToU8) := by
    rw [loadPairBuf, emitMov64rm_bytes, emitMov64rm_bytes, List.map_append, CodeBuf.pushBytes_append,
      hostRegOf_fin10, hostRegOf_fin10]
  obtain ⟨hem, hoffs⟩ := emittedAt_final offs tid hw (b := b)
    (b' := loadPairBuf b ws d1.val.toUInt8 d2.val.toUInt8 a0) rfl
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf'
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  rw [hoffs, hsz, List.length_append, ← Nat.add_assoc]
  have hwin : ∀ d : Fin 10, hostReg d ≠ winHostReg ws := fun d => by
    unfold winHostReg
    split
    · revert d; decide
    · split <;> (revert d; decide)
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  -- the two loads
  obtain ⟨n1, run1, s1⟩ := a.of_execSteps (X64StoreFault.K.mov64rm h0 (hostReg d1) (winHostReg ws)
    (Int32.ofInt a0.toNat) _ _ 0 hc.append_left p1 (Nat.le_refl _)
    (by rw [addr_add_zero]; exact disp_nat (by omega)) rfl) ms.2
  rw [addr_add_zero, m1] at s1
  have hc2 := hc.append_right.of_same_mem_pkru (s2 := n1.1) (by rw [s1.mem]) s1.pkru
  rw [addr_add_add] at hc2
  obtain ⟨mt, run2, s2⟩ := a.of_execSteps (X64StoreFault.K.mov64rm s1 (hostReg d2) (winHostReg ws)
    (Int32.ofInt a0.toNat + 8) _ _ 0 hc2
    (spanPerm_frame s1.pkru (fun _ _ _ _ => by rw [s1.mem]) p2) (Nat.le_refl _)
    (by rw [gprs_get_set_ne _ (hwin d1), addr_add_zero, show (8 : Int32) = Int32.ofNat 8 from rfl,
          disp_add]
        exact disp_nat (by omega)) rfl) n1.2
  rw [addr_add_zero, m2] at s2
  have hd : ∀ d : Fin 10, (⟨d.val.toUInt8.toNat, fin10_lt10 d⟩ : Fin 10) = d :=
    fun d => Fin.ext (fin10_toUInt8_toNat d)
  have r1 : X64SimRel (st.vm.setReg d1.val.toUInt8 v1) n1.1 :=
    x64SimRel_setReg hrel.1 (fin10_lt10 d1) v1 s1.tf
      (by rw [s1.gpr, hd]; exact gprs_get_set_self _ _ _)
      (fun i hi => by
        rw [s1.gpr]
        exact gprs_get_set_ne _ (hostReg_ne_of_ne (fun e => hi (by
          rw [fin10_toUInt8_toNat, e]))) _)
  have r2 : X64SimRel ((st.vm.setReg d1.val.toUInt8 v1).setReg d2.val.toUInt8 v2) mt.1 :=
    x64SimRel_setReg r1 (fin10_lt10 d2) v2 s2.tf
      (by rw [s2.gpr, hd]; exact gprs_get_set_self _ _ _)
      (fun i hi => by
        rw [s2.gpr, s1.gpr]
        exact gprs_get_set_ne _ (hostReg_ne_of_ne (fun e => hi (by
          rw [fin10_toUInt8_toNat, e]))) _)
  have keep : ∀ r, r ≠ hostReg d1 → r ≠ hostReg d2 →
      mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r h1 h2 => by
    rw [s2.gpr, gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h1)]
  refine ⟨_, mt, 1 + 1, Or.inr ⟨short, guest, by decide⟩, rfl, rfl,
    by simp [pairLoaded, PackedIrState.setReg2, VmState.setReg], rfl, run1.trans run2,
    ⟨x64SimRel_of_regs r2 rfl, ?_⟩,
    ⟨s2.rip, loadedX64_of_same_mem_pkru hat.2 s2.mem s2.pkru⟩, ?_, ?_, ?_⟩
  · rw [keep _ (hostReg_ne_x64Cu d1).symm (hostReg_ne_x64Cu d2).symm, hrel.2]
    show _ = (st.vm.cu - 2).toBitVec - BitVec.ofNat 64 n
    rw [Int64.toBitVec_sub, BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm]
    rfl
  · exact hI.sameMem s2.mem s2.pkru
      (keep _ (X64IsaLemmas.hostReg_ne_rsp d1).symm (X64IsaLemmas.hostReg_ne_rsp d2).symm)
      (keep _ (X64IsaLemmas.hostReg_ne_rbp d1).symm (X64IsaLemmas.hostReg_ne_rbp d2).symm)
      s2.ac (s2.df.trans hI.df) s2.shstk rfl rfl
      ((vmState_getReg_setReg_ne _ _ 10 v2 (fun h => fin10_ne10 d2 (by rw [← h]; rfl))).trans
        (vmState_getReg_setReg_ne _ _ 10 v1 (fun h => fin10_ne10 d1 (by rw [← h]; rfl))))
  · intro r hr
    exact keep r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))
  · exact s2.vec

/-! ## `winStorePair64` in a guarded slice -/

/-- A program with configuration `cfg` whose slot `pc` is `op`. -/
def oneSlot (cfg : AgaveConfig) (pc : Nat) (op : IrOpView) : PackedIrProg :=
  { version := .v0, cfg := cfg, entryPc := 0, numSlots := pc + 1
    slots := (PackedIrProg.setSlot
      { version := .v0, entryPc := 0, numSlots := pc + 1
        slots := ⟨Array.replicate (16 * (pc + 1)) 0⟩
        leaders := default, rawText := ByteArray.empty } pc op).slots
    leaders := default, rawText := ByteArray.empty }

theorem oneSlot_get (cfg : AgaveConfig) (pc : Nat) {op : IrOpView} (h : op.WellFormed) :
    (oneSlot cfg pc op).getSlot pc = op := by
  let p : PackedIrProg :=
    { version := .v0, entryPc := 0, numSlots := pc + 1
      slots := ⟨Array.replicate (16 * (pc + 1)) 0⟩
      leaders := default, rawText := ByteArray.empty }
  refine Eq.trans ?_ (PackedIrProg.getSlot_setSlot_self p pc op ?_ h)
  · rfl
  · show 16 * pc + 16 ≤ (Array.replicate (16 * (pc + 1)) (0 : UInt8)).size
    rw [Array.size_replicate]
    omega

/-- One store of the pair at window offset `k`, as emitted. -/
def storeAtBuf (b : CodeBuf) (ws r : UInt8) (disp : Int32) : CodeBuf :=
  emitMemStoreWidth (resolveGuestSrc b r rax).1 .b8 (winHostReg ws) disp (resolveGuestSrc b r rax).2

theorem storeAt_ext (b : CodeBuf) (ws r : UInt8) (disp : Int32) :
    X64Ext b (storeAtBuf b ws r disp) ∧
      (storeAtBuf b ws r disp).fixups.size = b.fixups.size :=
  ⟨(src_ext b r).1.trans (storeW_ext _ _ _ _ _), (src_ext b r).2⟩

theorem emit_winStorePair {ir : PackedIrProg} {span cuT cuA ws r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    {pc : Nat} :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .winStorePair64 span cuT cuA ws r1 r2 r3 a0 a1) bmax cuB
      w0 w1 false redirect).cb =
      storeAtBuf (storeAtBuf b ws r1 (Int32.ofInt a0.toNat)) ws r2 (Int32.ofInt a0.toNat + 8) := rfl

/-- **One store of the pair.** The machine side is a store slot; the guest side is the memory that
    store leaves, one unit charged. -/
theorem store_half (sys : SyscallHandler) {ws r : UInt8} {k n : Nat} {disp : Int32} {off : Int16} {wf : WinFact}
    (hr : r.toNat < 11) (hg : cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hW : WinHere HL st ms.1 ws wf true) (hwr : wf.writable = true)
    (hoff : wf.minOff.toInt + (k : Int) = off.toInt) (hk : k + 8 ≤ wf.span.toNat)
    (hd : ∀ p : Addr, p + disp.toBitVec.signExtend 64 = Addr.add p k)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (storeAtBuf b ws r disp) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (m' : GuestMem) (mt : X64Arch.MachineState) (j : Nat),
      st.vm.mem.storeWithCfg cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off.toInt)
        (st.vm.getReg r) = some m' ∧
      (∀ lw, st.getWin ws = some lw →
        writeRegionBytes st.vm.mem lw.region (lw.hostOff + k) .b8 (st.vm.getReg r) = m') ∧
      StepN a.machine j ms mt ∧ X64Boundary mt.1 (storedTo st m') n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (storeAtBuf b ws r disp).bytes.size) mt.1 ∧
      MemEff ver cfg a.profile.feat env HL L top [rax] st ms.1 (storedTo st m') mt.1 ∧
      PackedIrStateValid (storedTo st m') ∧ WinHere HL (storedTo st m') mt.1 ws wf true := by
  obtain ⟨m', sp, o, hs, hwin, he, S⟩ := win_store hW hV hI.mapped hI.env_ok hg hwr hk hoff
    (st.vm.getReg r)
  have guest := X64OpSimSlow.guest_stx (sys := sys) hcu (Nat.lt_succ_self st.vm.pc) hcold
    (oneSlot_get cfg st.vm.pc (op := .stx .b8 wf.baseReg r off) trivial) hs
  have h := slot_storeReg (sys := sys) hr hI hrel hw wf' hlen ext hat S (X64OpSimMem.winHostReg_ne_rax ws)
    ((hd _).trans he) guest
  obtain ⟨st', mt, j, g1, -, -, -, -, run, bd, at', eff⟩ := h
  rw [guest] at g1
  cases g1
  refine ⟨m', mt, j, hs, hwin, run, bd, at', eff,
    ((stepPackedIr_preserves_valid _ sys hV).1 guest), hW.guest, hW.host.keep ?_ rfl S.layout⟩
  exact eff.2.1 _ (fun h => X64OpSimMem.winHostReg_ne_rax ws (List.mem_singleton.mp h))

theorem cu_two (cu : Int64) : cu - 1 - 1 = cu - 2 := by
  apply Int64.toBitVec_inj.mp
  show cu.toBitVec - 1#64 - 1#64 = cu.toBitVec - 2#64
  rw [BitVec.sub_sub]
  rfl

/-- **`winStorePair64`** in a guarded slice: two stores off a writable window register. -/
theorem sim_winStorePair {ws ws' cuT cuA r1 r2 r3 t : UInt8} {a0 a1 : UInt32} {off1 off2 : Int16}
    {dt : UInt16} {wf : WinFact} (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hop : ir.getSlot st.vm.pc = .macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 wf.baseReg t off2 dt)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hW : WinHere HL st ms.1 ws wf true) (hwr : wf.writable = true)
    (hoff1 : off2.toInt = off1.toInt + 8)
    (hoff : wf.minOff.toInt + (a0.toNat : Int) = off1.toInt)
    (hspan : a0.toNat + 16 ≤ wf.span.toNat) (hdisp : a0.toNat < 2 ^ 16)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3
      a0 a1) bmax cuB w0 w1 false redirect).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (MemEff ver ir.cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms 2 n (st.vm.pc + 2)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .winStorePair64 2 cuT cuA ws
        r1 r2 r3 a0 a1) bmax cuB w0 w1 false redirect).cb.bytes.size) := by
  rw [emit_winStorePair] at ext ⊢
  have x1 := storeAt_ext b ws r1 (Int32.ofInt a0.toNat)
  have x2 := storeAt_ext (storeAtBuf b ws r1 (Int32.ofInt a0.toNat)) ws r2 (Int32.ofInt a0.toNat + 8)
  obtain ⟨m1, s1, j1, l1, w1', run1, bd1, at1, eff1, hV1, hW1⟩ := store_half sys
    (n := n + 1) (off := off1) (k := a0.toNat) hr1 hg hV hW hwr hoff (by omega)
    (fun p => disp_nat (by omega)) hI hcu hcold hrel hw wf' hlen (x2.1.trans ext) hat
  have hcu1 : ¬ (storedTo st m1).vm.cu ≤ 0 := by
    have h := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
    intro hle
    have h1 : (st.vm.cu - Int64.ofInt ((1 : Nat) : Int)).toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
    omega
  obtain ⟨m2, s2, j2, l2, w2', run2, bd2, at2, eff2, -, -⟩ := store_half sys
    (st := storedTo st m1) (n := n) (off := off2) (k := a0.toNat + 8) hr2 hg hV1 hW1 hwr
    (by omega) (by omega)
    (fun p => by
      rw [show (8 : Int32) = Int32.ofNat 8 from rfl, disp_add]
      exact disp_nat (by omega))
    eff1.1 hcu1 rfl bd1 (wf_of_ext_count hw x1.1 x1.2) wf' hlen ext at1
  obtain ⟨short, guest⟩ := guest_winStorePair (sys := sys) (m1 := m1) (m2 := m2) hcu hpc hcold hop
    hin hg hfund (by rw [show off2.toInt - 8 = off1.toInt by omega]; exact l1) l2 w1' w2'
  have e : pairStored st m2 (st.vm.pc + 2) = storedTo (storedTo st m1) m2 := by
    show pairStored st m2 (st.vm.pc + 2) =
      { st with
        vm := { st.vm with cu := st.vm.cu - 1 - 1, mem := m2, pc := st.vm.pc + 1 + 1 }
        coldMidBlock := false }
    rw [cu_two]
    rfl
  rw [e] at guest
  exact ⟨_, s2, j1 + j2, Or.inr ⟨short, guest, by decide⟩, rfl, cu_two _, rfl, rfl, run1.trans run2,
    bd2, at2, eff2.1, eff1.2.1.trans eff2.2.1, eff2.2.2.trans eff1.2.2⟩

/-! ## `pubkeyEqBranch` in a guarded slice -/

/-- `add r15, k` unless `k = 0`. -/
def addMeter (b : CodeBuf) (k : Nat) : CodeBuf :=
  if k == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt k)

/-- What `emitX64Op` appends for `pubkeyEqBranch` in a guarded slice up to the branch, with `exitR`
    the debit left after the macro. -/
def pubkeyJcc (b : CodeBuf) (wsA wsB cuT cuA r2 : UInt8) (a0 : UInt32) (exitR : Nat)
    (tid target : UInt32) : CodeBuf :=
  emitBranchWithOptionalRefund (emitSsePubkey b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16)
    (some (if r2 != 0 then .ne else .e)) tid
    (exitR + (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuT)) target

theorem emit_pubkey {b : CodeBuf} {pc : Nat} {span cuT cuA wsA wsB r2 r3 : UInt8} {a0 a1 : UInt32}
    (hsp : (span == 0) = false) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1)
      bmax cuB w0 w1 false redirect).cb =
    addMeter (pubkeyJcc b wsA wsB cuT cuA r2 a0
        (bmax - min bmax (cuB + max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)))
        (resolveJumpTarget tk.targets (pkTarget pc span a1))
        (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (pkTarget pc span a1))))
      (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuA) := by
  have ht : pkTarget pc span a1 =
      ((pc : Int) + span.toNat + (Int16.ofUInt16 a1.toUInt16).toInt).toNat := by
    unfold pkTarget
    rw [hsp]
    rfl
  rw [ht]
  rfl

/-- The add of the unused debit after a branch that was not taken. -/
theorem addMeter_run {prof : Profile} {base : Addr} {s0 : State} {c : CodeBuf} {k k0 : Nat}
    {G : Gprs} (hw : CodeBufFixupsWf c) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (addMeter c k) cb)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs tid).1)
    (hk : k < 2 ^ 31) (h : Run prof base s0 k0 (x64RemapOff cb offs c.bytes.size) G) :
    ∃ k' G', Run prof base s0 k' (x64RemapOff cb offs (addMeter c k).bytes.size) G' ∧
      (∀ r, r ≠ x64Cu → G'.get r = G.get r) ∧
      G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 k := by
  unfold addMeter at ext ⊢
  cases hz : (k == 0)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    obtain ⟨hb, ho⟩ := lay_bytes offs tid hw wf (emitAlu64ri32_bytes c .add x64Cu (Int32.ofInt k))
      rfl ext
    have hstep : ExecSteps prof (k0 + 1) s0 (fun t => StateAt s0 t
        (base.add (x64RemapOff cb offs (emitAlu64ri32 c .add x64Cu (Int32.ofInt k)).bytes.size))
        (G.set x64Cu (G.get x64Cu + BitVec.ofNat 64 k))) := by
      refine ExecSteps.trans h (fun t1 h1 => ?_)
      have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
      refine (step_alu64ri32 prof t1 .add (by decide) x64Cu (Int32.ofInt k)
        h1.tf_false (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)).mono
        (fun t2 h2 => ?_)
      have h12 := h1.trans h2
      rw [h1.rip_eq, addr_add_add, h1.gprs_eq, ← ho] at h12
      have e : evalX64Alu .add (G.get x64Cu) ((Int32.ofInt k).toBitVec.signExtend 64) =
          G.get x64Cu + BitVec.ofNat 64 k := by
        rw [int32_ofNat_lt31_sext64 k hk]
        rfl
      rw [e] at h12
      exact h12
    exact ⟨_, _, hstep, fun r hr => gprs_get_set_ne _ (Ne.symm hr) _, gprs_get_set_self _ _ _⟩
  · have h0 : k = 0 := beq_iff_eq.mp hz
    subst h0
    exact ⟨k0, G, h, fun _ _ => rfl, (BitVec.add_zero _).symm⟩

/-- The condition the emitter branches on, from `ZF` as the equality of the two keys. -/
theorem pk_cond (isNe : Bool) (x y : Nat → UInt64) (f : Rflags)
    (hz : f.zf = (((x 0).toBitVec == (y 0).toBitVec && (x 1).toBitVec == (y 1).toBitVec) &&
      ((x 2).toBitVec == (y 2).toBitVec && (x 3).toBitVec == (y 3).toBitVec))) :
    f.cond (if isNe then X64Cond.ne else X64Cond.e).code = pkTaken isNe x y := by
  have hz' : f.zf = ((x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)) := by
    rw [hz]
    simp only [X64OpSimDivMacro.u64_beq_bv, Bool.and_assoc]
  unfold pkTaken
  rw [← hz']
  cases isNe <;> rfl

theorem low16_toNat (x : UInt32) : x.toUInt16.toNat = (x &&& 0xFFFF).toNat := by
  rw [UInt32.toNat_toUInt16, UInt32.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 16).symm

theorem high16_toNat (x : UInt32) : (x >>> 16).toUInt16.toNat = (x >>> 16).toNat := by
  rw [UInt32.toNat_toUInt16]
  refine Nat.mod_eq_of_lt ?_
  have h : (x >>> 16).toNat = x.toNat >>> 16 := by
    rw [UInt32.toNat_shiftRight]
    rfl
  rw [h, Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  omega

theorem macroCu_lt (x : UInt8) : Ir.decodeMacroCu x < 256 := by
  unfold Ir.decodeMacroCu
  have := x.toNat_lt
  split <;> omega

theorem winHost_low (ws : UInt8) : (winHostReg ws).val < 8 := by
  unfold winHostReg
  split
  · decide
  · split <;> decide

/-- **`pubkeyEqBranch`** in a guarded slice: the SSE2 compare of the two 32-byte windows, the
    branch, and the return of the debit the outcome did not use. The guest charges the cost of the
    outcome; the host is at the bound target with no debit left, or at the end of the slot. -/
theorem sim_pubkey {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {wfA wfB : WinFact} {wrA wrB : Bool}
    (hsp : (span == 0) = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1)
    (hinA : ir.getSlot (st.vm.pc + 3) = .fastWinLoad wa .b8 ta wfA.baseReg offA dA)
    (hinB : ir.getSlot (st.vm.pc + 1) = .fastWinLoad wb .b8 tb wfB.baseReg offB dB)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hA : WinHere HL st ms.1 wsA wfA wrA) (hB : WinHere HL st ms.1 wsB wfB wrB)
    (oA : wfA.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = offA.toInt)
    (oB : wfB.minOff.toInt + ((a0 >>> 16).toNat : Int) = offB.toInt)
    (sA : (a0 &&& 0xFFFF).toNat + 32 ≤ wfA.span.toNat) (sB : (a0 >>> 16).toNat + 32 ≤ wfB.span.toNat)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) : Nat) ≤ st.vm.cu.toInt)
    (hbmax : bmax - min bmax (cuB + max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)) +
      max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) < 2 ^ 31)
    (hrel : X64Boundary ms.1 st (bmax - min bmax (cuB + max (Ir.decodeMacroCu cuT)
      (Ir.decodeMacroCu cuA)) + max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .pubkeyEqBranch span cuT cuA wsA wsB
      r2 r3 a0 a1) bmax cuB w0 w1 false redirect).cb cb)
    (ht : TargetOk cb offs tid (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))))
    (hnext : x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .pubkeyEqBranch span
      cuT cuA wsA wsB r2 r3 a0 a1) bmax cuB w0 w1 false redirect).cb.bytes.size <
      (finalizeX64CodeBuf cb offs tid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ tkn : Bool, SpanStep a (WinEff ver cfg a.profile.feat env HL L top [x64Cu]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA)
      (if tkn then 0 else bmax - min bmax (cuB + max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)))
      (if tkn then pkTarget st.vm.pc span a1 else st.vm.pc + span.toNat)
      (if tkn then x64RemapOff cb offs offs[(resolveJumpTarget tk.targets
          (pkTarget st.vm.pc span a1)).toNat]!.toNat
       else x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.macroOp .pubkeyEqBranch span
        cuT cuA wsA wsB r2 r3 a0 a1) bmax cuB w0 w1 false redirect).cb.bytes.size) := by
  rw [emit_pubkey hsp] at ext hnext ⊢
  have hct := macroCu_lt cuT
  have hca := macroCu_lt cuA
  have hmT := Nat.le_max_left (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
  have hmA := Nat.le_max_right (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
  generalize hmx : max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) = mx at *
  generalize hex : bmax - min bmax (cuB + mx) = ex at *
  -- the guest
  obtain ⟨x, lx, gx, mx'⟩ := win_words32 (cfg := ir.cfg) hA hV hI.mapped hg sA
    (off := offA.toInt - 8) (by omega)
  obtain ⟨y, ly, gy, my⟩ := win_words32 (cfg := ir.cfg) hB hV hI.mapped hg sB
    (off := offB.toInt) (by omega)
  have guest := guest_pubkey (sys := sys) hcu hpc hcold hop hinA hinB hg lx ly gx gy
  generalize htk : pkTaken (r2 != 0) x y = tkn at guest
  rw [hsp] at guest
  have hpos := macroCost_pos cuT cuA tkn
  have hcost : (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA) ≤ mx := by
    cases tkn <;> assumption
  have gstep := guest_cond_of_eq guest hpos (Int.le_trans (Int.ofNat_le.mpr hcost) hfund)
  -- the layout
  have hb1 := emitSsePubkey_bytes b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16
  have hf1 := emitSsePubkey_fixups b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16
  have x2 : X64Ext (pubkeyJcc b wsA wsB cuT cuA r2 a0 ex
      (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1)))) cb := by
    refine X64Ext.trans ?_ ext
    unfold addMeter
    split
    · exact X64Ext.refl _
    · exact X64Ext.of_pure (by rw [emitAlu64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _) rfl
  have hsz2 := x2.bytes.1
  have grow := (X64DriverWalk.grew_emitBranchWithOptionalRefund
    (b₀ := emitSsePubkey b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16)
    (emitSsePubkey b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16)
    (some (if r2 != 0 then X64Cond.ne else X64Cond.e))
    (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))
    (ex + (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuT))
    (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1)))).ext
    (Nat.lt_of_le_of_lt hsz2 (by omega))
  have hw1 : CodeBufFixupsWf (emitSsePubkey b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16) :=
    hw.of_appendBytes hf1 (by rw [hb1, CodeBuf.pushBytes_size]; omega)
  obtain ⟨x12, hw2⟩ := grow hw1
  obtain ⟨l1, o1⟩ := lay_bytes offs tid hw wf hb1 hf1 (x12.trans x2)
  -- the compare
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  have a16 : (16 : Int32) = Int32.ofNat 16 := rfl
  have dA := low16_toNat a0
  have dB := high16_toNat a0
  have lA := a0.toUInt16.toNat_lt
  have lB := (a0 >>> 16).toUInt16.toNat_lt
  obtain ⟨m1, run1, vec1, cf1, hvec, h1⟩ := a.of_execSteps (ssePubkey_run h0 (winHostReg wsA)
    (winHostReg wsB) (Int32.ofInt a0.toUInt16.toNat) (Int32.ofInt (a0 >>> 16).toUInt16.toNat)
    (winHost_low wsA) (winHost_low wsB) _ _ 0 0 (zellic_bytesAt_of_x64BytesAt_enc hat.2 l1)
    (win_perm32 hA hI.mapped sA) (win_perm32 hB hI.mapped sB) (Nat.le_refl _) (Nat.le_refl _)
    (by rw [addr_add_zero, disp_nat (by omega), dA])
    (by rw [addr_add_zero, disp_nat (by omega), dB])
    (by rw [a16, disp_add, disp_nat (by omega), addr_add_add, dA])
    (by rw [a16, disp_add, disp_nat (by omega), addr_add_add, dB])) ms.2
  rw [addr_add_add, ← o1] at h1
  have hload1 := loadedX64_of_same_mem_pkru hat.2 h1.mem h1.pkru
  have hzf := h1.zf
  dsimp only at hzf
  simp only [rd128_beq, addr_add_add, Nat.add_zero, Nat.zero_add] at hzf
  have wx0 := mx' 0 (by decide); have wx1 := mx' 1 (by decide)
  have wx2 := mx' 2 (by decide); have wx3 := mx' 3 (by decide)
  have wy0 := my 0 (by decide); have wy1 := my 1 (by decide)
  have wy2 := my 2 (by decide); have wy3 := my 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at wx0 wx1 wx2 wx3 wy0 wy1 wy2 wy3
  rw [wx0, wx1, wx2, wx3, wy0, wy1, wy2, wy3] at hzf
  have hcond := (pk_cond (r2 != 0) x y _ hzf).trans htk
  have crun : CondRun a.profile env.code.base m1.1 0 (x64RemapOff cb offs
      (emitSsePubkey b wsA wsB a0.toUInt16 (a0 >>> 16).toUInt16).bytes.size) ms.1.cpu.gpr
      (if r2 != 0 then X64Cond.ne else X64Cond.e) tkn :=
    ExecSteps.zero ⟨⟨rfl, rfl, h1.rip, h1.tf, h1.gpr, rfl, rfl, rfl⟩, hcond⟩
  -- the end of the slot, from any run after the compare that moves only the meter
  have fin : ∀ {k off' n' next back c : Nat} {G : Gprs},
      Run a.profile env.code.base m1.1 k off' G →
      (∀ r, r ≠ x64Cu → G.get r = ms.1.cpu.gpr.get r) →
      G.get x64Cu = ms.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 back → back ≤ ex + mx - c → c ≤ mx →
      n' = ex + mx - c - back →
      (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA) = c →
      (if tkn then pkTarget st.vm.pc span a1
        else st.vm.pc + (if false then 1 else span.toNat)) = next →
      SpanStep a (WinEff ver cfg a.profile.feat env HL L top [x64Cu]) env.code.base
        (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n' next off' := by
    intro k off' n' next back c G hrun hG hcuG hback hc hn hcost' hnext'
    rw [hcost', hnext'] at gstep
    obtain ⟨mt, run2, h2⟩ := a.of_execSteps hrun m1.2
    have hmem : mt.1.proc.mm.mem = ms.1.proc.mm.mem := by rw [h2.proc_eq]; exact h1.mem
    have hpk : mt.1.cpu.pkru = ms.1.cpu.pkru := h2.pkru_eq.trans h1.pkru
    have hgp : ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r hr => by
      rw [h2.gprs_eq]; exact hG r hr
    refine ⟨_, mt, 11 + k, gstep, rfl, rfl, rfl, rfl, run1.trans run2,
      ⟨⟨h2.tf_false, hrel.1.2.1, fun i => ?_⟩, ?_⟩,
      ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hat.2 hmem hpk⟩, ?_, ?_, ?_⟩
    · rw [hgp _ (hostReg_ne_x64Cu i)]
      exact hrel.1.2.2 i
    · rw [h2.gprs_eq, hcuG, hrel.2, show ex + mx = ex + mx - c + c by omega,
        X64OpSimLatch.meter_back st.vm.cu c (ex + mx - c) back hback, hn]
      rfl
    · refine hI.sameMem hmem hpk (hgp _ (by decide)) (hgp _ (by decide)) (h2.ac_eq.trans h1.ac) ?_
        (by rw [h2.thread_eq]; exact h1.shstk) rfl rfl rfl
      exact (congrArg Prod.snd h2.acdf_eq).trans (h1.df.trans hI.df)
    · exact fun r hr => hgp r (fun h => hr (by simp [h]))
    · rw [h2.vec_eq, h1.vec]
      exact hvec
  have hw2' : CodeBufFixupsWf (pubkeyJcc b wsA wsB cuT cuA r2 a0 ex
      (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1)))) := hw2
  have hnext2 : x64RemapOff cb offs (pubkeyJcc b wsA wsB cuT cuA r2 a0 ex
      (resolveJumpTarget tk.targets (pkTarget st.vm.pc span a1))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets
        (pkTarget st.vm.pc span a1)))).bytes.size < (finalizeX64CodeBuf cb offs tid).1.size := by
    refine Nat.lt_of_le_of_lt ?_ hnext
    unfold addMeter at ext ⊢
    split
    · exact Nat.le_refl _
    · rename_i hz
      rw [ite_eq_right hz] at ext
      rw [(lay_bytes offs tid hw2' wf (emitAlu64ri32_bytes _ .add x64Cu _) rfl ext).2]
      exact Nat.le_add_right _ _
  obtain ⟨k2, G2, run2, hG2, hc2⟩ := condBranch_run hw1 wf hload1 crun (by omega) hsize x2 ht hnext2
  refine ⟨tkn, ?_⟩
  cases tkn with
  | true =>
    exact fin (c := Ir.decodeMacroCu cuT) (back := ex + (mx - Ir.decodeMacroCu cuT)) run2 hG2
      (by rw [hc2, ← hmx]; rfl) (by omega) hmT (by show 0 = _; omega) rfl rfl
  | false =>
    obtain ⟨k3, G3, run3, hG3, hc3⟩ := addMeter_run (offs := offs) (tid := tid) hw2' wf ext hload1
      (by omega) run2
    exact fin (c := Ir.decodeMacroCu cuA) (back := mx - Ir.decodeMacroCu cuA) run3 (fun r hr => (hG3 r hr).trans (hG2 r hr))
      (by rw [hc3, hc2]; simp) (by omega) hmA (by show ex = _; omega) rfl rfl

end Slots

#trjitt_verify_axioms win_word
#trjitt_verify_axioms win_store
#trjitt_verify_axioms guest_winLoadPair
#trjitt_verify_axioms guest_winStorePair
#trjitt_verify_axioms guest_pubkey
#trjitt_verify_axioms sim_winLoadPair
#trjitt_verify_axioms sim_winStorePair
#trjitt_verify_axioms sim_pubkey

end Trjitt.Backend.X64OpSimWinMacro
