import Trjitt.Backend.Arm64Walk
import Trjitt.Backend.Arm64WholeSim
import Trjitt.Backend.Arm64Relocation

/-!
# From a halt to the C caller, on ARM64

`common_halt` runs the shared epilogue: the context receives `r0..r10` and the meter, the prologue's
saved registers are popped, and the host is back in its caller as `haltRel` asks.

`fault_halt` runs what the driver emits for a trap: the slot's two-word stub, the dispatcher that
reads the slot's entry of the fault table, and the epilogue. `exit_halt` runs a top-level `exit`.

LNSym keeps instructions apart from data memory. The dispatcher reads its table from the image, so
`EntryAt` asks for the entry's bytes in data memory.
-/

namespace Trjitt.Backend.Arm64FaultPath
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64WholeSim
open Trjitt.Backend.Arm64ColdStepper (emitArm64FaultTableHelper emitArm64CompactIdxJump)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

/-- What the native frame of an activation owes its C caller: the prologue left the return address
    176 bytes above the frame base `fb`, away from the context. -/
structure Caller (ctx sp ret fb : BitVec 64) (M : Memory) : Prop where
  top   : fb + 192#64 = sp
  align : Aligned fb 4
  ctxHi : ctx.toNat + 0x918 ≤ 2 ^ 64
  fbHi  : fb.toNat + 192 ≤ 2 ^ 64
  apart : fb.toNat + 192 ≤ ctx.toNat ∨ ctx.toNat + 0x918 ≤ fb.toNat + 176
  link  : extractLsb' 64 64 (Memory.read_bytes 16 (fb + 176#64) M) = ret

theorem Caller.write {ctx sp ret fb : BitVec 64} {M : Memory} (C : Caller ctx sp ret fb M) {d n : Nat}
    (h : d + n ≤ 0x118) (v : BitVec (n * 8)) :
    Caller ctx sp ret fb (Memory.write_bytes n (ctx + BitVec.ofNat 64 d) v M) := by
  have h1 := C.ctxHi
  have h2 := C.fbHi
  have h3 := C.apart
  refine { C with link := ?_ }
  by_cases hn : n = 0
  · subst hn; exact C.link
  have e1 : (ctx + BitVec.ofNat 64 d).toNat = ctx.toNat + d := add_nat (by omega)
  have e2 : (fb + 176#64).toNat = fb.toNat + 176 := add_nat (i := 176) (by omega)
  rw [read_apart (by omega) (by omega) (by omega)]
  exact C.link

/-- The registers and the meter the epilogue saves lie in the first 96 bytes of the context. -/
theorem saved_apart {s : ArmState} {a : BitVec 64} {k : Nat} (hc : (r (.GPR xCtx) s).toNat + 96 ≤ 2 ^ 64)
    (ha : a.toNat + k ≤ 2 ^ 64)
    (h : a.toNat + k ≤ (r (.GPR xCtx) s).toNat ∨ (r (.GPR xCtx) s).toNat + 96 ≤ a.toNat) :
    Memory.read_bytes k a (savedContext s) = Memory.read_bytes k a s.mem := by
  have e : ∀ d : Nat, d ≤ 80 → (r (.GPR xCtx) s + BitVec.ofNat 64 d).toNat = (r (.GPR xCtx) s).toNat + d :=
    fun d hd => add_nat (by omega)
  have e0 := e 0 (by omega); have e1 := e 16 (by omega); have e2 := e 32 (by omega)
  have e3 := e 48 (by omega); have e4 := e 64 (by omega); have e5 := e 80 (by omega)
  unfold savedContext putPair
  rw [read_apart ha (by omega) (by omega), read_apart ha (by omega) (by omega),
    read_apart ha (by omega) (by omega), read_apart ha (by omega) (by omega),
    read_apart ha (by omega) (by omega), read_apart ha (by omega) (by omega)]

/-- The context fields the epilogue leaves alone. -/
def CtxKept (ctx : BitVec 64) (M : Memory) (t : ArmState) : Prop :=
  ∀ d n, 96 ≤ d → d + n ≤ 0x118 →
    read_mem_bytes n (ctx + BitVec.ofNat 64 d) t = Memory.read_bytes n (ctx + BitVec.ofNat 64 d) M

section
variable {base ctx sp ret fb : BitVec 64} {b bCom cb : CodeBuf} {offs : Array UInt32} {i iCom : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- What the C caller reads after a halt, with the exit code as the raw word in the context. `haltRel` is
    the case of a guest exit code; a host that aborts a syscall may leave any nonzero word. -/
def HaltWord (ctx sp ret : BitVec 64) (ec : BitVec 32) (vm : VmState) (s : ArmState) : Prop :=
  r .ERR s = .None ∧ r .PC s = ret ∧ r (.GPR 31#5) s = sp ∧ contextRegs ctx s vm ∧
  read_mem_bytes 4 (ctx + 96#64) s = ec ∧ read_mem_bytes 8 (ctx + 192#64) s = BitVec.ofNat 64 vm.pc

theorem haltWord_code {code : ExitCode} {vm : VmState} :
    HaltWord ctx sp ret code.toUInt32.toBitVec vm s ↔ haltRel ctx sp ret code vm s := Iff.rfl

/-- The common epilogue is at word `iCom` of the final code. -/
structure Epilogue (bCom cb : CodeBuf) (iCom : Nat) : Prop where
  wf  : CodeBufFixupsWf bCom
  pos : bCom.bytes.size = 4 * iCom
  ext : CodeBufExtends (emitCommonEpilogueToBuf bCom) cb

/-- Memory away from `r0..r10`, the meter and the exit code at the front of the context, and from the halt pc. -/
def EndKept (ctx : BitVec 64) (M : Memory) (t : ArmState) : Prop :=
  ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 →
    a.toNat + n ≤ ctx.toNat ∨ ctx.toNat + 104 ≤ a.toNat ∧ (a.toNat + n ≤ ctx.toNat + 192 ∨ ctx.toNat + 200 ≤ a.toNat) →
    read_mem_bytes n a t = Memory.read_bytes n a M

/-- **The common epilogue.** It writes the first 96 bytes of the context and nothing else. -/
theorem common_ends (E : Epilogue bCom cb iCom) {ec : BitVec 32} {vm : VmState}
    (hat : AtWord base img iCom s) (hb : Boundary s { vm := vm } 0) (hc : r (.GPR xCtx) s = ctx)
    (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ret fb s.mem)
    (hcode : Memory.read_bytes 4 (ctx + 96#64) s.mem = ec)
    (hpc : Memory.read_bytes 8 (ctx + 192#64) s.mem = BitVec.ofNat 64 vm.pc) :
    ∃ k t, StepN arm64HostMachine k s t ∧ HaltWord ctx sp ret ec vm t ∧
      ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 → (a.toNat + n ≤ ctx.toNat ∨ ctx.toNat + 96 ≤ a.toNat) →
        read_mem_bytes n a t = Memory.read_bytes n a s.mem := by
  have h1 := C.ctxHi
  have h2 := C.fbHi
  have h3 := C.apart
  obtain ⟨t, hr, he, _, hm, hsp, hp⟩ := emitCommonEpilogueToBuf_spec E.wf E.pos E.ext hat hb.1 (by rw [hf]; exact C.align)
  have kept : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 → (a.toNat + n ≤ ctx.toNat ∨ ctx.toNat + 96 ≤ a.toNat) →
      read_mem_bytes n a t = Memory.read_bytes n a s.mem := fun a n ha h => by
    rw [read_state, hm]
    exact saved_apart (by rw [hc]; omega) ha (by rw [hc]; exact h)
  have e2 : (fb + 176#64).toNat = fb.toNat + 176 := add_nat (i := 176) (by omega)
  have e3 : (ctx + 96#64).toNat = ctx.toNat + 96 := add_nat (i := 96) (by omega)
  have e4 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  refine ⟨11, t, hr, ⟨he, ?_, by rw [hsp, hf, C.top], savedContext_contextRegs hb hc (by omega) hm,
    (kept _ 4 (by omega) (by omega)).trans hcode, (kept _ 8 (by omega) (by omega)).trans hpc⟩, kept⟩
  rw [hp, hf, kept _ _ (by omega) (by omega)]
  exact C.link

theorem common_halt (E : Epilogue bCom cb iCom) {ec : BitVec 32} {vm : VmState}
    (hat : AtWord base img iCom s) (hb : Boundary s { vm := vm } 0) (hc : r (.GPR xCtx) s = ctx)
    (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ret fb s.mem)
    (hcode : Memory.read_bytes 4 (ctx + 96#64) s.mem = ec)
    (hpc : Memory.read_bytes 8 (ctx + 192#64) s.mem = BitVec.ofNat 64 vm.pc) :
    ∃ k t, StepN arm64HostMachine k s t ∧ HaltWord ctx sp ret ec vm t ∧ CtxKept ctx s.mem t := by
  have h1 := C.ctxHi
  obtain ⟨k, t, hr, hh, kept⟩ := common_ends E hat hb hc hf C hcode hpc
  refine ⟨k, t, hr, hh, fun d n hd hn => ?_⟩
  by_cases h0 : n = 0
  · subst h0; exact BitVec.eq_of_getLsbD_eq (fun j hj => absurd hj (by omega))
  have e1 : (ctx + BitVec.ofNat 64 d).toNat = ctx.toNat + d := add_nat (by omega)
  exact kept _ n (by omega) (by omega)

/-! ## A top-level `exit` -/

theorem code_word (code : ExitCode) : BitVec.setWidth 32
    (BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 (BitVec.ofNat 16 code.toUInt32.toNat) 0#64) =
    code.toUInt32.toBitVec := by cases code <;> decide

/-- `emitEpEntry`: record the exit code, then the common epilogue. -/
theorem entry_ends (E : Epilogue bCom cb iCom) {code : ExitCode} {vm : VmState} {epCommon : UInt32}
    (h : Here base img b i s) (ext : CodeBufExtends (emitEpEntry epCommon b code) cb)
    (L : Link cb offs epCommon i 3 iCom 25) (hb : Boundary s { vm := vm } 0) (hc : r (.GPR xCtx) s = ctx)
    (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ret fb s.mem)
    (hpc : Memory.read_bytes 8 (ctx + 192#64) s.mem = BitVec.ofNat 64 vm.pc) :
    ∃ k t, StepN arm64HostMachine k s t ∧ haltRel ctx sp ret code vm t ∧ EndKept ctx s.mem t := by
  have h1 := C.ctxHi
  unfold emitEpEntry at ext
  dsimp only at ext
  have e2 : CodeBufExtends ((b.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 code.toUInt32.toNat) 0#2)).emitArm64Word
      (encodeStr32 xTmp1 xCtx 24#12)) cb := by
    refine (CodeBufExtends.emitFixupWord _ (encodeB 0#26) epCommon fixupB26 ?_).trans ext
    have := ext.bytesPrefix.1
    rw [emitBToTarget_size] at this
    exact Nat.lt_of_le_of_lt (by omega) L.small
  obtain ⟨t1, w1, v1, o1⟩ := (Walk.start h).word (Arm64OpSimDiv.word_movz64 (by decide) _ 0#2)
    ((CodeBufExtends.emitArm64Word _ _).trans e2)
  obtain ⟨t2, w2, o2⟩ := w1.str32 24#12 (by decide) (by decide) e2 (a := ctx + 96#64) (v := code.toUInt32.toBitVec)
    (by rw [o1 _ (by decide), hc]; rfl) (by rw [v1]; exact code_word code)
  obtain ⟨t3, ⟨k, hk⟩, at3, er3, g3, m3⟩ := w2.jumps (run_b w2.here ext (L.sub (by omega) (by omega)))
  have e96 : (ctx + 96#64).toNat = ctx.toNat + 96 := add_nat (i := 96) (by omega)
  have e192 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  have key : ∀ j : Fin 11, Spares (0 ||| regBit xTmp1.toNat ||| 0) (Arm64IsaLemmas.sbpfGpr j.val) := by
    unfold Spares; decide
  have other : ∀ rn ∈ ([xCtx, 29#5, xCu] : List (BitVec 5)), Spares (0 ||| regBit xTmp1.toNat ||| 0) rn := by
    unfold Spares; decide
  obtain ⟨k', t, hk', hh, kept⟩ := common_ends E (ec := code.toUInt32.toBitVec) (vm := vm) at3
    ⟨er3, (g3 _ (other _ (by simp))).trans hb.2.1, fun j => (g3 _ (key j)).trans (hb.2.2 j)⟩
    ((g3 _ (other _ (by simp))).trans hc) ((g3 _ (other _ (by simp))).trans hf)
    (by rw [m3]; exact C.write (d := 96) (by omega) _)
    (by rw [m3, read_same (by omega) (by omega)])
    (by rw [m3, read_apart (by omega) (by omega) (by omega)]; exact hpc)
  refine ⟨_, t, hk.trans hk', hh, fun a n ha h => ?_⟩
  rw [kept a n ha (by omega), m3, read_apart ha (by omega) (by omega)]

theorem entry_halt (E : Epilogue bCom cb iCom) {code : ExitCode} {vm : VmState} {epCommon : UInt32}
    (h : Here base img b i s) (ext : CodeBufExtends (emitEpEntry epCommon b code) cb)
    (L : Link cb offs epCommon i 3 iCom 25) (hb : Boundary s { vm := vm } 0) (hc : r (.GPR xCtx) s = ctx)
    (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ret fb s.mem)
    (hpc : Memory.read_bytes 8 (ctx + 192#64) s.mem = BitVec.ofNat 64 vm.pc) :
    ∃ k t, StepN arm64HostMachine k s t ∧ haltRel ctx sp ret code vm t := by
  obtain ⟨k, t, h1, h2, -⟩ := entry_ends E h ext L hb hc hf C hpc
  exact ⟨k, t, h1, h2⟩

/-! ## The fault table -/

/-- `ADR` to a resolved target. -/
theorem run_adr {rd : BitVec 5} (hrd : rd ≠ 31#5) {tgt : UInt32} {j : Nat} (h : Here base img b i s)
    (ext : CodeBufExtends (emitFixupWord b (encodeAdr rd 0#21) tgt fixupAdr21) cb)
    (site : BranchSite b cb offs tgt i j 18) :
    ∃ t, HostRun base img (regBit rd.toNat) s (emitFixupWord b (encodeAdr rd 0#21) tgt fixupAdr21) (i + 1) t ∧
      r (.GPR rd) t = wordAddr base j := by
  have hf := Arm64SlowMem.fetch_fixup site ext h.at'.1
  rw [patchArm64Word_Adr_eq] at hf
  have hs : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR rd) (wordAddr base j) s) := by
    rw [stepi_ext_eq_stepi_of_decode h.err h.at'.2 hf (decode_encodeAdr rd _) ⟨trivial, trivial⟩
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      stepi_encodeAdr s _ rd _ hrd h.err h.at'.2 hf]
    have e : wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
        wordAddr base j := by
      have h1 := site.lo
      have h2 := site.hi
      have e1 : BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
          BitVec.ofInt 64 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int)) := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
        rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
      rw [e1]
      unfold wordAddr
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    rw [e]
  have hr := stepN_arm64HostMachine_of_runSteps 1 s
  change StepN _ 1 s (stepi_arm64_ext s) at hr
  rw [hs] at hr
  have ff := arm64Frame_w_pc_w_gpr defaultZoneMap rd hrd (wordAddr base j) (wordAddr base i + 4#64) h.err
  exact ⟨_, ⟨⟨1, hr⟩, ff, ff.err, h.wf.emitFixupWord _ _ _ site.fits, by rw [emitFixupWord_size, h.pos]; omega,
    loadedArm64_of_program_eq h.at'.1 ff.prog, r_of_w_same.trans (wordAddr_succ _ _)⟩,
    by rw [r_of_w_different (by simp), r_of_w_same]⟩

/-- One 8-byte entry of the fault table, in data memory at `a`. -/
structure EntryAt (M : Memory) (a : BitVec 64) (haltPc : BitVec 32) (refund : BitVec 16) (code aux : BitVec 8) : Prop where
  pc     : Memory.read_bytes 4 a M = haltPc
  refund : Memory.read_bytes 2 (a + 4#64) M = refund
  code   : Memory.read_bytes 1 (a + 6#64) M = code
  aux    : Memory.read_bytes 1 (a + 7#64) M = aux

/-- A load of width `w` from a table register. -/
theorem word_load (w : MemWidth) {rt rn : BitVec 5} (h1 : rt ≠ 31#5) (h2 : rn ≠ 31#5) (imm : BitVec 12) :
    WordSpec (encodeLoadWidth w rt rn imm) rt (fun s => BitVec.setWidth 64 (read_mem_bytes w.bytes.toNat
      (r (.GPR rn) s + BitVec.zeroExtend 64 imm <<<
        (match w with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)) s)) :=
  .of_step fun addr => stepSpec_loadWidth _ addr w rt rn imm h1 h2

/-- `CBZ` over the next `n - 1` words. -/
theorem run_cbzSkip {rt : BitVec 5} (hr : rt ≠ 31#5) (n : Nat) (hn : n < 2 ^ 18) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word (encodeCbz64 rt (BitVec.ofNat 19 n))) cb) :
    (r (.GPR rt) s = 0#64 → Jumps base img 0 s (i + n)) ∧
    (r (.GPR rt) s ≠ 0#64 →
      ∃ t, HostRun base img 0 s (b.emitArm64Word (encodeCbz64 rt (BitVec.ofNat 19 n))) (i + 1) t) := by
  obtain ⟨hf, hp⟩ := (stepSpec_cbz64 defaultZoneMap (wordAddr base i) rt (BitVec.ofNat 19 n) hr).sound s h.err
    ⟨h.at'.2, fetch_emitted_word h.wf h.pos ext h.at'.1⟩
  have hrun := stepN_arm64HostMachine_of_runSteps 1 s
  constructor <;> intro hc
  · rw [ite_eq_left hc] at hp
    exact ⟨1, _, hrun, hf, loadedArm64_of_program_eq h.at'.1 hf.prog,
      hp.trans (Arm64SlowMem.branch19 base i n hn)⟩
  · rw [ite_eq_right hc] at hp
    exact ⟨_, ⟨1, hrun⟩, hf, hf.err, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega,
      loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (wordAddr_succ _ _)⟩

/-- The fields the dispatcher fills in besides the exit code and `halt_pc`: for an access violation
    the address and kind the slot left in scratch and the length from the table; otherwise the
    table's fault kind, when it has one. -/
def FaultFields (ctx : BitVec 64) (code aux : BitVec 8) (s t : ArmState) : Prop :=
  if code = 3#8 then
    read_mem_bytes 8 (ctx + 0xF8#64) t = r (.GPR xTmp3) s ∧
    read_mem_bytes 4 (ctx + 0x100#64) t = (aux &&& 0xF#8).setWidth 32 ∧
    read_mem_bytes 4 (ctx + 0x104#64) t = BitVec.setWidth 32 (r (.GPR xTmp2) s)
  else aux >>> 4 ≠ 0#8 → read_mem_bytes 4 (ctx + 0x104#64) t = (aux >>> 4).setWidth 32

theorem ubfx_lo (aux : BitVec 8) :
    BitVec.setWidth 32 (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (aux.setWidth 64)) 0 4).toBitVec =
      (aux &&& 0xF#8).setWidth 32 := by revert aux; decide

theorem ubfx_hi (aux : BitVec 8) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (aux.setWidth 64)) 4 4).toBitVec = (aux >>> 4).setWidth 64 := by
  revert aux; decide

/-- The words of `emitArm64FaultTableHelper` up to the test for an access violation. -/
def dispatchHead (b : CodeBuf) (ft : UInt32) : CodeBuf :=
  let b := emitFixupWord b (encodeAdr xWin0 0#21) ft fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 3#6)
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 0#12)
  let b := b.emitArm64Word (encodeStr64 xWin1 xCtx 24#12)
  let b := b.emitArm64Word (encodeLdrh xWin1 xWin0 2#12)
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)
  let b := b.emitArm64Word (encodeLdrb xTmp1 xWin0 6#12)
  b.emitArm64Word (encodeLdrb xWin1 xWin0 7#12)

/-- Registers the head writes. -/
def headMask : UInt32 := regBit xWin0.toNat ||| regBit xWin1.toNat ||| regBit xCu.toNat ||| regBit xTmp1.toNat

theorem spares_head {rn : BitVec 5} (h : Spares headMask rn) :
    rn ≠ xWin0 ∧ rn ≠ xWin1 ∧ rn ≠ xCu ∧ rn ≠ xTmp1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> unfold Spares <;> decide

/-- **The head of the dispatcher**: the entry of index `idx` is read, `halt_pc` recorded and the
    unused budget given back. -/
theorem dispatch_head {ft : UInt32} {jt idx : Nat} {haltPc : BitVec 32} {refund : BitVec 16} {code aux : BitVec 8}
    (h : Here base img b i s) (ext : CodeBufExtends (dispatchHead b ft) cb)
    (site : BranchSite b cb offs ft i jt 18) (hc : r (.GPR xCtx) s = ctx)
    (hidx : r (.GPR xTmp1) s = BitVec.ofNat 64 idx)
    (E : EntryAt s.mem (wordAddr base jt + BitVec.ofNat 64 (8 * idx)) haltPc refund code aux)
    (hi : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64) (ctxHi : ctx.toNat + 0x918 ≤ 2 ^ 64)
    (apart : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ ctx.toNat ∨
      ctx.toNat + 0x918 ≤ (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat) :
    ∃ t, Walk base img s headMask (Memory.write_bytes 8 (ctx + 192#64) (haltPc.setWidth 64) s.mem)
        (dispatchHead b ft) (i + 8) t ∧
      r (.GPR xCu) t = r (.GPR xCu) s + refund.setWidth 64 ∧ r (.GPR xTmp1) t = code.setWidth 64 ∧
      r (.GPR xWin1) t = aux.setWidth 64 := by
  have hs : ∀ b' : CodeBuf, b' = b → CodeBufExtends (dispatchHead b' ft) cb := fun _ e => e ▸ ext
  unfold dispatchHead at ext ⊢
  dsimp only at ext ⊢
  have e7 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have e6 := (CodeBufExtends.emitArm64Word _ _).trans e7
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  generalize hA : wordAddr base jt + BitVec.ofNat 64 (8 * idx) = A at E hi apart
  have a4 : (A + 4#64).toNat = A.toNat + 4 := add_nat (i := 4) (by omega)
  have a6 : (A + 6#64).toNat = A.toNat + 6 := add_nat (i := 6) (by omega)
  have a7 : (A + 7#64).toNat = A.toNat + 7 := add_nat (i := 7) (by omega)
  have c192 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  obtain ⟨t1, h1, v1⟩ := run_adr (by decide) h e1 site
  have w1 := (Walk.start h).pure h1
  have o1 : ∀ rn, rn ≠ xWin0 → r (.GPR rn) t1 = r (.GPR rn) s :=
    fun rn hn => h1.frame.gpr rn (spares_regBit (Ne.symm hn))
  obtain ⟨t2, w2, v2, o2⟩ := w1.word (.of_step fun a => Arm64SlowMem.stepSpec_addReg64Lsl _ a xWin0 xWin0 xTmp1 3#6
    (by decide) (by decide) (by decide)) e2
  have x2 : r (.GPR xWin0) t2 = A := by
    rw [v2, v1, o1 _ (by decide), hidx, ← hA]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    omega
  obtain ⟨t3, w3, v3, o3⟩ := w2.word (word_load .b4 (by decide) (by decide) 0#12) e3
  have x3 : r (.GPR xWin1) t3 = haltPc.setWidth 64 := by
    rw [v3, x2, read_state, w2.mem, show A + BitVec.zeroExtend 64 0#12 <<< 2 = A by simp]
    exact congrArg _ E.pc
  have cx : ∀ rn, rn ≠ xWin0 → rn ≠ xWin1 → r (.GPR rn) t3 = r (.GPR rn) s := fun rn n1 n2 =>
    (o3 rn n2).trans ((o2 rn n1).trans (o1 rn n1))
  obtain ⟨t4, w4, o4⟩ := w3.str64 24#12 (by decide) (by decide) e4 (a := ctx + 192#64) (v := haltPc.setWidth 64)
    (by rw [cx _ (by decide) (by decide), hc]; rfl) x3
  have z4 : r (.GPR xWin0) t4 = A := (o4 _).trans ((o3 _ (by decide)).trans x2)
  obtain ⟨t5, w5, v5, o5⟩ := w4.word (word_load .b2 (by decide) (by decide) 2#12) e5
  have x5 : r (.GPR xWin1) t5 = refund.setWidth 64 := by
    rw [v5, z4, read_state, w4.mem, show A + BitVec.zeroExtend 64 2#12 <<< 1 = A + 4#64 from rfl]
    refine congrArg _ (Eq.trans ?_ E.refund)
    exact read_apart (k := 2) (by omega) (by omega) (by omega)
  obtain ⟨t6, w6, v6, o6⟩ := w5.word (.of_step fun a => stepSpec_addReg64 _ a xCu xCu xWin1 (by decide) (by decide) (by decide)) e6
  have z6 : r (.GPR xWin0) t6 = A := (o6 _ (by decide)).trans ((o5 _ (by decide)).trans z4)
  obtain ⟨t7, w7, v7, o7⟩ := w6.word (word_load .b1 (by decide) (by decide) 6#12) e7
  have x7 : r (.GPR xTmp1) t7 = code.setWidth 64 := by
    rw [v7, z6, read_state, w6.mem, show A + BitVec.zeroExtend 64 6#12 <<< 0 = A + 6#64 from rfl]
    refine congrArg _ (Eq.trans ?_ E.code)
    exact read_apart (k := 1) (by omega) (by omega) (by omega)
  obtain ⟨t8, w8, v8, o8⟩ := w7.word (word_load .b1 (by decide) (by decide) 7#12) ext
  have x8 : r (.GPR xWin1) t8 = aux.setWidth 64 := by
    rw [v8, (o7 _ (by decide)).trans z6, read_state, w7.mem, show A + BitVec.zeroExtend 64 7#12 <<< 0 = A + 7#64 from rfl]
    refine congrArg _ (Eq.trans ?_ E.aux)
    exact read_apart (k := 1) (by omega) (by omega) (by omega)
  refine ⟨t8, ⟨w8.run, w8.here, fun rn hn => ?_, w8.mem⟩, ?_, (o8 _ (by decide)).trans x7, x8⟩
  · obtain ⟨n1, n2, n3, n4⟩ := spares_head hn
    rw [o8 rn n2, o7 rn n4, o6 rn n3, o5 rn n2, o4, cx rn n1 n2]
  · rw [o8 _ (by decide), o7 _ (by decide), v6, o5 _ (by decide), o4, cx _ (by decide) (by decide), x5]

/-- The words after the head. -/
def dispatchTail (b : CodeBuf) (ep : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (Arm64Emit.encodeCmpImm64 xTmp1 7#12)
  let b := b.emitArm64Word (encodeBcond Cond.eq 2#19)
  let b := b.emitArm64Word (encodeStr32 xTmp1 xCtx 24#12)
  let b := b.emitArm64Word (Arm64Emit.encodeCmpImm64 xTmp1 3#12)
  let b := b.emitArm64Word (encodeBcond Cond.ne 6#19)
  let b := b.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 0 4)
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 64#12)
  let b := b.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
  let b := emitBToTarget b ep
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 4 4)
  let b := b.emitArm64Word (encodeCbz64 xWin1 2#19)
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 65#12)
  emitBToTarget b ep

theorem helper_eq (b : CodeBuf) (ft ep : UInt32) :
    emitArm64FaultTableHelper b ft ep = dispatchTail (dispatchHead b ft) ep := rfl

theorem cmp_eq (x : BitVec 64) (imm : BitVec 12) :
    evalJcc64 .eq (.ofBitVec x) (.ofBitVec (BitVec.zeroExtend 64 imm)) = decide (x = BitVec.zeroExtend 64 imm) := by
  rw [Bool.eq_iff_iff]
  simp only [evalJcc64, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => congrArg UInt64.toBitVec h, fun h => congrArg UInt64.ofBitVec h⟩

theorem cmp_ne (x : BitVec 64) (imm : BitVec 12) :
    evalJcc64 .ne (.ofBitVec x) (.ofBitVec (BitVec.zeroExtend 64 imm)) = !decide (x = BitVec.zeroExtend 64 imm) := by
  rw [← cmp_eq]; rfl

/-- **A trap reaches the C caller.** From the first word of the dispatcher, with the slot's index in
    `xTmp1`, for every exit code but `syscallAbort`, which `abort_halt` covers. -/
theorem fault_halt {ft ep : UInt32} {jt idx : Nat} {refund : BitVec 16} {aux : BitVec 8}
    {code : ExitCode} {vm : VmState} (Ep : Epilogue bCom cb iCom)
    (h : Here base img b i s) (ext : CodeBufExtends (emitArm64FaultTableHelper b ft ep) cb)
    (site : BranchSite b cb offs ft i jt 18) (L : Link cb offs ep i 22 iCom 25)
    (hcode : code ≠ .syscallAbort) (hpc32 : vm.pc < 2 ^ 32)
    (hb : Boundary s { vm := vm } refund.toNat) (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb)
    (C : Caller ctx sp ret fb s.mem) (hidx : r (.GPR xTmp1) s = BitVec.ofNat 64 idx)
    (E : EntryAt s.mem (wordAddr base jt + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 32 vm.pc) refund
      (BitVec.ofNat 8 code.toUInt32.toNat) aux)
    (hi : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64)
    (apart : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ ctx.toNat ∨
      ctx.toNat + 0x918 ≤ (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat) :
    ∃ k t, StepN arm64HostMachine k s t ∧ haltRel ctx sp ret code vm t ∧
      FaultFields ctx (BitVec.ofNat 8 code.toUInt32.toNat) aux s t := by
  have h1 := C.ctxHi
  rw [helper_eq] at ext
  have small : ∀ b' : CodeBuf, CodeBufExtends b' cb → b'.bytes.size < 2 ^ 32 :=
    fun b' e => Nat.lt_of_le_of_lt e.bytesPrefix.1 L.small
  unfold dispatchTail at ext
  dsimp only at ext
  have pre : ∀ b' : CodeBuf, CodeBufExtends (emitBToTarget b' ep) cb → CodeBufExtends b' cb := fun b' e =>
    (CodeBufExtends.emitFixupWord b' (encodeB 0#26) ep fixupB26 (Nat.lt_of_le_of_lt (by
      rw [emitBToTarget_size]; omega) (small _ e))).trans e
  generalize hH : dispatchHead b ft = H at ext
  have e13 := pre _ ext
  have e12 := (CodeBufExtends.emitArm64Word _ _).trans e13
  have e11 := (CodeBufExtends.emitArm64Word _ _).trans e12
  have eB := (CodeBufExtends.emitArm64Word _ _).trans e11
  have e9 := pre _ eB
  have e8 := (CodeBufExtends.emitArm64Word _ _).trans e9
  have e7 := (CodeBufExtends.emitArm64Word _ _).trans e8
  have e6 := (CodeBufExtends.emitArm64Word _ _).trans e7
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  have e0 := (CodeBufExtends.emitArm64Word _ _).trans e1
  obtain ⟨t0, w0, cu0, x0, y0⟩ := dispatch_head h (hH ▸ e0) site hc hidx E hi h1 apart
  rw [hH] at w0
  have c0 : r (.GPR xCtx) t0 = ctx := (w0.gpr _ (by unfold Spares; decide)).trans hc
  have code7 : (BitVec.ofNat 8 code.toUInt32.toNat).setWidth 64 ≠ BitVec.zeroExtend 64 7#12 := by
    cases code <;> first | exact absurd rfl hcode | decide
  obtain ⟨t1, h1', q1⟩ := run_flag (flag_cmpImm64 (rn := xTmp1) 7#12 (cond := .eq) (by decide)) w0.here e1
  rw [cmp_eq, x0, decide_eq_false code7] at q1
  have w1 := w0.pure h1'
  obtain ⟨t2, h2'⟩ := (Arm64OpSimDiv.run_skip 2 (by decide) w1.here e2).2 q1
  have w2 := w1.pure h2'
  have same2 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t2 = r (.GPR rn) t0 := fun rn hn =>
    (h2'.frame.gpr rn (by simp)).trans (h1'.frame.gpr rn (spares_flags hn))
  obtain ⟨t3, w3, o3⟩ := w2.str32 24#12 (by decide) (by decide) e3 (a := ctx + 96#64) (v := code.toUInt32.toBitVec)
    (by rw [same2 _ (by decide), c0]; rfl) (by rw [same2 _ (by decide), x0]; cases code <;> decide)
  obtain ⟨t4, h4', q4⟩ := run_flag (flag_cmpImm64 (rn := xTmp1) 3#12 (cond := .ne) (by decide)) w3.here e4
  have w4 := w3.pure h4'
  have same4 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t4 = r (.GPR rn) t0 := fun rn hn =>
    (h4'.frame.gpr rn (spares_flags hn)).trans ((o3 rn).trans (same2 rn hn))
  rw [cmp_ne, o3, same2 _ (by decide), x0] at q4
  have s96 : (ctx + 96#64).toNat = ctx.toNat + 96 := add_nat (i := 96) (by omega)
  have s192 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  have sF8 : (ctx + 0xF8#64).toNat = ctx.toNat + 0xF8 := add_nat (i := 0xF8) (by omega)
  have s100 : (ctx + 0x100#64).toNat = ctx.toNat + 0x100 := add_nat (i := 0x100) (by omega)
  have s104 : (ctx + 0x104#64).toNat = ctx.toNat + 0x104 := add_nat (i := 0x104) (by omega)
  have pc64 : (BitVec.ofNat 32 vm.pc).setWidth 64 = BitVec.ofNat 64 vm.pc := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  -- the epilogue, from any state the two arms reach
  have finish : ∀ (m : UInt32) (M : Memory) (u : ArmState), (∃ k, StepN arm64HostMachine k s u) →
      AtWord base img iCom u → r .ERR u = .None →
      (∀ rn, Spares m rn → r (.GPR rn) u = r (.GPR rn) s) →
      (∀ rn ∈ ([xCtx, 29#5] : List (BitVec 5)), Spares m rn) → (∀ j : Fin 11, Spares m (Arm64IsaLemmas.sbpfGpr j.val)) →
      r (.GPR xCu) u = r (.GPR xCu) t0 → u.mem = M → Caller ctx sp ret fb M →
      Memory.read_bytes 4 (ctx + 96#64) M = code.toUInt32.toBitVec →
      Memory.read_bytes 8 (ctx + 192#64) M = BitVec.ofNat 64 vm.pc →
      ∃ k t, StepN arm64HostMachine k s t ∧ haltRel ctx sp ret code vm t ∧ CtxKept ctx M t := by
    intro m M u ⟨k, hk⟩ ha he hg hm1 hm2 hcu hmem hC r1 r2
    subst hmem
    obtain ⟨k', t, hk', hh, hkeep⟩ := common_halt Ep (ec := code.toUInt32.toBitVec) (vm := vm) ha
      ⟨he, by rw [hcu, cu0, hb.2.1]; simp only [BitVec.sub_zero]
              rw [show BitVec.ofNat 64 refund.toNat = refund.setWidth 64 from
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth])]
              exact BitVec.sub_add_cancel _ _,
        fun j => (hg _ (hm2 j)).trans (hb.2.2 j)⟩
      ((hg _ (hm1 _ (by simp))).trans hc) ((hg _ (hm1 _ (by simp))).trans hf) hC r1 r2
    exact ⟨_, t, hk.trans hk', hh, hkeep⟩
  have C3 : Caller ctx sp ret fb (Memory.write_bytes 4 (ctx + 96#64) code.toUInt32.toBitVec
      (Memory.write_bytes 8 (ctx + 192#64) ((BitVec.ofNat 32 vm.pc).setWidth 64) s.mem)) :=
    (C.write (d := 192) (by omega) _).write (d := 96) (by omega) _
  by_cases hav : code = .accessViolation
  · subst hav
    obtain ⟨t5, h5'⟩ := (Arm64OpSimDiv.run_skip 6 (by decide) w4.here e5).2 (q4.trans (by decide))
    have w5 := w4.pure h5'
    have same5 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t5 = r (.GPR rn) t0 := fun rn hn =>
      (h5'.frame.gpr rn (by simp)).trans (same4 rn hn)
    obtain ⟨t6, w6, o6⟩ := w5.str64 31#12 (by decide) (by decide) e6 (a := ctx + 0xF8#64) (v := r (.GPR xTmp3) s)
      (by rw [same5 _ (by decide), c0]; rfl) ((same5 _ (by decide)).trans (w0.gpr _ (by unfold Spares; decide)))
    obtain ⟨t7, w7, v7, o7⟩ := w6.word (.of_step fun a => stepSpec_ubfx64 _ a xWin1 xWin1 0 4 (by decide) (by decide)
      (by decide) (by decide) (by decide)) e7
    rw [o6, same5 _ (by decide), y0] at v7
    obtain ⟨t8, w8, o8⟩ := w7.str32 64#12 (by decide) (by decide) e8 (a := ctx + 0x100#64)
      (v := (aux &&& 0xF#8).setWidth 32)
      (by rw [o7 _ (by decide), o6, same5 _ (by decide), c0]; rfl) (by rw [v7]; exact ubfx_lo aux)
    obtain ⟨t9, w9, o9⟩ := w8.str32 65#12 (by decide) (by decide) e9 (a := ctx + 0x104#64)
      (v := BitVec.setWidth 32 (r (.GPR xTmp2) s))
      (by rw [o8, o7 _ (by decide), o6, same5 _ (by decide), c0]; rfl)
      (by rw [o8, o7 _ (by decide), o6, same5 _ (by decide), w0.gpr _ (by unfold Spares; decide)])
    obtain ⟨k9, r9⟩ := w9.run
    obtain ⟨kb, u, rb, fb', ha⟩ := run_b w9.here eB (L.sub (by omega) (by omega))
    have all : ∀ rn, r (.GPR rn) u = r (.GPR rn) t9 := fun rn => fb'.gpr rn (by simp)
    obtain ⟨k, t, hk, hh, hkeep⟩ := finish _ _ u ⟨_, r9.trans rb⟩ ha fb'.err
      (fun rn hn => (all rn).trans (w9.gpr rn hn)) (by unfold Spares; decide) (by unfold Spares; decide)
      (by rw [all, o9, o8, o7 _ (by decide), o6, same5 _ (by decide)]) (fb'.mem_eq_of_pure.trans w9.mem)
      (((C3.write (d := 0xF8) (by omega) _).write (d := 0x100) (by omega) _).write (d := 0x104) (by omega) _)
      (by rw [read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
            read_apart (by omega) (by omega) (by omega), read_same (by omega) (by omega)])
      (by rw [read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
            read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
            read_same (by omega) (by omega), pc64])
    refine ⟨k, t, hk, hh, ?_⟩
    unfold FaultFields
    rw [ite_eq_left (by decide)]
    refine ⟨(hkeep 0xF8 8 (by omega) (by omega)).trans ?_, (hkeep 0x100 4 (by omega) (by omega)).trans ?_,
      (hkeep 0x104 4 (by omega) (by omega)).trans ?_⟩
    · rw [read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
        read_same (by omega) (by omega)]
    · rw [read_apart (by omega) (by omega) (by omega), read_same (by omega) (by omega)]
    · rw [read_same (by omega) (by omega)]
  · have hne : BitVec.ofNat 8 code.toUInt32.toNat ≠ 3#8 := by
      cases code <;> first | exact absurd rfl hav | decide
    have q4' : ConditionHolds Cond.ne t4 = true := q4.trans (by
      cases code <;> first | exact absurd rfl hav | decide)
    have hj := (Arm64OpSimDiv.run_skip 6 (by decide) w4.here e5).1 q4'
    have wfB := (((((w4.here.wf.emitArm64Word (encodeBcond Cond.ne 6#19)).emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)).emitArm64Word
      (encodeUbfx64 xWin1 xWin1 0 4)).emitArm64Word (encodeStr32 xWin1 xCtx 64#12)).emitArm64Word
      (encodeStr32 xTmp2 xCtx 65#12)).emitFixupWord (encodeB 0#26) ep fixupB26 (small _ e9)
    obtain ⟨t5, h5'⟩ := Arm64OpSimDiv.fall hj wfB (by
      have := w4.here.pos
      simp only [emitArm64Word_size, emitFixupWord_size] at this ⊢; omega)
    have w5 := w4.pure h5'
    have same5 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t5 = r (.GPR rn) t0 := fun rn hn =>
      (h5'.frame.gpr rn (by simp)).trans (same4 rn hn)
    obtain ⟨t6, w6, v6, o6⟩ := w5.word (.of_step fun a => stepSpec_ubfx64 _ a xWin1 xWin1 4 4 (by decide) (by decide)
      (by decide) (by decide) (by decide)) e11
    rw [same5 _ (by decide), y0, ubfx_hi] at v6
    have zero : (aux >>> 4).setWidth 64 = 0#64 ↔ aux >>> 4 = 0#8 :=
      (by decide : ∀ x : BitVec 8, x.setWidth 64 = 0#64 ↔ x = 0#8) _
    obtain ⟨z1, z2⟩ := run_cbzSkip (rt := xWin1) (by decide) 2 (by decide) w6.here e12
    have r1 : Memory.read_bytes 4 (ctx + 96#64) (Memory.write_bytes 4 (ctx + 96#64) code.toUInt32.toBitVec
        (Memory.write_bytes 8 (ctx + 192#64) ((BitVec.ofNat 32 vm.pc).setWidth 64) s.mem)) =
        code.toUInt32.toBitVec := read_same (by omega) (by omega)
    have r2 : Memory.read_bytes 8 (ctx + 192#64) (Memory.write_bytes 4 (ctx + 96#64) code.toUInt32.toBitVec
        (Memory.write_bytes 8 (ctx + 192#64) ((BitVec.ofNat 32 vm.pc).setWidth 64) s.mem)) =
        BitVec.ofNat 64 vm.pc := by
      rw [read_apart (by omega) (by omega) (by omega), read_same (by omega) (by omega), pc64]
    by_cases hk0 : aux >>> 4 = 0#8
    · have hj' := z1 (v6.trans (zero.mpr hk0))
      have wfE := ((w6.here.wf.emitArm64Word (encodeCbz64 xWin1 2#19)).emitArm64Word (encodeStr32 xWin1 xCtx 65#12))
      obtain ⟨t7, h7'⟩ := Arm64OpSimDiv.fall hj' wfE (by
        have := w6.here.pos
        simp only [emitArm64Word_size] at this ⊢; omega)
      have w7 := w6.pure h7'
      obtain ⟨k7, r7⟩ := w7.run
      obtain ⟨kb, u, rb, fb', ha⟩ := run_b w7.here ext (L.sub (by omega) (by omega))
      have all : ∀ rn, r (.GPR rn) u = r (.GPR rn) t7 := fun rn => fb'.gpr rn (by simp)
      obtain ⟨k, t, hk, hh, _⟩ := finish _ _ u ⟨_, r7.trans rb⟩ ha fb'.err
        (fun rn hn => (all rn).trans (w7.gpr rn hn)) (by unfold Spares; decide) (by unfold Spares; decide)
        (by rw [all, h7'.frame.gpr _ (by simp), o6 _ (by decide), same5 _ (by decide)])
        (fb'.mem_eq_of_pure.trans w7.mem) C3 r1 r2
      refine ⟨k, t, hk, hh, ?_⟩
      unfold FaultFields
      rw [ite_eq_right hne]
      exact fun h => absurd hk0 h
    · obtain ⟨t7, h7'⟩ := z2 (by rw [v6]; exact fun h => hk0 (zero.mp h))
      have w7 := w6.pure h7'
      obtain ⟨t8, w8, o8⟩ := w7.str32 65#12 (by decide) (by decide) e13 (a := ctx + 0x104#64)
        (v := (aux >>> 4).setWidth 32)
        (by rw [h7'.frame.gpr _ (by simp), o6 _ (by decide), same5 _ (by decide), c0]; rfl)
        (by rw [h7'.frame.gpr _ (by simp), v6]
            exact (by decide : ∀ x : BitVec 8, BitVec.setWidth 32 (x.setWidth 64) = x.setWidth 32) _)
      obtain ⟨k8, r8⟩ := w8.run
      obtain ⟨kb, u, rb, fb', ha⟩ := run_b w8.here ext (L.sub (by omega) (by omega))
      have all : ∀ rn, r (.GPR rn) u = r (.GPR rn) t8 := fun rn => fb'.gpr rn (by simp)
      obtain ⟨k, t, hk, hh, hkeep⟩ := finish _ _ u ⟨_, r8.trans rb⟩ ha fb'.err
        (fun rn hn => (all rn).trans (w8.gpr rn hn)) (by unfold Spares; decide) (by unfold Spares; decide)
        (by rw [all, o8, h7'.frame.gpr _ (by simp), o6 _ (by decide), same5 _ (by decide)])
        (fb'.mem_eq_of_pure.trans w8.mem) (C3.write (d := 0x104) (by omega) _)
        (by rw [read_apart (by omega) (by omega) (by omega)]; exact r1)
        (by rw [read_apart (by omega) (by omega) (by omega)]; exact r2)
      refine ⟨k, t, hk, hh, ?_⟩
      unfold FaultFields
      rw [ite_eq_right hne]
      exact fun _ => (hkeep 0x104 4 (by omega) (by omega)).trans (read_same (by omega) (by omega))

/-- **An aborted syscall reaches the C caller.** Its stub's table entry says `syscallAbort`, and the
    dispatcher keeps the exit code the syscall left in the context, whichever it is. -/
theorem abort_halt {ft ep : UInt32} {jt idx : Nat} {refund : BitVec 16} {ec : BitVec 32} {vm : VmState}
    (Ep : Epilogue bCom cb iCom) (h : Here base img b i s) (ext : CodeBufExtends (emitArm64FaultTableHelper b ft ep) cb)
    (site : BranchSite b cb offs ft i jt 18) (L : Link cb offs ep i 22 iCom 25) (hpc32 : vm.pc < 2 ^ 32)
    (hb : Boundary s { vm := vm } refund.toNat) (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb)
    (C : Caller ctx sp ret fb s.mem) (hidx : r (.GPR xTmp1) s = BitVec.ofNat 64 idx)
    (hcode : Memory.read_bytes 4 (ctx + 96#64) s.mem = ec)
    (E : EntryAt s.mem (wordAddr base jt + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 32 vm.pc) refund 7#8 0#8)
    (hi : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64)
    (apart : (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ ctx.toNat ∨
      ctx.toNat + 0x918 ≤ (wordAddr base jt + BitVec.ofNat 64 (8 * idx)).toNat) :
    ∃ k t, StepN arm64HostMachine k s t ∧ HaltWord ctx sp ret ec vm t := by
  have h1 := C.ctxHi
  rw [helper_eq] at ext
  have small : ∀ b' : CodeBuf, CodeBufExtends b' cb → b'.bytes.size < 2 ^ 32 :=
    fun b' e => Nat.lt_of_le_of_lt e.bytesPrefix.1 L.small
  unfold dispatchTail at ext
  dsimp only at ext
  have pre : ∀ b' : CodeBuf, CodeBufExtends (emitBToTarget b' ep) cb → CodeBufExtends b' cb := fun b' e =>
    (CodeBufExtends.emitFixupWord b' (encodeB 0#26) ep fixupB26 (Nat.lt_of_le_of_lt (by
      rw [emitBToTarget_size]; omega) (small _ e))).trans e
  generalize hH : dispatchHead b ft = H at ext
  have e13 := pre _ ext
  have e12 := (CodeBufExtends.emitArm64Word _ _).trans e13
  have e11 := (CodeBufExtends.emitArm64Word _ _).trans e12
  have eB := (CodeBufExtends.emitArm64Word _ _).trans e11
  have e9 := pre _ eB
  have e8 := (CodeBufExtends.emitArm64Word _ _).trans e9
  have e7 := (CodeBufExtends.emitArm64Word _ _).trans e8
  have e6 := (CodeBufExtends.emitArm64Word _ _).trans e7
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  have e0 := (CodeBufExtends.emitArm64Word _ _).trans e1
  obtain ⟨t0, w0, cu0, x0, y0⟩ := dispatch_head h (hH ▸ e0) site hc hidx E hi h1 apart
  rw [hH] at w0
  -- `exitCode = 7`: over the store of the exit code
  obtain ⟨t1, h1', q1⟩ := run_flag (flag_cmpImm64 (rn := xTmp1) 7#12 (cond := .eq) (by decide)) w0.here e1
  rw [cmp_eq, x0] at q1
  have w1 := w0.pure h1'
  have p1 := w1.here.pos
  obtain ⟨t2, h2'⟩ := Arm64OpSimDiv.fall ((Arm64OpSimDiv.run_skip 2 (by decide) w1.here e2).1 (q1.trans (by decide)))
    ((w1.here.wf.emitArm64Word (encodeBcond Cond.eq 2#19)).emitArm64Word (encodeStr32 xTmp1 xCtx 24#12))
    (by simp only [emitArm64Word_size] at p1 ⊢; omega)
  have w2 := w1.pure h2'
  -- not an access violation
  obtain ⟨t4, h4', q4⟩ := run_flag (flag_cmpImm64 (rn := xTmp1) 3#12 (cond := .ne) (by decide)) w2.here e4
  have w4 := w2.pure h4'
  have same : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t4 = r (.GPR rn) t0 := fun rn hn =>
    (h4'.frame.gpr rn (spares_flags hn)).trans ((h2'.frame.gpr rn (by simp)).trans (h1'.frame.gpr rn (spares_flags hn)))
  rw [cmp_ne, h2'.frame.gpr _ (by simp), h1'.frame.gpr _ (spares_flags (by decide)), x0] at q4
  have p4 := w4.here.pos
  have wfB := (((((w4.here.wf.emitArm64Word (encodeBcond Cond.ne 6#19)).emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)).emitArm64Word
    (encodeUbfx64 xWin1 xWin1 0 4)).emitArm64Word (encodeStr32 xWin1 xCtx 64#12)).emitArm64Word
    (encodeStr32 xTmp2 xCtx 65#12)).emitFixupWord (encodeB 0#26) ep fixupB26 (small _ e9)
  obtain ⟨t5, h5'⟩ := Arm64OpSimDiv.fall ((Arm64OpSimDiv.run_skip 6 (by decide) w4.here e5).1 (q4.trans (by decide))) wfB
    (by simp only [emitArm64Word_size, emitFixupWord_size] at p4 ⊢; omega)
  have w5 := w4.pure h5'
  -- no fault kind
  obtain ⟨t6, w6, v6, o6⟩ := w5.word (.of_step fun a => stepSpec_ubfx64 _ a xWin1 xWin1 4 4 (by decide) (by decide)
    (by decide) (by decide) (by decide)) e11
  rw [h5'.frame.gpr _ (by simp), same _ (by decide), y0] at v6
  have p6 := w6.here.pos
  obtain ⟨t7, h7'⟩ := Arm64OpSimDiv.fall ((run_cbzSkip (rt := xWin1) (by decide) 2 (by decide) w6.here e12).1
      (v6.trans (by decide))) ((w6.here.wf.emitArm64Word (encodeCbz64 xWin1 2#19)).emitArm64Word (encodeStr32 xWin1 xCtx 65#12))
    (by simp only [emitArm64Word_size] at p6 ⊢; omega)
  have w7 := w6.pure h7'
  obtain ⟨k7, r7⟩ := w7.run
  obtain ⟨kb, u, rb, fb', ha⟩ := run_b w7.here ext (L.sub (by omega) (by omega))
  have all : ∀ rn, r (.GPR rn) u = r (.GPR rn) t7 := fun rn => fb'.gpr rn (by simp)
  have hm : u.mem = _ := fb'.mem_eq_of_pure.trans w7.mem
  have s96 : (ctx + 96#64).toNat = ctx.toNat + 96 := add_nat (i := 96) (by omega)
  have s192 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  obtain ⟨k', t, hk', hh, _⟩ := common_halt Ep (ec := ec) (vm := vm) ha
    ⟨fb'.err, by
      rw [all, h7'.frame.gpr _ (by simp), o6 _ (by decide), h5'.frame.gpr _ (by simp), same _ (by decide), cu0, hb.2.1]
      simp only [BitVec.sub_zero]
      rw [show BitVec.ofNat 64 refund.toNat = refund.setWidth 64 from
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth])]
      exact BitVec.sub_add_cancel _ _,
      fun j => (all _).trans ((w7.gpr _ (by revert j; unfold Spares; decide)).trans (hb.2.2 j))⟩
    ((all _).trans ((w7.gpr _ (by unfold Spares; decide)).trans hc))
    ((all _).trans ((w7.gpr _ (by unfold Spares; decide)).trans hf))
    (by rw [hm]; exact C.write (d := 192) (by omega) _)
    (by rw [hm, read_apart (by omega) (by omega) (by omega)]; exact hcode)
    (by rw [hm, read_same (by omega) (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega)
  exact ⟨_, t, (r7.trans rb).trans hk', hh⟩

/-- The slot's own two words: the entry's index, and the jump to the dispatcher. -/
theorem stub_jump {idx : UInt32} {helper : UInt32} {j : Nat} (h : Here base img b i s)
    (ext : CodeBufExtends (emitArm64CompactIdxJump b idx helper) cb)
    (L : Link cb offs helper i (measureMovImm64Words idx.toUInt64 + 1) j 25) :
    ∃ k t, StepN arm64HostMachine k s t ∧ AtWord base img j t ∧ r .ERR t = .None ∧
      r (.GPR xTmp1) t = BitVec.ofNat 64 idx.toNat ∧ (∀ rn, rn ≠ xTmp1 → r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = s.mem := by
  unfold emitArm64CompactIdxJump at ext
  dsimp only at ext
  have e1 := (CodeBufExtends.emitFixupWord _ (encodeB 0#26) helper fixupB26 (Nat.lt_of_le_of_lt (by
    have := ext.bytesPrefix.1
    rw [emitBToTarget_size] at this; omega) L.small)).trans ext
  obtain ⟨t, hr, hv⟩ := run_mov (rd := xTmp1) (by decide) idx.toUInt64 h e1
  obtain ⟨k, hk⟩ := hr.run
  obtain ⟨k', u, hk', hf, ha⟩ := run_b hr.here ext (L.sub (by omega) (by omega))
  refine ⟨_, u, hk.trans hk', ha, hf.err, ((hf.gpr _ (by simp)).trans hv).trans ?_, fun rn hn =>
    (hf.gpr rn (by simp)).trans (hr.frame.gpr rn (spares_regBit (Ne.symm hn))),
    hf.mem_eq_of_pure.trans hr.frame.mem_eq_of_pure⟩
  apply BitVec.eq_of_toNat_eq
  have := idx.toNat_lt
  show idx.toUInt64.toNat = _
  rw [UInt32.toNat_toUInt64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## From a slot's trap to the C caller -/

/-- Where the final code keeps the stub of one fault, the dispatcher, the fault table and the
    epilogue, and what the table says about this fault. -/
structure StubAt (base : BitVec 64) (cb : CodeBuf) (offs : Array UInt32) (ctx : BitVec 64) (M : Memory)
    (q iCom : Nat) (haltPc refund : Nat) (code : ExitCode) (aux : BitVec 8) : Prop where
  stub : ∃ (bs bh : CodeBuf) (idx helper ft ep : UInt32) (jh jt : Nat),
    CodeBufFixupsWf bs ∧ bs.bytes.size = 4 * q ∧ CodeBufExtends (emitArm64CompactIdxJump bs idx helper) cb ∧
    Link cb offs helper q (measureMovImm64Words idx.toUInt64 + 1) jh 25 ∧
    CodeBufFixupsWf bh ∧ bh.bytes.size = 4 * jh ∧ CodeBufExtends (emitArm64FaultTableHelper bh ft ep) cb ∧
    BranchSite bh cb offs ft jh jt 18 ∧ Link cb offs ep jh 22 iCom 25 ∧
    EntryAt M (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)) (BitVec.ofNat 32 haltPc)
      (BitVec.ofNat 16 refund) (BitVec.ofNat 8 code.toUInt32.toNat) aux ∧
    (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)).toNat + 8 ≤ 2 ^ 64 ∧
    ((wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)).toNat + 8 ≤ ctx.toNat ∨
      ctx.toNat + 0x918 ≤ (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)).toNat)

/-- **A slot that traps ends at the C caller.** The guest halts with `vm'`; the host returns from the
    compiled function with that exit code, `r0..r10`, meter and `halt_pc` in the context, and with
    the fault kind the table holds. -/
theorem trap_halt {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {code : ExitCode} {vm' : VmState}
    {n q : Nat} {aux : BitVec 8} (Ep : Epilogue bCom cb iCom)
    (T : Arm64OpSimDiv.TrapStep base img ir sys st s code vm' n q) (S : StubAt base cb offs ctx s.mem q iCom vm'.pc n code aux)
    (hcode : code ≠ .syscallAbort) (hn : n < 65536) (hpc : vm'.pc < 2 ^ 32)
    (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ret fb s.mem) :
    stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧
      haltRel ctx sp ret code vm' t ∧
      (code ≠ .accessViolation → aux >>> 4 ≠ 0#8 → read_mem_bytes 4 (ctx + 0x104#64) t = (aux >>> 4).setWidth 32) := by
  obtain ⟨hg, k, t, hk, hb, hat, fr⟩ := T
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, E, hi, ap⟩ := S.stub
  have hm : t.mem = s.mem := fr.mem_eq_of_pure
  have ctx' : r (.GPR xCtx) t = ctx := (fr.gpr _ (by decide)).trans hc
  have fp' : r (.GPR 29#5) t = fb := (fr.gpr _ (by decide)).trans hf
  obtain ⟨k1, u, hk1, hau, hu, hx, hr, hmu⟩ := stub_jump ⟨hb.1, w1, p1, hat⟩ x1 L1
  have hrn : (BitVec.ofNat 16 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  obtain ⟨k2, v, hk2, hh, ff⟩ := fault_halt (vm := vm') Ep ⟨hu, w2, p2, hau⟩ x2 site L2 hcode hpc
    (by rw [hrn]
        exact ⟨hu, (hr _ (by decide)).trans hb.2.1, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (hb.2.2 j)⟩)
    ((hr _ (by decide)).trans ctx') ((hr _ (by decide)).trans fp') (by rw [hmu, hm]; exact C) hx
    (by rw [hmu, hm]; exact E) hi ap
  refine ⟨hg, _, v, (hk.trans hk1).trans hk2, hh, fun h1 h2 => ?_⟩
  unfold FaultFields at ff
  rw [ite_eq_right (by cases code <;> first | exact absurd rfl h1 | decide)] at ff
  exact ff h2

end

#trjitt_verify_axioms common_halt
#trjitt_verify_axioms entry_halt
#trjitt_verify_axioms run_adr
#trjitt_verify_axioms dispatch_head
#trjitt_verify_axioms fault_halt
#trjitt_verify_axioms abort_halt
#trjitt_verify_axioms stub_jump
#trjitt_verify_axioms trap_halt

end Trjitt.Backend.Arm64FaultPath
