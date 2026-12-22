import Trjitt.Backend.X64MemCallProofs
import Trjitt.Ir.PassBase

/-!
# XMM spill, window-cache and frame-mirror proofs for the x86-64 backend

The backend keeps window pointers (`XMM5`..`XMM12`) and 8-byte guest frame slots
(`XMM13`..`XMM15`) in vector registers, moved with SSE2 `MOVQ`
(`emitMovqXmmFromGpr` / `emitMovqGprFromXmm`). This file proves, against
`ZellicX86.Decode.decode` and `ZellicX86.step`, what those instructions do to the
machine state, and against `X64Xmm.plan` and the guest semantics, why the values
read back are the ones the emitter expects.
-/

namespace Trjitt.Backend.X64XmmProofs

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

/-! ## 1. The bytes `pushMovq` appends -/

/-- `MOVQ xmm, r64` (`66 REX.W 0F 6E /r`): the XMM index is ModRM.reg, the GPR is r/m. -/
def movqXmmFromGprBytes (x : Fin 16) (gpr : X64Reg) : List Byte :=
  [0x66#8, rexByte true (x.val ≥ 8) false (gpr.val ≥ 8), 0x0F#8, 0x6E#8, modrmByte 3 x.val gpr.val]

/-- `MOVQ r64, xmm` (`66 REX.W 0F 7E /r`): same operand placement, opposite direction. -/
def movqGprFromXmmBytes (gpr : X64Reg) (x : Fin 16) : List Byte :=
  [0x66#8, rexByte true (x.val ≥ 8) false (gpr.val ≥ 8), 0x0F#8, 0x7E#8, modrmByte 3 x.val gpr.val]

private theorem movq_rex_u8 : ∀ (x g : Fin 16),
    ((0x48 : UInt8) ||| ((UInt8.ofNat x.val &&& 8) >>> 1) ||| (UInt8.ofNat g.val >>> 3)) =
      byteToU8 (rexByte true (decide (x.val ≥ 8)) false (decide (g.val ≥ 8))) := by
  decide

private theorem movq_modrm_u8 : ∀ (x g : Fin 16),
    ((0xc0 : UInt8) ||| ((UInt8.ofNat x.val &&& 7) <<< 3) ||| (UInt8.ofNat g.val &&& 7)) =
      byteToU8 (modrmByte 3 x.val g.val) := by
  decide

private theorem u8_ofNat_toNat (x : UInt8) : UInt8.ofNat x.toNat = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

/-- The production encoder appends exactly `movqXmmFromGprBytes` for opcode `6E`. -/
theorem pushMovq_6e_bytes (buf : ByteArray) (xmm : UInt8) (gpr : X64Reg) (hx : xmm.toNat < 16) :
    pushMovq buf 0x6e xmm gpr =
      CodeBuf.pushBytes buf ((movqXmmFromGprBytes ⟨xmm.toNat, hx⟩ gpr).map byteToU8) := by
  have hrex := movq_rex_u8 ⟨xmm.toNat, hx⟩ gpr
  have hrm := movq_modrm_u8 ⟨xmm.toNat, hx⟩ gpr
  simp only [u8_ofNat_toNat] at hrex hrm
  have hg : gpr.val.toUInt8 = UInt8.ofNat gpr.val := rfl
  simp only [pushMovq, movqXmmFromGprBytes, List.map, CodeBuf.pushBytes, hg, hrex, hrm]
  rfl

/-- The production encoder appends exactly `movqGprFromXmmBytes` for opcode `7E`. -/
theorem pushMovq_7e_bytes (buf : ByteArray) (xmm : UInt8) (gpr : X64Reg) (hx : xmm.toNat < 16) :
    pushMovq buf 0x7e xmm gpr =
      CodeBuf.pushBytes buf ((movqGprFromXmmBytes gpr ⟨xmm.toNat, hx⟩).map byteToU8) := by
  have hrex := movq_rex_u8 ⟨xmm.toNat, hx⟩ gpr
  have hrm := movq_modrm_u8 ⟨xmm.toNat, hx⟩ gpr
  simp only [u8_ofNat_toNat] at hrex hrm
  have hg : gpr.val.toUInt8 = UInt8.ofNat gpr.val := rfl
  simp only [pushMovq, movqGprFromXmmBytes, List.map, CodeBuf.pushBytes, hg, hrex, hrm]
  rfl

theorem emitMovqXmmFromGpr_bytes (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg) (hx : xmm.toNat < 16) :
    (emitMovqXmmFromGpr b xmm gpr).bytes =
      CodeBuf.pushBytes b.bytes ((movqXmmFromGprBytes ⟨xmm.toNat, hx⟩ gpr).map byteToU8) :=
  pushMovq_6e_bytes b.bytes xmm gpr hx

theorem emitMovqGprFromXmm_bytes (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8) (hx : xmm.toNat < 16) :
    (emitMovqGprFromXmm b gpr xmm).bytes =
      CodeBuf.pushBytes b.bytes ((movqGprFromXmmBytes gpr ⟨xmm.toNat, hx⟩).map byteToU8) :=
  pushMovq_7e_bytes b.bytes xmm gpr hx

/-! ## 2. Decode -/

attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.sse

/-- `66 REX.W 0F 6E /r` decodes to legacy-SSE `MOVQ xmm, r64`. -/
theorem decode_movqXmmFromGpr (feat : Features) (fetch : Nat → Option Byte)
    (x : Fin 16) (gpr : X64Reg)
    (hf : FetchMatches fetch (movqXmmFromGprBytes x gpr)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .movq, 64, [.xmm x.val, .reg ⟨64, gpr.val, false⟩], 5, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movqXmmFromGprBytes])
  have hb1 := hf 1 (by simp [movqXmmFromGprBytes])
  have hb2 := hf 2 (by simp [movqXmmFromGprBytes])
  have hb3 := hf 3 (by simp [movqXmmFromGprBytes])
  have hb4 := hf 4 (by simp [movqXmmFromGprBytes])
  simp only [movqXmmFromGprBytes, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
  have hp := prefixes_66_rex_opc fetch _ _ hb0 hb1 hb2 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- `66 REX.W 0F 7E /r` decodes to legacy-SSE `MOVQ r64, xmm`. -/
theorem decode_movqGprFromXmm (feat : Features) (fetch : Nat → Option Byte)
    (gpr : X64Reg) (x : Fin 16)
    (hf : FetchMatches fetch (movqGprFromXmmBytes gpr x)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .movq, 64, [.reg ⟨64, gpr.val, false⟩, .xmm x.val], 5, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movqGprFromXmmBytes])
  have hb1 := hf 1 (by simp [movqGprFromXmmBytes])
  have hb2 := hf 2 (by simp [movqGprFromXmmBytes])
  have hb3 := hf 3 (by simp [movqGprFromXmmBytes])
  have hb4 := hf 4 (by simp [movqGprFromXmmBytes])
  simp only [movqGprFromXmmBytes, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
  have hp := prefixes_66_rex_opc fetch _ _ hb0 hb1 hb2 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

#trjitt_verify_axioms pushMovq_6e_bytes
#trjitt_verify_axioms pushMovq_7e_bytes
#trjitt_verify_axioms decode_movqXmmFromGpr
#trjitt_verify_axioms decode_movqGprFromXmm

/-! ## 3. Step -/

attribute [local trjitt_x86_simp] ZellicX86.execSse ZellicX86.Sem.movq ZellicX86.moveBits
  ZellicX86.Prog.readZmm ZellicX86.Prog.writeZmm

/-- The low quadword of `XMMx` (bits 63..0 of `ZMMx`). -/
def xmmLo (s : State) (x : Fin 16) : BitVec 64 := (s.cpu.vec.zmm (xmmOf x.val)).setWidth 64

/-- The state after `MOVQ xmm, r64`: bits 63..0 of `ZMMx` are the GPR, bits 127..64 are zero,
    bits 511..128 keep their value (a legacy-SSE write), `rip` is past the 5 bytes, and `RF` is
    cleared as at the start of every instruction. Nothing else changes. -/
def afterMovqXmmFromGpr (s : State) (x : Fin 16) (gpr : X64Reg) : State :=
  s.modCpu fun c => { c with
    rip := c.rip.add 5
    rflags := { c.rflags with rf := false }
    vec := { c.vec with
      zmm := withZmm c.vec.zmm (xmmOf x.val)
        ((c.vec.zmm (xmmOf x.val)).extractLsb' 128 384 ++ (c.gpr.get gpr).setWidth 128) } }

/-- The state after `MOVQ r64, xmm`: the GPR is the low quadword of `XMMx`. Vector state,
    memory and every other GPR are unchanged. -/
def afterMovqGprFromXmm (s : State) (gpr : X64Reg) (x : Fin 16) : State :=
  s.modCpu fun c => { c with
    rip := c.rip.add 5
    rflags := { c.rflags with rf := false }
    gpr := c.gpr.set gpr ((c.vec.zmm (xmmOf x.val)).setWidth 64) }

/-- One `ZellicX86.step` of `MOVQ xmm, r64`. -/
theorem step_movqXmmFromGpr (prof : Profile) (s : State) (x : Fin 16) (gpr : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movqXmmFromGprBytes x gpr)) :
    ExecSteps prof 1 s (fun s' => s' = afterMovqXmmFromGpr s x gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movqXmmFromGpr prof.feat f x gpr) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ?_⟩
  simp [afterMovqXmmFromGpr, State.modCpu]

/-- One `ZellicX86.step` of `MOVQ r64, xmm`. -/
theorem step_movqGprFromXmm (prof : Profile) (s : State) (gpr : X64Reg) (x : Fin 16)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movqGprFromXmmBytes gpr x)) :
    ExecSteps prof 1 s (fun s' => s' = afterMovqGprFromXmm s gpr x) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movqGprFromXmm prof.feat f gpr x) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ?_⟩
  simp [afterMovqGprFromXmm, State.modCpu]

#trjitt_verify_axioms step_movqXmmFromGpr
#trjitt_verify_axioms step_movqGprFromXmm

/-! ## 4. General-purpose instructions leave vector state alone

Every `StateAt` step theorem carries `vec_eq`, and every `X64Frame` without `vecBit` in its
footprint carries `vec`: the XMM registers survive any general-purpose instruction or host
spec stated in those terms. -/

/-- `MOVQ xmm, r64` in the frame calculus: its footprint is the vector registers and `RF`. -/
theorem x64Frame_afterMovqXmmFromGpr (feat : Features) (zones : ZoneMap) (s : State) (x : Fin 16)
    (gpr : X64Reg) (htf : s.cpu.rflags.tf = false) :
    X64Frame feat zones (vecBit ||| flagsBit) 0 s (afterMovqXmmFromGpr s x gpr) :=
  X64Frame.of_proc_eq_vec htf rfl rfl
    (fun h0 => absurd (u32_and_or_eq_zero_left h0) (by decide)) rfl rfl (fun _ _ => rfl)
    (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))

private theorem regBit_flags_clear_ne : ∀ g r : X64Reg,
    (((regBit g.val ||| flagsBit) &&& regBit r.val) == 0) = true → g ≠ r := by decide

/-- `MOVQ r64, xmm` in the frame calculus: its footprint is the destination register and `RF`;
    the vector registers are kept. -/
theorem x64Frame_afterMovqGprFromXmm (feat : Features) (zones : ZoneMap) (s : State)
    (gpr : X64Reg) (x : Fin 16) (htf : s.cpu.rflags.tf = false) :
    X64Frame feat zones (regBit gpr.val ||| flagsBit) 0 s (afterMovqGprFromXmm s gpr x) :=
  X64Frame.of_proc_eq htf rfl rfl rfl rfl rfl
    (fun r h0 => gprs_get_set_ne s.cpu.gpr (regBit_flags_clear_ne gpr r h0) _)
    (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))

#trjitt_verify_axioms x64Frame_afterMovqXmmFromGpr
#trjitt_verify_axioms x64Frame_afterMovqGprFromXmm

/-! ## 5. Reading back what was saved -/

/-- The XMM register a planner slot byte names. -/
def xreg (x : UInt8) : Fin 16 := ⟨x.toNat % 16, Nat.mod_lt _ (by decide)⟩

theorem xreg_of_lt {x : UInt8} (hx : x.toNat < 16) : (⟨x.toNat, hx⟩ : Fin 16) = xreg x :=
  Fin.ext (Nat.mod_eq_of_lt hx).symm

theorem xmmOf_injective : ∀ {x y : Fin 16}, xmmOf x.val = xmmOf y.val → x = y := by decide

theorem xmmLo_afterMovqXmmFromGpr_self (s : State) (x : Fin 16) (g : X64Reg) :
    xmmLo (afterMovqXmmFromGpr s x g) x = s.cpu.gpr.get g := by
  simp only [xmmLo, afterMovqXmmFromGpr, State.modCpu, withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  have h1 : i < 128 := by omega
  simp [hi, h1]

/-- Bits 127..64 of the destination are zero after `MOVQ xmm, r64`. -/
theorem xmmHi_afterMovqXmmFromGpr (s : State) (x : Fin 16) (g : X64Reg) :
    ((afterMovqXmmFromGpr s x g).cpu.vec.zmm (xmmOf x.val)).extractLsb' 64 64 = 0#64 := by
  simp only [afterMovqXmmFromGpr, State.modCpu, withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  have h1 : 64 + i < 128 := by omega
  simp [hi, h1]

/-- Bits 511..128 of the destination keep their value (legacy-SSE write). -/
theorem zmmUpper_afterMovqXmmFromGpr (s : State) (x : Fin 16) (g : X64Reg) :
    ((afterMovqXmmFromGpr s x g).cpu.vec.zmm (xmmOf x.val)).extractLsb' 128 384 =
      (s.cpu.vec.zmm (xmmOf x.val)).extractLsb' 128 384 := by
  simp only [afterMovqXmmFromGpr, State.modCpu, withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h2 : ¬ (128 + i < 128) := by omega
  simp [hi, h2]

theorem zmm_afterMovqXmmFromGpr_ne (s : State) (x : Fin 16) (g : X64Reg) {n : Fin 32}
    (hn : n ≠ xmmOf x.val) :
    (afterMovqXmmFromGpr s x g).cpu.vec.zmm n = s.cpu.vec.zmm n := by
  simp [afterMovqXmmFromGpr, State.modCpu, withZmm, hn]

theorem xmmLo_afterMovqXmmFromGpr_ne (s : State) {x y : Fin 16} (hne : y ≠ x) (g : X64Reg) :
    xmmLo (afterMovqXmmFromGpr s x g) y = xmmLo s y := by
  unfold xmmLo
  rw [zmm_afterMovqXmmFromGpr_ne s x g (fun h => hne (xmmOf_injective h))]

@[simp] theorem afterMovqXmmFromGpr_gpr (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.gpr = s.cpu.gpr := rfl
@[simp] theorem afterMovqXmmFromGpr_proc (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).proc = s.proc := rfl
@[simp] theorem afterMovqXmmFromGpr_pkru (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.pkru = s.cpu.pkru := rfl
@[simp] theorem afterMovqXmmFromGpr_rip (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.rip = s.cpu.rip.add 5 := rfl
@[simp] theorem afterMovqXmmFromGpr_rflags (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.rflags = { s.cpu.rflags with rf := false } := rfl
@[simp] theorem afterMovqXmmFromGpr_k (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.vec.k = s.cpu.vec.k := rfl
@[simp] theorem afterMovqXmmFromGpr_mxcsr (s : State) (x : Fin 16) (g : X64Reg) :
    (afterMovqXmmFromGpr s x g).cpu.vec.mxcsr = s.cpu.vec.mxcsr := rfl

@[simp] theorem afterMovqGprFromXmm_gpr (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).cpu.gpr = s.cpu.gpr.set g (xmmLo s x) := rfl
@[simp] theorem afterMovqGprFromXmm_vec (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).cpu.vec = s.cpu.vec := rfl
@[simp] theorem afterMovqGprFromXmm_proc (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).proc = s.proc := rfl
@[simp] theorem afterMovqGprFromXmm_pkru (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).cpu.pkru = s.cpu.pkru := rfl
@[simp] theorem afterMovqGprFromXmm_rip (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).cpu.rip = s.cpu.rip.add 5 := rfl
@[simp] theorem afterMovqGprFromXmm_rflags (s : State) (g : X64Reg) (x : Fin 16) :
    (afterMovqGprFromXmm s g x).cpu.rflags = { s.cpu.rflags with rf := false } := rfl

theorem xmmLo_afterMovqGprFromXmm (s : State) (g : X64Reg) (x y : Fin 16) :
    xmmLo (afterMovqGprFromXmm s g x) y = xmmLo s y := rfl

/-- **Round trip.** `MOVQ xmm, r; <middle>; MOVQ r', xmm` leaves `r'` holding the value `r` had,
    for any `n`-step middle that ends with the reload at `rip` and the low quadword of that XMM
    register unchanged. -/
theorem movq_roundtrip (prof : Profile) (s : State) (x : Fin 16) (gpr gpr' : X64Reg) (n : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hsave : BytesAt prof.feat s s.cpu.rip (movqXmmFromGprBytes x gpr))
    (hmid : ExecSteps prof n (afterMovqXmmFromGpr s x gpr) (fun s2 =>
      s2.cpu.rflags.tf = false ∧
      xmmLo s2 x = xmmLo (afterMovqXmmFromGpr s x gpr) x ∧
      BytesAt prof.feat s2 s2.cpu.rip (movqGprFromXmmBytes gpr' x))) :
    ExecSteps prof (1 + n + 1) s (fun s3 => s3.cpu.gpr.get gpr' = s.cpu.gpr.get gpr) := by
  have h12 : ExecSteps prof (1 + n) s (fun s2 =>
      s2.cpu.rflags.tf = false ∧ xmmLo s2 x = s.cpu.gpr.get gpr ∧
      BytesAt prof.feat s2 s2.cpu.rip (movqGprFromXmmBytes gpr' x)) :=
    ExecSteps.trans (step_movqXmmFromGpr prof s x gpr htf hsave) (fun s1 h1 => by
      subst h1
      exact hmid.mono fun s2 ⟨a, b, c⟩ => ⟨a, by rw [b, xmmLo_afterMovqXmmFromGpr_self], c⟩)
  refine ExecSteps.trans h12 ?_
  rintro s2 ⟨htf2, hx2, hb2⟩
  refine (step_movqGprFromXmm prof s2 gpr' x htf2 hb2).mono ?_
  rintro s3 rfl
  rw [afterMovqGprFromXmm_gpr, gprs_get_set_self, hx2]

#trjitt_verify_axioms xmmLo_afterMovqXmmFromGpr_self
#trjitt_verify_axioms xmmHi_afterMovqXmmFromGpr
#trjitt_verify_axioms zmmUpper_afterMovqXmmFromGpr
#trjitt_verify_axioms movq_roundtrip

/-- The round trip across a middle made of steps that each keep vector state: the hypothesis
    `hmid` of `movq_roundtrip` in the form `StateAt.vec_eq` and `X64Frame.vec` produce. -/
theorem movq_roundtrip_of_vecKept (prof : Profile) (s : State) (x : Fin 16) (gpr gpr' : X64Reg)
    (n : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hsave : BytesAt prof.feat s s.cpu.rip (movqXmmFromGprBytes x gpr))
    (hmid : ExecSteps prof n (afterMovqXmmFromGpr s x gpr) (fun s2 =>
      s2.cpu.rflags.tf = false ∧
      s2.cpu.vec = (afterMovqXmmFromGpr s x gpr).cpu.vec ∧
      BytesAt prof.feat s2 s2.cpu.rip (movqGprFromXmmBytes gpr' x))) :
    ExecSteps prof (1 + n + 1) s (fun s3 => s3.cpu.gpr.get gpr' = s.cpu.gpr.get gpr) :=
  movq_roundtrip prof s x gpr gpr' n htf hsave
    (hmid.mono fun s2 ⟨h1, h2, h3⟩ => ⟨h1, by unfold xmmLo; rw [h2], h3⟩)

#trjitt_verify_axioms movq_roundtrip_of_vecKept

/-! ## 6. Straight-line code sequences -/

/-- What every instruction in an XMM helper sequence preserves, and where it leaves `rip`. -/
structure CodeCont (len : Nat) (s s' : State) : Prop where
  proc : s'.proc = s.proc
  pkru : s'.cpu.pkru = s.cpu.pkru
  tf   : s'.cpu.rflags.tf = false
  rip  : s'.cpu.rip = s.cpu.rip.add len

/-- `bs` at `rip` runs for `n` steps from any state satisfying `Pre`, ends just past `bs` with
    memory unchanged, and relates start and end state by `R`. -/
def RunsTo (prof : Profile) (bs : List Byte) (n : Nat) (Pre : State → Prop)
    (R : State → State → Prop) : Prop :=
  ∀ s, s.cpu.rflags.tf = false → Pre s → BytesAt prof.feat s s.cpu.rip bs →
    ExecSteps prof n s (fun s' => CodeCont bs.length s s' ∧ R s s')

theorem RunsTo.nil (prof : Profile) (Pre : State → Prop) :
    RunsTo prof [] 0 Pre (fun s s' => s' = s) :=
  fun _ htf _ _ => ExecSteps.zero ⟨⟨rfl, rfl, htf, (addr_add_zero _).symm⟩, rfl⟩

theorem RunsTo.mono {prof : Profile} {bs : List Byte} {n : Nat} {Pre Pre' : State → Prop}
    {R R' : State → State → Prop} (h : RunsTo prof bs n Pre R)
    (hpre : ∀ s, Pre' s → Pre s)
    (hR : ∀ s s', Pre' s → CodeCont bs.length s s' → R s s' → R' s s') :
    RunsTo prof bs n Pre' R' :=
  fun s htf hp hb => (h s htf (hpre s hp) hb).mono fun s' ⟨hc, hr⟩ => ⟨hc, hR s s' hp hc hr⟩

theorem RunsTo.seq {prof : Profile} {bs1 bs2 : List Byte} {n1 n2 : Nat}
    {P1 P2 : State → Prop} {R1 R2 : State → State → Prop}
    (h1 : RunsTo prof bs1 n1 P1 R1) (h2 : RunsTo prof bs2 n2 P2 R2)
    (hlink : ∀ s s', P1 s → CodeCont bs1.length s s' → R1 s s' → P2 s') :
    RunsTo prof (bs1 ++ bs2) (n1 + n2) P1 (fun s s'' => ∃ s', R1 s s' ∧ R2 s' s'') := by
  intro s htf hp hb
  refine ExecSteps.trans (h1 s htf hp hb.append_left) ?_
  rintro s1 ⟨hc1, hr1⟩
  have hb2 : BytesAt prof.feat s1 s1.cpu.rip bs2 := by
    rw [hc1.rip]
    exact (hb.append_right).of_same_mem_pkru (by rw [hc1.proc]) hc1.pkru
  refine (h2 s1 hc1.tf (hlink s s1 hp hc1 hr1) hb2).mono ?_
  rintro s2 ⟨hc2, hr2⟩
  refine ⟨⟨hc2.proc.trans hc1.proc, hc2.pkru.trans hc1.pkru, hc2.tf, ?_⟩, s1, hr1, hr2⟩
  rw [hc2.rip, hc1.rip, addr_add_add, List.length_append]

/-- An instruction emitted only when `c` holds. -/
theorem RunsTo.opt {prof : Profile} {bs : List Byte} {n : Nat} {Pre : State → Prop}
    {R : State → State → Prop} (c : Bool) (h : RunsTo prof bs n Pre R) :
    RunsTo prof (if c then bs else []) (if c then n else 0) Pre
      (fun s s' => if c then R s s' else s' = s) := by
  cases c
  · exact RunsTo.nil prof Pre
  · exact h

/-- From a `RunsTo` fact about a byte list to the code an emitter appended to a loaded image. -/
theorem RunsTo.emitted {prof : Profile} {bs : List Byte} {n : Nat} {Pre : State → Prop}
    {R : State → State → Prop} (hr : RunsTo prof bs n Pre R)
    {b b' : CodeBuf} {buf : ByteArray} {off : Nat} {base : Addr} {s : State}
    (hbytes : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8))
    (hem : EmittedAt b b' buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) (hpre : Pre s) :
    ExecSteps prof n s (fun s' =>
      R s s' ∧
      s'.cpu.rip = base.add (off + (b'.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) := by
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload hbytes
  refine (hr s htf hpre (by rw [hrip]; exact hb)).mono ?_
  rintro s' ⟨hc, hR⟩
  exact ⟨hR, by rw [hc.rip, hrip, addr_add_add, hsz],
    loadedX64_of_same_mem_pkru hload (by rw [hc.proc]) hc.pkru, hc.tf, hc.proc, hc.pkru⟩

theorem runsTo_movqXmmFromGpr (prof : Profile) (x : Fin 16) (gpr : X64Reg) (Pre : State → Prop) :
    RunsTo prof (movqXmmFromGprBytes x gpr) 1 Pre (fun s s' => s' = afterMovqXmmFromGpr s x gpr) := by
  intro s htf _ hb
  refine (step_movqXmmFromGpr prof s x gpr htf hb).mono ?_
  rintro s' rfl
  exact ⟨⟨rfl, rfl, htf, rfl⟩, rfl⟩

theorem runsTo_movqGprFromXmm (prof : Profile) (gpr : X64Reg) (x : Fin 16) (Pre : State → Prop) :
    RunsTo prof (movqGprFromXmmBytes gpr x) 1 Pre (fun s s' => s' = afterMovqGprFromXmm s gpr x) := by
  intro s htf _ hb
  refine (step_movqGprFromXmm prof s gpr x htf hb).mono ?_
  rintro s' rfl
  exact ⟨⟨rfl, rfl, htf, rfl⟩, rfl⟩

/-- The round trip with nothing in between, as one `RunsTo` fact: `movq xmm, r; movq r', xmm`
    copies `r` to `r'` through the XMM register. -/
theorem runsTo_movq_roundtrip (prof : Profile) (x : Fin 16) (gpr gpr' : X64Reg) :
    RunsTo prof (movqXmmFromGprBytes x gpr ++ movqGprFromXmmBytes gpr' x) (1 + 1) (fun _ => True)
      (fun s s' => s'.cpu.gpr = s.cpu.gpr.set gpr' (s.cpu.gpr.get gpr) ∧
        xmmLo s' x = s.cpu.gpr.get gpr) := by
  refine ((runsTo_movqXmmFromGpr prof x gpr (fun _ => True)).seq
    (runsTo_movqGprFromXmm prof gpr' x (fun _ => True)) (fun _ _ _ _ _ => trivial)).mono
    (fun _ h => h) ?_
  rintro s s' - - ⟨s1, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [afterMovqGprFromXmm_gpr, xmmLo_afterMovqXmmFromGpr_self, afterMovqXmmFromGpr_gpr]
  · rw [xmmLo_afterMovqGprFromXmm, xmmLo_afterMovqXmmFromGpr_self]

#trjitt_verify_axioms runsTo_movq_roundtrip

/-! ## 7. `saveWindows` -/

/-- The bytes `saveWindows` appends: one `MOVQ` per producer slot the planner committed. -/
def saveWindowsBytes (h : X64Xmm.Hint) : List Byte :=
  (if h.save0 != 0 then movqXmmFromGprBytes (xreg h.save0) x64Win0 else []) ++
  (if h.save1 != 0 then movqXmmFromGprBytes (xreg h.save1) x64Win1 else [])

theorem saveWindows_bytes (st : EmitState) (h : X64Xmm.Hint)
    (h0 : h.save0.toNat < 16) (h1 : h.save1.toNat < 16) :
    (saveWindows st h).cb.bytes =
      CodeBuf.pushBytes st.cb.bytes ((saveWindowsBytes h).map byteToU8) := by
  obtain ⟨tasks, cb⟩ := st
  unfold saveWindows saveWindowsBytes EmitState.withCb
  by_cases c0 : h.save0 = 0 <;> by_cases c1 : h.save1 = 0 <;>
    simp [c0, c1, emitMovqXmmFromGpr_bytes _ _ _ h0, emitMovqXmmFromGpr_bytes _ _ _ h1,
      xreg_of_lt, CodeBuf.pushBytes, ← CodeBuf.pushBytes_append]

/-- The machine state after the code `saveWindows` emits. -/
def afterSaveWindows (h : X64Xmm.Hint) (s : State) : State :=
  let s1 := if h.save0 != 0 then afterMovqXmmFromGpr s (xreg h.save0) x64Win0 else s
  if h.save1 != 0 then afterMovqXmmFromGpr s1 (xreg h.save1) x64Win1 else s1

/-- Number of instructions `saveWindows` emits. -/
def saveWindowsSteps (h : X64Xmm.Hint) : Nat :=
  (if h.save0 != 0 then 1 else 0) + (if h.save1 != 0 then 1 else 0)

theorem runsTo_saveWindows (prof : Profile) (h : X64Xmm.Hint) :
    RunsTo prof (saveWindowsBytes h) (saveWindowsSteps h) (fun _ => True)
      (fun s s' => s' = afterSaveWindows h s) := by
  refine ((RunsTo.opt (h.save0 != 0) (runsTo_movqXmmFromGpr prof (xreg h.save0) x64Win0 _)).seq
    (RunsTo.opt (h.save1 != 0) (runsTo_movqXmmFromGpr prof (xreg h.save1) x64Win1 (fun _ => True)))
    (fun _ _ _ _ _ => trivial)).mono (fun _ h => h) ?_
  rintro s s' - - ⟨s1, h1, h2⟩
  unfold afterSaveWindows
  by_cases c0 : (h.save0 != 0) = true <;> by_cases c1 : (h.save1 != 0) = true <;>
    simp only [c0, c1, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;> rw [h2, h1]

/-- **`saveWindows` as emitted.** The code runs `saveWindowsSteps h` instructions and leaves
    exactly `afterSaveWindows h s`: the committed XMM slots hold `rdx` / `rcx`, nothing else
    moves except `rip` and `RF`. -/
theorem x64_saveWindows_sound (prof : Profile) (base : Addr) (st : EmitState) (h : X64Xmm.Hint)
    (buf : ByteArray) (off : Nat) (s : State)
    (h0 : h.save0.toNat < 16) (h1 : h.save1.toNat < 16)
    (hem : EmittedAt st.cb (saveWindows st h).cb buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) :
    ExecSteps prof (saveWindowsSteps h) s (fun s' =>
      s' = afterSaveWindows h s ∧
      s'.cpu.rip = base.add (off + ((saveWindows st h).cb.bytes.size - st.cb.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) :=
  (runsTo_saveWindows prof h).emitted (saveWindows_bytes st h h0 h1) hem hload hrip htf trivial

/-- What a later consumer relies on: each committed slot holds the window pointer that was in
    its host register, provided the two slots are different registers. -/
theorem afterSaveWindows_spec (h : X64Xmm.Hint) (s : State)
    (hne : h.save0 ≠ 0 → h.save1 ≠ 0 → xreg h.save0 ≠ xreg h.save1) :
    (h.save0 ≠ 0 → xmmLo (afterSaveWindows h s) (xreg h.save0) = s.cpu.gpr.get x64Win0) ∧
    (h.save1 ≠ 0 → xmmLo (afterSaveWindows h s) (xreg h.save1) = s.cpu.gpr.get x64Win1) ∧
    (afterSaveWindows h s).cpu.gpr = s.cpu.gpr ∧
    (∀ y : Fin 16, (h.save0 ≠ 0 → y ≠ xreg h.save0) → (h.save1 ≠ 0 → y ≠ xreg h.save1) →
      xmmLo (afterSaveWindows h s) y = xmmLo s y) := by
  unfold afterSaveWindows
  by_cases c0 : h.save0 = 0 <;> by_cases c1 : h.save1 = 0 <;>
    simp only [c0, c1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, false_implies, true_implies, bne_iff_ne, true_and, and_true,
      afterMovqXmmFromGpr_gpr, xmmLo_afterMovqXmmFromGpr_self, implies_true]
  · intro y hy; exact xmmLo_afterMovqXmmFromGpr_ne s hy _
  · intro y hy; exact xmmLo_afterMovqXmmFromGpr_ne s hy _
  · have hne' := hne c0 c1
    refine ⟨?_, ?_⟩
    · rw [xmmLo_afterMovqXmmFromGpr_ne _ hne', xmmLo_afterMovqXmmFromGpr_self]
    · intro y hy0 hy1
      rw [xmmLo_afterMovqXmmFromGpr_ne _ hy1, xmmLo_afterMovqXmmFromGpr_ne _ hy0]

#trjitt_verify_axioms RunsTo.seq
#trjitt_verify_axioms RunsTo.emitted
#trjitt_verify_axioms x64_saveWindows_sound
#trjitt_verify_axioms afterSaveWindows_spec

/-! ## 8. `clearWindows` -/

/-- Whether `clearWindows mask` zeroes XMM slot `i`. -/
def clearSlot (mask : UInt16) (i : Nat) : Bool := mask &&& (1 <<< i.toUInt16) != 0

def clearOneBytes (mask : UInt16) (i : Nat) : List Byte :=
  if clearSlot mask i then movqXmmFromGprBytes (xreg i.toUInt8) rax else []

/-- The bytes `clearWindows` appends: `xor eax, eax`, then `movq xmm_i, rax` for each set bit
    `i` of `mask` in `7..12`. -/
def clearWindowsBytes (mask : UInt16) : List Byte :=
  if mask == 0 then [] else
    alu32rr .xor rax rax ++ ([7, 8, 9, 10, 11, 12] : List Nat).flatMap (clearOneBytes mask)

theorem clearWindows_cb (st : EmitState) (mask : UInt16) :
    (clearWindows st mask).cb = if mask == 0 then st.cb else
      ([7, 8, 9, 10, 11, 12] : List Nat).foldl
        (fun b i => if clearSlot mask i then emitMovqXmmFromGpr b i.toUInt8 rax else b)
        (emitAlu32rr st.cb .xor rax rax) := by
  obtain ⟨tasks, cb⟩ := st
  unfold clearWindows
  by_cases hm : (mask == 0) = true
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, EmitState.withCb]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hbody : (fun (i : Nat) (r : CodeBuf) =>
        (if (mask &&& 1 <<< i.toUInt16 != 0) = true then
          pure (ForInStep.yield (emitMovqXmmFromGpr r i.toUInt8 rax))
         else pure (ForInStep.yield r) : Id (ForInStep CodeBuf))) =
        fun i r => pure (ForInStep.yield
          (if clearSlot mask i then emitMovqXmmFromGpr r i.toUInt8 rax else r)) := by
      funext i r
      unfold clearSlot
      split <;> rfl
    rw [hbody, List.forIn_pure_yield_eq_foldl]
    rfl

private theorem clearFold_bytes (mask : UInt16) (l : List Nat) (hl : ∀ i ∈ l, i < 16) (b : CodeBuf) :
    (l.foldl (fun b i => if clearSlot mask i then emitMovqXmmFromGpr b i.toUInt8 rax else b) b).bytes =
      CodeBuf.pushBytes b.bytes ((l.flatMap (clearOneBytes mask)).map byteToU8) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    have hi : i < 16 := hl i (by simp)
    have hi8 : i.toUInt8.toNat < 16 := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
    rw [List.foldl_cons, ih (fun j hj => hl j (by simp [hj])), List.flatMap_cons, List.map_append,
      CodeBuf.pushBytes_append]
    congr 1
    unfold clearOneBytes
    by_cases hc : clearSlot mask i = true
    · simp only [hc, ↓reduceIte]
      rw [emitMovqXmmFromGpr_bytes _ _ _ hi8, xreg_of_lt]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem clearWindows_bytes (st : EmitState) (mask : UInt16) :
    (clearWindows st mask).cb.bytes =
      CodeBuf.pushBytes st.cb.bytes ((clearWindowsBytes mask).map byteToU8) := by
  rw [clearWindows_cb]
  unfold clearWindowsBytes
  by_cases hm : (mask == 0) = true
  · simp only [hm, ↓reduceIte]; rfl
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    rw [clearFold_bytes mask _ (by decide), emitAlu32rr_bytes, List.map_append,
      CodeBuf.pushBytes_append]

/-- `xor r32, r32` on one register: the register is zero, vector state and memory are kept. -/
theorem runsTo_xor32_self (prof : Profile) (r : X64Reg) (Pre : State → Prop) :
    RunsTo prof (alu32rr .xor r r) 1 Pre
      (fun s s' => s'.cpu.gpr = s.cpu.gpr.set r 0#64 ∧ s'.cpu.vec = s.cpu.vec) := by
  intro s htf _ hb
  refine (step_alu32rr prof s .xor (by decide) r r htf hb).mono fun s' hst => ?_
  refine ⟨⟨hst.proc_eq, hst.pkru_eq, hst.tf_false, hst.rip_eq⟩, ?_, hst.vec_eq⟩
  rw [hst.gprs_eq]
  simp [evalX64Alu]

/-- The state after the `movq` for slot `i`, if `mask` selects it. -/
def clearOneState (mask : UInt16) (s : State) (i : Nat) : State :=
  if clearSlot mask i then afterMovqXmmFromGpr s (xreg i.toUInt8) rax else s

theorem runsTo_clearFold (prof : Profile) (mask : UInt16) (l : List Nat) :
    RunsTo prof (l.flatMap (clearOneBytes mask)) ((l.filter (clearSlot mask)).length) (fun _ => True)
      (fun s s' => s' = l.foldl (clearOneState mask) s) := by
  induction l with
  | nil => exact RunsTo.nil prof _
  | cons i l ih =>
    have h1 : RunsTo prof (clearOneBytes mask i) (if clearSlot mask i then 1 else 0) (fun _ => True)
        (fun s s' => s' = clearOneState mask s i) := by
      unfold clearOneBytes clearOneState
      refine (RunsTo.opt (clearSlot mask i)
        (runsTo_movqXmmFromGpr prof (xreg i.toUInt8) rax (fun _ => True))).mono (fun _ h => h) ?_
      intro s s' _ _ h
      by_cases hc : clearSlot mask i = true
      · simpa only [hc, ↓reduceIte] using h
      · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h
    have h2 := (h1.seq ih (fun _ _ _ _ _ => trivial)).mono (R' := fun s s' =>
      s' = (i :: l).foldl (clearOneState mask) s) (fun _ h => h)
      (by rintro s s' - - ⟨s1, rfl, rfl⟩; rfl)
    have hlen : (if clearSlot mask i then 1 else 0) + (l.filter (clearSlot mask)).length =
        ((i :: l).filter (clearSlot mask)).length := by
      by_cases hc : clearSlot mask i = true <;> simp [hc]; omega
    rw [List.flatMap_cons, ← hlen]
    exact h2

theorem clearFold_gpr (mask : UInt16) (l : List Nat) (s : State) :
    (l.foldl (clearOneState mask) s).cpu.gpr = s.cpu.gpr := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    unfold clearOneState
    split <;> rfl

theorem clearFold_xmm_other (mask : UInt16) (l : List Nat) (s : State) (y : Fin 16)
    (hy : ∀ i ∈ l, clearSlot mask i = true → y ≠ xreg i.toUInt8) :
    xmmLo (l.foldl (clearOneState mask) s) y = xmmLo s y := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hy j (by simp [hj]))]
    unfold clearOneState
    by_cases hc : clearSlot mask i = true
    · simp only [hc, ↓reduceIte]
      exact xmmLo_afterMovqXmmFromGpr_ne s (hy i (by simp) hc) rax
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem clearFold_xmm_hit (mask : UInt16) (l : List Nat) (s : State) (y : Fin 16)
    (hy : ∃ i ∈ l, clearSlot mask i = true ∧ y = xreg i.toUInt8) :
    xmmLo (l.foldl (clearOneState mask) s) y = s.cpu.gpr.get rax := by
  induction l generalizing s with
  | nil => obtain ⟨i, hi, _⟩ := hy; cases hi
  | cons i l ih =>
    rw [List.foldl_cons]
    by_cases hlater : ∃ j ∈ l, clearSlot mask j = true ∧ y = xreg j.toUInt8
    · rw [ih _ hlater]
      unfold clearOneState
      split <;> rfl
    · obtain ⟨j, hj, hcj, hyj⟩ := hy
      have hji : j = i := by
        rcases List.mem_cons.mp hj with h | h
        · exact h
        · exact absurd ⟨j, h, hcj, hyj⟩ hlater
      subst hji
      rw [clearFold_xmm_other mask l _ y (fun k hk hck hyk => hlater ⟨k, hk, hck, hyk⟩)]
      unfold clearOneState
      simp only [hcj, ↓reduceIte]
      rw [hyj, xmmLo_afterMovqXmmFromGpr_self]

/-- Number of instructions `clearWindows mask` emits. -/
def clearWindowsSteps (mask : UInt16) : Nat :=
  if mask == 0 then 0 else
    1 + (([7, 8, 9, 10, 11, 12] : List Nat).filter (clearSlot mask)).length

/-- What the code of `clearWindows mask` establishes: every selected slot in `7..12` reads as
    zero, every XMM register that is not selected keeps its low quadword, and only `rax`
    among the general registers may change. -/
structure ClearPost (mask : UInt16) (s s' : State) : Prop where
  zeroed : ∀ i, 7 ≤ i → i ≤ 12 → clearSlot mask i = true → xmmLo s' (xreg i.toUInt8) = 0#64
  kept   : ∀ y : Fin 16, (∀ i, 7 ≤ i → i ≤ 12 → clearSlot mask i = true → y ≠ xreg i.toUInt8) →
             xmmLo s' y = xmmLo s y
  gpr    : ∀ r : X64Reg, r ≠ rax → s'.cpu.gpr.get r = s.cpu.gpr.get r

private theorem mem_slots_iff (i : Nat) : i ∈ ([7, 8, 9, 10, 11, 12] : List Nat) ↔ 7 ≤ i ∧ i ≤ 12 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem runsTo_clearWindows (prof : Profile) (mask : UInt16) :
    RunsTo prof (clearWindowsBytes mask) (clearWindowsSteps mask) (fun _ => True)
      (ClearPost mask) := by
  unfold clearWindowsBytes clearWindowsSteps
  by_cases hm : (mask == 0) = true
  · simp only [hm, ↓reduceIte]
    refine (RunsTo.nil prof _).mono (fun _ h => h) ?_
    rintro s s' - - rfl
    have hz : mask = 0 := by simpa using hm
    refine ⟨fun i _ _ hc => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp [clearSlot, hz] at hc
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine ((runsTo_xor32_self prof rax (fun _ => True)).seq
      (runsTo_clearFold prof mask [7, 8, 9, 10, 11, 12]) (fun _ _ _ _ _ => trivial)).mono
      (fun _ h => h) ?_
    rintro s s' - - ⟨s0, ⟨hg0, hv0⟩, rfl⟩
    have hx0 : ∀ y, xmmLo s0 y = xmmLo s y := fun y => by unfold xmmLo; rw [hv0]
    refine ⟨fun i h7 h12 hc => ?_, fun y hy => ?_, fun r hr => ?_⟩
    · rw [clearFold_xmm_hit mask _ s0 _ ⟨i, (mem_slots_iff i).mpr ⟨h7, h12⟩, hc, rfl⟩, hg0,
        gprs_get_set_self]
    · rw [clearFold_xmm_other mask _ s0 y
        (fun i hi hc => hy i ((mem_slots_iff i).mp hi).1 ((mem_slots_iff i).mp hi).2 hc), hx0]
    · rw [clearFold_gpr, hg0, gprs_get_set_ne _ (Ne.symm hr)]

/-- **`clearWindows` as emitted** (the zeroing sequence at public entries and cold-replay
    rejoin points). -/
theorem x64_clearWindows_sound (prof : Profile) (base : Addr) (st : EmitState) (mask : UInt16)
    (buf : ByteArray) (off : Nat) (s : State)
    (hem : EmittedAt st.cb (clearWindows st mask).cb buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) :
    ExecSteps prof (clearWindowsSteps mask) s (fun s' =>
      ClearPost mask s s' ∧
      s'.cpu.rip = base.add (off + ((clearWindows st mask).cb.bytes.size - st.cb.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) :=
  (runsTo_clearWindows prof mask).emitted (clearWindows_bytes st mask) hem hload hrip htf trivial

#trjitt_verify_axioms clearWindows_bytes
#trjitt_verify_axioms runsTo_clearWindows
#trjitt_verify_axioms x64_clearWindows_sound

/-! ## 9. `restoreWindow` -/

theorem winSpillXmm_lt (slot : UInt8) : (winSpillXmm slot).toNat < 16 := by
  unfold winSpillXmm; split <;> decide

/-- `lea dst, [base + disp]` keeps vector state and all flags but `RF`. -/
theorem runsTo_lea64Disp (prof : Profile) (dst base : X64Reg) (disp : Int32) (Pre : State → Prop) :
    RunsTo prof (lea64Disp dst base disp) 1 Pre
      (fun s s' =>
        s'.cpu.gpr = s.cpu.gpr.set dst (s.cpu.gpr.get base + disp.toBitVec.signExtend 64) ∧
        s'.cpu.vec = s.cpu.vec ∧ s'.cpu.rflags = { s.cpu.rflags with rf := false }) := by
  intro s htf _ hb
  refine (step_lea64Disp prof s dst base disp htf hb).mono ?_
  rintro s' ⟨hst, hfl⟩
  exact ⟨⟨hst.proc_eq, hst.pkru_eq, hst.tf_false, hst.rip_eq⟩, hst.gprs_eq, hst.vec_eq, hfl⟩

/-- `test r, r` keeps the general and vector registers and sets `ZF` exactly when `r` is zero. -/
theorem runsTo_test64_self (prof : Profile) (r : X64Reg) (Pre : State → Prop) :
    RunsTo prof (test64rr r r) 1 Pre
      (fun s s' => s'.cpu.gpr = s.cpu.gpr ∧ s'.cpu.vec = s.cpu.vec ∧
        s'.cpu.rflags.cond X64Cond.e.code = (s.cpu.gpr.get r == 0#64)) := by
  intro s htf _ hb
  refine (step_test64rr prof s r r htf hb).mono ?_
  rintro s' ⟨hst, af, hfl⟩
  refine ⟨⟨hst.proc_eq, hst.pkru_eq, hst.tf_false, hst.rip_eq⟩, hst.gprs_eq, hst.vec_eq, ?_⟩
  have h := rflags_cond_e_test (s.cpu.gpr.get r) (s.cpu.gpr.get r)
    { s.cpu.rflags with rf := false } af
  rw [BitVec.and_self] at h
  rw [hfl, BitVec.and_self]
  exact h

/-- **The null test of a nullable consumer.** `movq w, xmm; test w, w` (the first two
    instructions `restoreWindow` emits when `u.nullable`) leaves `ZF` set exactly when the XMM
    slot holds zero, i.e. exactly when `clearWindows` zeroed it and nothing saved to it since:
    the `je miss` that follows then takes the slow path. -/
theorem runsTo_restoreNullTest (prof : Profile) (w : X64Reg) (x : Fin 16) :
    RunsTo prof (movqGprFromXmmBytes w x ++ test64rr w w) (1 + 1) (fun _ => True)
      (fun s s' => s'.cpu.gpr = s.cpu.gpr.set w (xmmLo s x) ∧ s'.cpu.vec = s.cpu.vec ∧
        s'.cpu.rflags.cond X64Cond.e.code = (xmmLo s x == 0#64)) := by
  refine ((runsTo_movqGprFromXmm prof w x (fun _ => True)).seq
    (runsTo_test64_self prof w (fun _ => True)) (fun _ _ _ _ _ => trivial)).mono (fun _ h => h) ?_
  rintro s s' - - ⟨s1, rfl, hg, hv, hz⟩
  refine ⟨by rw [hg]; rfl, by rw [hv]; rfl, ?_⟩
  rw [hz, afterMovqGprFromXmm_gpr, gprs_get_set_self]

/-- The bytes a non-nullable `restoreWindow` appends. -/
def restoreWindowBytes (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) : List Byte :=
  movqGprFromXmmBytes (winHostReg g.winSlot) (xreg u.xmm) ++
  ((if u.delta == 0 then [] else lea64Disp (winHostReg g.winSlot) (winHostReg g.winSlot) u.delta) ++
   (if spill then movqXmmFromGprBytes (xreg (winSpillXmm g.winSlot)) (winHostReg g.winSlot) else []))

theorem restoreWindow_bytes (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use)
    (spill : Bool) (miss : UInt32) (hx : u.xmm.toNat < 16) (hnn : u.nullable = false) :
    (restoreWindow st g u spill miss).cb.bytes =
      CodeBuf.pushBytes st.cb.bytes ((restoreWindowBytes g u spill).map byteToU8) := by
  obtain ⟨tasks, cb⟩ := st
  unfold restoreWindow restoreWindowBytes EmitState.withCb
  simp only [hnn, Bool.false_eq_true, ↓reduceIte, List.map_append, CodeBuf.pushBytes_append]
  by_cases hd : (u.delta == 0) = true <;> cases spill <;>
    simp [hd, emitMovqGprFromXmm_bytes _ _ _ hx, emitMovqXmmFromGpr_bytes _ _ _ (winSpillXmm_lt _),
      emitLea64Disp_bytes, xreg_of_lt, CodeBuf.pushBytes]

/-- Number of instructions a non-nullable `restoreWindow` emits. -/
def restoreWindowSteps (u : X64Xmm.Use) (spill : Bool) : Nat :=
  1 + ((if u.delta == 0 then 0 else 1) + (if spill then 1 else 0))

/-- What a non-nullable `restoreWindow` establishes: the window register holds the saved
    pointer plus `delta`; with `spill` the slot's spill register (`XMM5`/`XMM6`) holds the same
    value; no other general register and no other XMM register changes. -/
structure RestorePost (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (s s' : State) : Prop where
  win     : s'.cpu.gpr.get (winHostReg g.winSlot) =
              xmmLo s (xreg u.xmm) + u.delta.toBitVec.signExtend 64
  gpr     : ∀ r : X64Reg, r ≠ winHostReg g.winSlot → s'.cpu.gpr.get r = s.cpu.gpr.get r
  spilled : spill = true → xmmLo s' (xreg (winSpillXmm g.winSlot)) =
              xmmLo s (xreg u.xmm) + u.delta.toBitVec.signExtend 64
  kept    : ∀ y : Fin 16, (spill = true → y ≠ xreg (winSpillXmm g.winSlot)) → xmmLo s' y = xmmLo s y

theorem runsTo_restoreWindow (prof : Profile) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) :
    RunsTo prof (restoreWindowBytes g u spill) (restoreWindowSteps u spill) (fun _ => True)
      (RestorePost g u spill) := by
  unfold restoreWindowBytes restoreWindowSteps
  have hlea : RunsTo prof
      (if u.delta == 0 then [] else lea64Disp (winHostReg g.winSlot) (winHostReg g.winSlot) u.delta)
      (if u.delta == 0 then 0 else 1) (fun _ => True)
      (fun s s' => s'.cpu.gpr = s.cpu.gpr.set (winHostReg g.winSlot)
          (s.cpu.gpr.get (winHostReg g.winSlot) + u.delta.toBitVec.signExtend 64) ∧
        s'.cpu.vec = s.cpu.vec) := by
    by_cases hd : (u.delta == 0) = true
    · simp only [hd, ↓reduceIte]
      refine (RunsTo.nil prof _).mono (fun _ h => h) ?_
      rintro s s' - - rfl
      have hz : u.delta = 0 := by simpa using hd
      refine ⟨?_, rfl⟩
      apply gprs_ext
      intro r
      by_cases hr : r = winHostReg g.winSlot
      · subst hr; rw [gprs_get_set_self, hz]; simp
      · rw [gprs_get_set_ne _ (Ne.symm hr)]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact (runsTo_lea64Disp prof _ _ _ _).mono (fun _ h => h) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)
  refine ((runsTo_movqGprFromXmm prof (winHostReg g.winSlot) (xreg u.xmm) (fun _ => True)).seq
    (hlea.seq (RunsTo.opt spill (runsTo_movqXmmFromGpr prof (xreg (winSpillXmm g.winSlot))
      (winHostReg g.winSlot) (fun _ => True))) (fun _ _ _ _ _ => trivial))
    (fun _ _ _ _ _ => trivial)).mono (fun _ h => h) ?_
  rintro s s' - - ⟨s1, rfl, s2, ⟨hg2, hv2⟩, h3⟩
  have hw2 : s2.cpu.gpr.get (winHostReg g.winSlot) =
      xmmLo s (xreg u.xmm) + u.delta.toBitVec.signExtend 64 := by
    rw [hg2, gprs_get_set_self, afterMovqGprFromXmm_gpr, gprs_get_set_self]
  have hr2 : ∀ r : X64Reg, r ≠ winHostReg g.winSlot → s2.cpu.gpr.get r = s.cpu.gpr.get r := by
    intro r hr
    rw [hg2, gprs_get_set_ne _ (Ne.symm hr), afterMovqGprFromXmm_gpr, gprs_get_set_ne _ (Ne.symm hr)]
  have hx2 : ∀ y, xmmLo s2 y = xmmLo s y := fun y => by unfold xmmLo; rw [hv2]; rfl
  cases spill
  · simp only [Bool.false_eq_true, ↓reduceIte] at h3
    subst h3
    exact ⟨hw2, hr2, fun h => Bool.noConfusion h, fun y _ => hx2 y⟩
  · simp only [↓reduceIte] at h3
    subst h3
    refine ⟨hw2, hr2, fun _ => ?_, fun y hy => ?_⟩
    · rw [xmmLo_afterMovqXmmFromGpr_self, hw2]
    · rw [xmmLo_afterMovqXmmFromGpr_ne _ (hy rfl), hx2]

/-- **Non-nullable `restoreWindow` as emitted**: the consumer of a planner certificate reloads
    the window pointer from its XMM slot, adjusts it by `delta`, and re-spills it. -/
theorem x64_restoreWindow_sound (prof : Profile) (base : Addr) (st : EmitState)
    (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (miss : UInt32)
    (buf : ByteArray) (off : Nat) (s : State)
    (hx : u.xmm.toNat < 16) (hnn : u.nullable = false)
    (hem : EmittedAt st.cb (restoreWindow st g u spill miss).cb buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) :
    ExecSteps prof (restoreWindowSteps u spill) s (fun s' =>
      RestorePost g u spill s s' ∧
      s'.cpu.rip = base.add (off + ((restoreWindow st g u spill miss).cb.bytes.size - st.cb.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) :=
  (runsTo_restoreWindow prof g u spill).emitted (restoreWindow_bytes st g u spill miss hx hnn)
    hem hload hrip htf trivial

#trjitt_verify_axioms runsTo_restoreNullTest
#trjitt_verify_axioms runsTo_restoreWindow
#trjitt_verify_axioms x64_restoreWindow_sound

/-! ## 10. Mem2Xmm: store-to-load forwarding in the guest semantics

`X64Xmm.block` mirrors `fastFrameStoreReg .b8 src off` into an XMM register and replaces a
later `fastFrameLoad .b8 dst off` in the same block by a read of that register. The guest
fact this rests on: the load returns the stored register value whenever every step in between
keeps `r10` and keeps the 8 bytes at `[r10 + off]`. -/

/-- A guest step from `vm` to `vm'` keeps the frame pointer and the 8-byte slot at `r10 + off`. -/
def FrameSlotKept (cfg : AgaveConfig) (off : Int16) (vm vm' : VmState) : Prop :=
  vm'.getReg 10 = vm.getReg 10 ∧
  ∀ v, vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some v →
    vm'.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some v

theorem FrameSlotKept.refl (cfg : AgaveConfig) (off : Int16) (vm : VmState) :
    FrameSlotKept cfg off vm vm := ⟨rfl, fun _ h => h⟩

theorem FrameSlotKept.trans {cfg : AgaveConfig} {off : Int16} {a b c : VmState}
    (h1 : FrameSlotKept cfg off a b) (h2 : FrameSlotKept cfg off b c) :
    FrameSlotKept cfg off a c :=
  ⟨h2.1.trans h1.1, fun v hv => by
    have hb := h1.2 v hv
    rw [← h1.1] at hb ⊢
    exact h2.2 v hb⟩

/-- **Mem2Xmm forwarding.** After `fastFrameStoreReg .b8 src off` succeeds, and after any
    further execution that keeps `r10` and the slot, `fastFrameLoad .b8 dst off` cannot fault
    and loads exactly the value `src` had at the store. -/
theorem mem2xmm_forward (prog : PackedIrProg) (sys : SyscallHandler)
    (st st1 stk : PackedIrState) (src dst : Sbpf.Reg) (off : Int16) (c0 ck : Bool)
    (hstore : stepOpView prog sys (.fastFrameStoreReg .b8 src off) st c0 = .cont st1)
    (hkept : FrameSlotKept prog.cfg off st1.vm stk.vm)
    (hdst : dst.toNat < stk.vm.regs.size) :
    ∃ st', stepOpView prog sys (.fastFrameLoad .b8 dst off) stk ck = .cont st' ∧
      st'.vm.getReg dst = st.vm.getReg src := by
  simp only [stepOpView] at hstore
  split at hstore
  · cases hstore
  · rename_i mem' hmem
    injection hstore with hst1
    subst hst1
    have hload := guestMem_loadWithCfg_storeWithCfg_b8_self prog.cfg _ mem' _ _ hmem
    have hk := hkept.2 _ hload
    have hr10 : stk.vm.getReg 10 = st.vm.getReg 10 := hkept.1
    have haddr : (({ stk.vm with cu := stk.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
        (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) :=
      congrArg (· + sextInt64 off.toInt) hr10
    simp only [stepOpView]
    rw [haddr]
    have hk' : ({ stk.vm with cu := stk.vm.cu - 1 } : VmState).mem.loadWithCfg prog.cfg .b8
        (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
        some (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg src) := hk
    rw [hk']
    refine ⟨_, rfl, ?_⟩
    exact vmState_getReg_setReg_self _ dst _ hdst

#trjitt_verify_axioms mem2xmm_forward

/-- The planner's `disjoint` test is the non-overlap condition of the frame-store law. -/
theorem disjoint_spec {off : Int16} {w : MemWidth} {f : X64Xmm.Frame}
    (h : X64Xmm.disjoint off w f = true) :
    f.off.toInt + 8 ≤ off.toInt ∨ off.toInt + (w.bytes.toNat : Int) ≤ f.off.toInt := by
  have ho := (bitvec_toInt_bounds (w := 16) (by decide) off.toBitVec)
  have hf := (bitvec_toInt_bounds (w := 16) (by decide) f.off.toBitVec)
  have ho' : -(2 ^ 15 : Int) ≤ off.toInt ∧ off.toInt < 2 ^ 15 := ho
  have hf' : -(2 ^ 15 : Int) ≤ f.off.toInt ∧ f.off.toInt < 2 ^ 15 := hf
  have hsz : (Int32.size : Int) = 4294967296 := rfl
  have ha : (Int32.ofInt off.toInt).toInt = off.toInt := by
    rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hb : (Int32.ofInt f.off.toInt).toInt = f.off.toInt := by
    rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hw : (Int32.ofUInt32 w.bytes.toUInt32).toInt = (w.bytes.toNat : Int) ∧ w.bytes.toNat ≤ 8 := by
    cases w <;> decide
  have h8 : (8 : Int32).toInt = 8 := by decide
  simp only [X64Xmm.disjoint, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · right
    have h' := Int32.le_iff_toInt_le.mp h
    rw [Int32.toInt_add, ha, hb, hw.1, Int.bmod_eq_of_le (by omega) (by omega)] at h'
    exact h'
  · left
    have h' := Int32.le_iff_toInt_le.mp h
    rw [Int32.toInt_add, ha, hb, h8, Int.bmod_eq_of_le (by omega) (by omega)] at h'
    exact h'

/-- A frame store the planner's `disjoint` filter lets a mirror survive keeps the slot. -/
theorem frameSlotKept_fastFrameStoreReg (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (w : MemWidth) (src : Sbpf.Reg) (off' : Int16) (c : Bool)
    (f : X64Xmm.Frame) (hd : X64Xmm.disjoint off' w f = true)
    (h : stepOpView prog sys (.fastFrameStoreReg w src off') st c = .cont st') :
    FrameSlotKept prog.cfg f.off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · rename_i mem' hmem
    injection h with h
    subst h
    refine ⟨rfl, fun v hv => ?_⟩
    exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 prog.cfg _ mem' _ f.off off' w _ v hv hmem
      (disjoint_spec hd)

theorem frameSlotKept_fastFrameStoreImm (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (w : MemWidth) (off' : Int16) (imm : Int32) (c : Bool)
    (f : X64Xmm.Frame) (hd : X64Xmm.disjoint off' w f = true)
    (h : stepOpView prog sys (.fastFrameStoreImm w off' imm) st c = .cont st') :
    FrameSlotKept prog.cfg f.off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · rename_i mem' hmem
    injection h with h
    subst h
    refine ⟨rfl, fun v hv => ?_⟩
    exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 prog.cfg _ mem' _ f.off off' w _ v hv hmem
      (disjoint_spec hd)

/-- A step that only writes a register other than `r10` keeps every frame slot. -/
theorem frameSlotKept_setReg (cfg : AgaveConfig) (off : Int16) (st : PackedIrState)
    (dst : Sbpf.Reg) (v : UInt64) (pc : Nat) (hdst : dst ≠ 10) :
    FrameSlotKept cfg off st.vm (st.setReg dst v pc).vm :=
  ⟨vmState_getReg_setReg_ne st.vm dst 10 v (Ne.symm hdst), fun _ h => h⟩

/-- 64-bit ALU with an immediate, destination not `r10`. -/
theorem frameSlotKept_alu64Imm (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (op : AluOp) (dst : Sbpf.Reg) (imm : Int32) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.alu64Imm op dst imm) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_alu64Reg (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (op : AluOp) (dst src : Sbpf.Reg) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.alu64Reg op dst src) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_alu32Imm (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (op : AluOp) (dst : Sbpf.Reg) (imm : Int32) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.alu32Imm op dst imm) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_alu32Reg (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (op : AluOp) (dst src : Sbpf.Reg) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.alu32Reg op dst src) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_lddw (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (dst : Sbpf.Reg) (imm : UInt64) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.lddw dst imm) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_endian (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (k : EndianKind) (dst : Sbpf.Reg) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.endian k dst) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_fastFrameLoad (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (w : MemWidth) (dst : Sbpf.Reg) (off' : Int16) (c : Bool) (off : Int16)
    (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.fastFrameLoad w dst off') st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

#trjitt_verify_axioms disjoint_spec
#trjitt_verify_axioms frameSlotKept_fastFrameStoreReg
#trjitt_verify_axioms frameSlotKept_fastFrameStoreImm
#trjitt_verify_axioms frameSlotKept_alu64Imm
#trjitt_verify_axioms frameSlotKept_alu64Reg
#trjitt_verify_axioms frameSlotKept_alu32Imm
#trjitt_verify_axioms frameSlotKept_alu32Reg
#trjitt_verify_axioms frameSlotKept_lddw
#trjitt_verify_axioms frameSlotKept_endian
#trjitt_verify_axioms frameSlotKept_fastFrameLoad

theorem frameSlotKept_ldx (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (w : MemWidth) (dst src : Sbpf.Reg) (off' : Int16) (c : Bool)
    (off : Int16) (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.ldx w dst src off') st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_fastWinLoad (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (ws : UInt8) (w : MemWidth) (dst base : Sbpf.Reg) (origOff : Int16)
    (delta : UInt16) (c : Bool) (off : Int16) (hdst : dst ≠ 10)
    (h : stepOpView prog sys (.fastWinLoad ws w dst base origOff delta) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact frameSlotKept_setReg prog.cfg off _ dst _ _ hdst

theorem frameSlotKept_checkedWindow (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (ws : UInt8) (wr : Bool) (base : Sbpf.Reg) (minOff : Int32)
    (span : UInt32) (c : Bool) (off : Int16)
    (h : stepOpView prog sys (.checkedWindow ws wr base minOff span) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  unfold PackedIrState.setWin
  split <;> exact ⟨rfl, fun _ h => h⟩

/-- Conditional branches change neither registers nor memory. -/
theorem frameSlotKept_jcc64Imm (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (cond : JmpCond) (dst : Sbpf.Reg) (boff : Int16) (imm : Int32)
    (c : Bool) (off : Int16)
    (h : stepOpView prog sys (.jcc64Imm cond dst boff imm) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact ⟨rfl, fun _ h => h⟩

theorem frameSlotKept_jcc64Reg (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (cond : JmpCond) (dst src : Sbpf.Reg) (boff : Int16)
    (c : Bool) (off : Int16)
    (h : stepOpView prog sys (.jcc64Reg cond dst src boff) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact ⟨rfl, fun _ h => h⟩

theorem frameSlotKept_jcc32Imm (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (cond : JmpCond) (dst : Sbpf.Reg) (boff : Int16) (imm : Int32)
    (c : Bool) (off : Int16)
    (h : stepOpView prog sys (.jcc32Imm cond dst boff imm) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact ⟨rfl, fun _ h => h⟩

theorem frameSlotKept_jcc32Reg (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (cond : JmpCond) (dst src : Sbpf.Reg) (boff : Int16)
    (c : Bool) (off : Int16)
    (h : stepOpView prog sys (.jcc32Reg cond dst src boff) st c = .cont st') :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  injection h with h
  subst h
  exact ⟨rfl, fun _ h => h⟩

/-- The fused compare-and-branch continues with a span outcome whose state has the memory of
    the start state and its registers, except `dst` when the ALU op writes it. So the frame
    slot is kept unless a writing op targets `r10`. -/
theorem frameSlotKept_fusedCmpBranch (prog : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (is32 isImm : Bool) (aluOp : AluOp) (cond : JmpCond)
    (dst src : Sbpf.Reg) (brOff : Int16) (aluImm cmpImm : Int32) (c : Bool) (off : Int16)
    (n : Nat) (f : Nat → VmState)
    (hdst : fusedWritesDst aluOp = true → dst ≠ 10)
    (h : stepOpView prog sys (.fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm) st c =
      .contSpan n st' f) :
    FrameSlotKept prog.cfg off st.vm st'.vm := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      refine ⟨?_, fun _ h => h⟩
      cases hw : fusedWritesDst aluOp
      · rfl
      · exact vmState_getReg_setReg_ne _ dst 10 _ (Ne.symm (hdst hw))

#trjitt_verify_axioms frameSlotKept_ldx
#trjitt_verify_axioms frameSlotKept_fastWinLoad
#trjitt_verify_axioms frameSlotKept_checkedWindow
#trjitt_verify_axioms frameSlotKept_jcc64Imm
#trjitt_verify_axioms frameSlotKept_jcc64Reg
#trjitt_verify_axioms frameSlotKept_jcc32Imm
#trjitt_verify_axioms frameSlotKept_jcc32Reg
#trjitt_verify_axioms frameSlotKept_fusedCmpBranch

/-! ## 11. Planner regression: a write to `r10` ends a frame mirror -/

/-- A straight-line v2 test program holding `ops`. -/
def frameTestIr (ops : List IrOpView) : PackedIrProg :=
  (ops.zipIdx).foldl (fun p (x : IrOpView × Nat) => p.setSlot x.2 x.1)
    { version := Version.v2
      entryPc := 0
      numSlots := ops.length
      slots := Trjitt.ElfReloc.zeroByteArray (16 * ops.length)
      leaders := BitSet.empty ops.length
      rawText := ByteArray.empty }

/-- The `frame` hint `X64Xmm.plan` gives each slot of `frameTestIr ops`, planned as one block
    with the implicit plain slice. -/
def frameTestHints (ops : List IrOpView) : List UInt8 :=
  let blk : MachBlock :=
    { blockId := 0, startPc := 0, endPc := ops.length.toUInt32, blockMaxCu := ops.length.toUInt32,
      liveIn := 0, liveOut := 0, slices := #[] }
  let p := X64Xmm.plan (frameTestIr ops) 1 (fun _ => blk) #[⟨.plain, false⟩]
  (List.range ops.length).map fun pc => (X64Xmm.hint p pc).frame

/-- The test program really contains the un-lowered `add64 r10, 64` at slot 1. -/
theorem frameTestIr_add_r10_slot :
    (frameTestIr [.fastFrameStoreReg .b8 1 8, .alu64Imm .add 10 64, .fastFrameLoad .b8 2 8, .exit]).getSlot 1 =
      .alu64Imm .add 10 64 := by decide +kernel

/-- `add64 r10, imm` between an 8-byte frame store and a load at the same offset: the load is
    NOT forwarded from the mirror (the two name different slots). -/
theorem plan_frame_not_forwarded_across_add_r10 :
    frameTestHints [.fastFrameStoreReg .b8 1 8, .alu64Imm .add 10 64, .fastFrameLoad .b8 2 8, .exit] =
      [0, 0, 0, 0] := by decide +kernel

/-- Control: an ALU op on another register in between still forwards (store and load both
    name `XMM13`). -/
theorem plan_frame_forwarded_across_alu_r3 :
    frameTestHints [.fastFrameStoreReg .b8 1 8, .alu64Imm .add 3 64, .fastFrameLoad .b8 2 8, .exit] =
      [13, 0, 13, 0] := by decide +kernel

/-- Control: `.frameBump` in between does not forward. -/
theorem plan_frame_not_forwarded_across_frameBump :
    frameTestHints [.fastFrameStoreReg .b8 1 8, .frameBump 64, .fastFrameLoad .b8 2 8, .exit] =
      [0, 0, 0, 0] := by decide +kernel

#trjitt_verify_axioms frameTestIr_add_r10_slot
#trjitt_verify_axioms plan_frame_not_forwarded_across_add_r10
#trjitt_verify_axioms plan_frame_forwarded_across_alu_r3
#trjitt_verify_axioms plan_frame_not_forwarded_across_frameBump

end Trjitt.Backend.X64XmmProofs
