import Trjitt.Backend.X64WinResolver

/-!
# The bytes of the window resolver

`resolver_eq`: the emitter writes `resolverBytes`, with no relocated field. `resolveCode_of_at`:
where they are loaded, every instruction of the resolver is in place.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

/-- The bytes `emitX64ResolveWindowExtHelper` appends. -/
def resolverBytes : Bool → List UInt8
  | true => [
    0x41, 0x52, 0x41, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x0D,
    0x00, 0x00, 0x00, 0x4C, 0x8D, 0x69, 0xFF, 0x49, 0x01, 0xC5, 0x0F, 0x82, 0xBC, 0x00, 0x00, 0x00,
    0x4C, 0x8B, 0x5C, 0x24, 0x48, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F,
    0x84, 0xA7, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F,
    0x84, 0x97, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00,
    0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89,
    0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F,
    0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D,
    0x85, 0xED, 0x0F, 0x84, 0x54, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05,
    0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x3A, 0x00,
    0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x2D, 0x00, 0x00, 0x00, 0x4D,
    0x39, 0xEC, 0x0F, 0x87, 0x24, 0x00, 0x00, 0x00, 0x45, 0x8B, 0x6B, 0x18, 0x41, 0x83, 0xE5, 0x03,
    0x41, 0x83, 0xFD, 0x01, 0x0F, 0x85, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01,
    0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5B, 0x41, 0x5A, 0xC3, 0x41, 0x5E, 0x41, 0x5D,
    0x41, 0x5C, 0x41, 0x5B, 0x41, 0x5A, 0x31, 0xC0, 0xC3]
  | false => [
    0x41, 0x52, 0x41, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x0D,
    0x00, 0x00, 0x00, 0x4C, 0x8D, 0x69, 0xFF, 0x49, 0x01, 0xC5, 0x0F, 0x82, 0xAA, 0x00, 0x00, 0x00,
    0x4C, 0x8B, 0x5C, 0x24, 0x48, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F,
    0x84, 0x95, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F,
    0x84, 0x85, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00,
    0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89,
    0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F,
    0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D,
    0x85, 0xED, 0x0F, 0x84, 0x42, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05,
    0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x28, 0x00,
    0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x1B, 0x00, 0x00, 0x00, 0x4D,
    0x39, 0xEC, 0x0F, 0x87, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41,
    0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5B, 0x41, 0x5A, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
    0x41, 0x5B, 0x41, 0x5A, 0x31, 0xC0, 0xC3]

theorem resolverBytes_length (w : Bool) : (resolverBytes w).length = resolveHit w + 31 := by
  cases w <;> decide +kernel

theorem patchI32LE_pushBytes (buf : ByteArray) (L : List UInt8) (j : Nat) (d : Int32) :
    CodeBuf.patchI32LE (CodeBuf.pushBytes buf L) (buf.size + j) d =
      CodeBuf.pushBytes buf (setLE32 L j d.toUInt32) := by
  unfold CodeBuf.patchI32LE CodeBuf.patchU32LE setLE32
  simp only [Nat.add_assoc, set!_pushBytes]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The resolver as a buffer triple: `resolverBytes` appended, no fixup, `pcOffs` unchanged. -/
theorem resolver_eq (w : Bool) (b : CodeBuf) :
    X64ColdStepper.emitX64ResolveWindowExtHelper w b =
      ⟨CodeBuf.pushBytes b.bytes (resolverBytes w), b.pcOffs, b.fixupData⟩ := by
  cases w <;> (
    unfold X64ColdStepper.emitX64ResolveWindowExtHelper
    simp only [
      emitPush64_eq, emitPop64_eq, emitTest64rr_eq, emitJccRel32_eq, emitJmpRel32_eq,
      emitLea64Disp_eq, emitAlu64rr_eq, emitAlu32rr_eq, emitAlu64ri32_eq, emitAlu32ri32_eq,
      emitRet_eq, emitMov64rm_eq, emitMov32rm_eq, emitMov64rr_eq, emitShift64imm_eq,
      emitCmovcc64rr_eq, CodeBuf.withBytes, pushBytes_pushBytes, CodeBuf.pushBytes_size,
      Nat.add_assoc, patchI32LE_pushBytes, natCast_add_sub, evalMapBytes,
      evalAppendBytes, evalSetBytes, evalLengthBytes, evalSetLE32, Nat.reduceAdd,
      Bool.false_eq_true, ↓reduceIte]
    rfl)

/-- Every instruction of the resolver is in place where its bytes are loaded. -/
theorem resolveCode_of_at {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {w : Bool} (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : CodeBuf.SliceAt buf off (resolverBytes w)) :
    ResolveCode (InsnAt feat s env off) w := by
  have P := insnAt_of_sliceAt hload hlen h
  cases w
  · exact
    { push10 := P _ _ (by decide +kernel) (by decide +kernel)
      push11 := P _ _ (by decide +kernel) (by decide +kernel)
      push12 := P _ _ (by decide +kernel) (by decide +kernel)
      push13 := P _ _ (by decide +kernel) (by decide +kernel)
      push14 := P _ _ (by decide +kernel) (by decide +kernel)
      test_sp := P _ _ (by decide +kernel) (by decide +kernel)
      lea_end := P _ _ (by decide +kernel) (by decide +kernel)
      add_end := P _ _ (by decide +kernel) (by decide +kernel)
      ctx := P _ _ (by decide +kernel) (by decide +kernel)
      load_hp := P _ _ (by decide +kernel) (by decide +kernel)
      add_hp := P _ _ (by decide +kernel) (by decide +kernel)
      hpop14 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop13 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop12 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop11 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop10 := P _ _ (by decide +kernel) (by decide +kernel)
      hret := P _ _ (by decide +kernel) (by decide +kernel)
      fpop14 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop13 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop12 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop11 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop10 := P _ _ (by decide +kernel) (by decide +kernel)
      fxor := P _ _ (by decide +kernel) (by decide +kernel)
      fret := P _ _ (by decide +kernel) (by decide +kernel)
      je_sp := jcc32P 13 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      jb_end := jcc32P 170 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      pick := by exact
        { count := P _ _ (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 149 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 133 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 66 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 40 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 27 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 18 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }
      load_fl := fun h => by cases h
      and3 := fun h => by cases h
      cmp1 := fun h => by cases h
      jne_fl := fun h => by cases h }
  · exact
    { push10 := P _ _ (by decide +kernel) (by decide +kernel)
      push11 := P _ _ (by decide +kernel) (by decide +kernel)
      push12 := P _ _ (by decide +kernel) (by decide +kernel)
      push13 := P _ _ (by decide +kernel) (by decide +kernel)
      push14 := P _ _ (by decide +kernel) (by decide +kernel)
      test_sp := P _ _ (by decide +kernel) (by decide +kernel)
      lea_end := P _ _ (by decide +kernel) (by decide +kernel)
      add_end := P _ _ (by decide +kernel) (by decide +kernel)
      ctx := P _ _ (by decide +kernel) (by decide +kernel)
      load_hp := P _ _ (by decide +kernel) (by decide +kernel)
      add_hp := P _ _ (by decide +kernel) (by decide +kernel)
      hpop14 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop13 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop12 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop11 := P _ _ (by decide +kernel) (by decide +kernel)
      hpop10 := P _ _ (by decide +kernel) (by decide +kernel)
      hret := P _ _ (by decide +kernel) (by decide +kernel)
      fpop14 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop13 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop12 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop11 := P _ _ (by decide +kernel) (by decide +kernel)
      fpop10 := P _ _ (by decide +kernel) (by decide +kernel)
      fxor := P _ _ (by decide +kernel) (by decide +kernel)
      fret := P _ _ (by decide +kernel) (by decide +kernel)
      je_sp := jcc32P 13 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      jb_end := jcc32P 188 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      pick := by exact
        { count := P _ _ (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 167 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 151 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 84 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 58 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 45 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 36 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }
      load_fl := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      and3 := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      cmp1 := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      jne_fl := fun _ => jcc32P 18 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) }

#trjitt_verify_axioms resolver_eq
#trjitt_verify_axioms resolveCode_of_at

end Trjitt.Backend.X64StoreFault
