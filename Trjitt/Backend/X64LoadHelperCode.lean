import Trjitt.Backend.X64ExtFastProofs

/-!
# The bytes of the load translation helper

`loadHelper_eq`: the emitter writes `loadHelperBytes` and records the `refreshWinTables` relocation.
`loadHelperCode_of_at` and `lazyCode_of_at`: where those bytes are loaded, every instruction of the
helper and its `EXT_REGION_LAZY_READ` (`FAULT_LOAD_AV`) callback block is in place, block by block.
The proofs about what the instructions do are in `X64LoadHelperProofs`.
-/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

/-! ## 1. Bytes and placement -/

/-- Offset of the table part. -/
def loadExtOff (lower : Bool) : Nat := if lower then 276 else 280

/-- Offset in the load helper of the `rel32` field of `call refreshWinTables`. -/
def loadHelperCallSlot (lower : Bool) : Nat := loadExtOff lower + 489

/-- The bytes `emitX64TranslateHelper ver cfg false b (some refTgt)` appends when the stack-gap
    check is off; the argument is `ver.lowerRodataVaddr`. -/
def loadHelperBytes : Bool → List UInt8
  | true => [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x32, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0x80, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x78, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83, 0xF8,
    0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xA0,
    0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B, 0x5C,
    0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x98, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08,
    0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83,
    0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B,
    0x90, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B,
    0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x88, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4,
    0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x85, 0xC0, 0x58, 0x75, 0x2F, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B,
    0x70, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x5B, 0x68, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C,
    0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x5C, 0x24,
    0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F, 0x84, 0x95, 0x00, 0x00,
    0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0x85, 0x00, 0x00,
    0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xE6,
    0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2,
    0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D,
    0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84,
    0x42, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xEB, 0x49,
    0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x28, 0x00, 0x00, 0x00, 0x4D, 0x8B,
    0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x7C, 0x01, 0x00, 0x00, 0x4D, 0x39, 0xEC, 0x0F, 0x87,
    0x73, 0x01, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41,
    0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B,
    0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x6C, 0x24, 0x40, 0x4D, 0x8B, 0xB5, 0xB0, 0x00, 0x00, 0x00, 0x4D,
    0x85, 0xFF, 0x7D, 0x03, 0x45, 0x31, 0xF6, 0x4D, 0x85, 0xF6, 0x0F, 0x84, 0xD6, 0xFF, 0xFF, 0xFF,
    0x50, 0x51, 0x52, 0x56, 0x57, 0x41, 0x50, 0x41, 0x51, 0x4C, 0x89, 0xEF, 0x4C, 0x89, 0x7F, 0x58,
    0x48, 0x89, 0x87, 0xF8, 0x00, 0x00, 0x00, 0x89, 0x8F, 0x00, 0x01, 0x00, 0x00, 0xC7, 0x87, 0x04,
    0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xC7, 0x47, 0x60, 0x00, 0x00, 0x00, 0x00, 0x66, 0x48,
    0x0F, 0x7E, 0xC0, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xC8, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xD0, 0x50,
    0x66, 0x48, 0x0F, 0x7E, 0xD8, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xE0, 0x50, 0x66, 0x48, 0x0F, 0x7E,
    0xE8, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xF0, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xF8, 0x50, 0x66, 0x4C,
    0x0F, 0x7E, 0xC0, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xC8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xD0, 0x50,
    0x66, 0x4C, 0x0F, 0x7E, 0xD8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xE0, 0x50, 0x66, 0x4C, 0x0F, 0x7E,
    0xE8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xF0, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xF8, 0x50, 0x41, 0xFF,
    0xD6, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xF8, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xF0, 0x58, 0x66, 0x4C,
    0x0F, 0x6E, 0xE8, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xE0, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xD8, 0x58,
    0x66, 0x4C, 0x0F, 0x6E, 0xD0, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xC8, 0x58, 0x66, 0x4C, 0x0F, 0x6E,
    0xC0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF8, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF0, 0x58, 0x66, 0x48,
    0x0F, 0x6E, 0xE8, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xE0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xD8, 0x58,
    0x66, 0x48, 0x0F, 0x6E, 0xD0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x58, 0x66, 0x48, 0x0F, 0x6E,
    0xC0, 0x4D, 0x8B, 0x7D, 0x58, 0x41, 0x8B, 0x45, 0x60, 0x85, 0xC0, 0x0F, 0x85, 0x28, 0x00, 0x00,
    0x00, 0x4C, 0x89, 0xEF, 0x48, 0x8B, 0xB4, 0x24, 0xA0, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
    0x41, 0x5A, 0x41, 0x5B, 0xE9, 0xE7, 0xFC, 0xFF, 0xFF, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A,
    0x59, 0x58, 0xE9, 0x9F, 0xFE, 0xFF, 0xFF, 0x45, 0x8B, 0x6B, 0x18, 0x41, 0x83, 0xE5, 0x08, 0x0F,
    0x85, 0x9E, 0xFE, 0xFF, 0xFF, 0xE9, 0x8C, 0xFE, 0xFF, 0xFF]
  | false => [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x32, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0x80, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x78, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83, 0xF8,
    0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xA0,
    0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B, 0x5C,
    0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x98, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08,
    0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83,
    0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B,
    0x90, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B,
    0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x88, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4,
    0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x9B, 0xA8, 0x00, 0x00, 0x00, 0x4C, 0x29, 0xD8, 0x72, 0x26, 0x4C, 0x8B, 0x5C, 0x24,
    0x28, 0x4D, 0x8B, 0x5B, 0x70, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x68, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56,
    0x4C, 0x8B, 0x5C, 0x24, 0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F,
    0x84, 0x95, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F,
    0x84, 0x85, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00,
    0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89,
    0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F,
    0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D,
    0x85, 0xED, 0x0F, 0x84, 0x42, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05,
    0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x28, 0x00,
    0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x7C, 0x01, 0x00, 0x00, 0x4D,
    0x39, 0xEC, 0x0F, 0x87, 0x73, 0x01, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41,
    0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
    0x41, 0x5A, 0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x6C, 0x24, 0x40, 0x4D, 0x8B, 0xB5, 0xB0,
    0x00, 0x00, 0x00, 0x4D, 0x85, 0xFF, 0x7D, 0x03, 0x45, 0x31, 0xF6, 0x4D, 0x85, 0xF6, 0x0F, 0x84,
    0xD6, 0xFF, 0xFF, 0xFF, 0x50, 0x51, 0x52, 0x56, 0x57, 0x41, 0x50, 0x41, 0x51, 0x4C, 0x89, 0xEF,
    0x4C, 0x89, 0x7F, 0x58, 0x48, 0x89, 0x87, 0xF8, 0x00, 0x00, 0x00, 0x89, 0x8F, 0x00, 0x01, 0x00,
    0x00, 0xC7, 0x87, 0x04, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xC7, 0x47, 0x60, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x48, 0x0F, 0x7E, 0xC0, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xC8, 0x50, 0x66, 0x48,
    0x0F, 0x7E, 0xD0, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xD8, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xE0, 0x50,
    0x66, 0x48, 0x0F, 0x7E, 0xE8, 0x50, 0x66, 0x48, 0x0F, 0x7E, 0xF0, 0x50, 0x66, 0x48, 0x0F, 0x7E,
    0xF8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xC0, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xC8, 0x50, 0x66, 0x4C,
    0x0F, 0x7E, 0xD0, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xD8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xE0, 0x50,
    0x66, 0x4C, 0x0F, 0x7E, 0xE8, 0x50, 0x66, 0x4C, 0x0F, 0x7E, 0xF0, 0x50, 0x66, 0x4C, 0x0F, 0x7E,
    0xF8, 0x50, 0x41, 0xFF, 0xD6, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xF8, 0x58, 0x66, 0x4C, 0x0F, 0x6E,
    0xF0, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xE8, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xE0, 0x58, 0x66, 0x4C,
    0x0F, 0x6E, 0xD8, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xD0, 0x58, 0x66, 0x4C, 0x0F, 0x6E, 0xC8, 0x58,
    0x66, 0x4C, 0x0F, 0x6E, 0xC0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF8, 0x58, 0x66, 0x48, 0x0F, 0x6E,
    0xF0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xE8, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xE0, 0x58, 0x66, 0x48,
    0x0F, 0x6E, 0xD8, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xD0, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x58,
    0x66, 0x48, 0x0F, 0x6E, 0xC0, 0x4D, 0x8B, 0x7D, 0x58, 0x41, 0x8B, 0x45, 0x60, 0x85, 0xC0, 0x0F,
    0x85, 0x28, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF, 0x48, 0x8B, 0xB4, 0x24, 0xA0, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0x41, 0x5E,
    0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xE9, 0xE3, 0xFC, 0xFF, 0xFF, 0x41, 0x59, 0x41,
    0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0xE9, 0x9F, 0xFE, 0xFF, 0xFF, 0x45, 0x8B, 0x6B, 0x18, 0x41,
    0x83, 0xE5, 0x08, 0x0F, 0x85, 0x9E, 0xFE, 0xFF, 0xFF, 0xE9, 0x8C, 0xFE, 0xFF, 0xFF]


theorem loadHelperBytes_length (lower : Bool) :
    (loadHelperBytes lower).length = loadExtOff lower + 550 := by
  cases lower <;> decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The load helper as a buffer triple: `loadHelperBytes` appended, `pcOffs` unchanged, and
    one fixup for target `refTgt` at `loadHelperCallSlot`. -/
theorem loadHelper_eq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : cfg.enableStackFrameGaps = false) :
    emitX64TranslateHelper ver cfg false b (some refTgt) =
      ⟨CodeBuf.pushBytes b.bytes (loadHelperBytes ver.lowerRodataVaddr), b.pcOffs,
        CodeBuf.pushFixup b.fixupData
          (b.bytes.size + loadHelperCallSlot ver.lowerRodataVaddr).toUInt32 refTgt
          fixupKindRel32⟩ := by
  cases hv : ver.lowerRodataVaddr <;> (
    unfold emitX64TranslateHelper loadHelperCallSlot loadExtOff
    simp (config := { maxSteps := 2000000 }) only [hv,
      emitPush64_eq, emitPop64_eq, emitTest64rr_eq, emitTest32rr_eq, emitJccRel8_eq,
      emitJccRel32_eq, emitJmpRel32_eq, emitLea64Disp_eq, emitAlu64rr_eq, emitAlu32rr_eq,
      emitAlu64ri32_eq, emitAlu32ri32_eq, emitRet_eq, emitMov64rm_eq, emitMov32rm_eq,
      emitMov64mr_eq, emitMov32mr_eq, emitMov32mi_eq, emitMov64rr_eq, emitMov32rr_eq,
      emitShift64imm_eq, emitCmovcc64rr_eq, emitCallReg_eq,
      emitMovqGprFromXmm_eq _ _ 0 (by decide), emitMovqGprFromXmm_eq _ _ 1 (by decide),
      emitMovqGprFromXmm_eq _ _ 2 (by decide), emitMovqGprFromXmm_eq _ _ 3 (by decide),
      emitMovqGprFromXmm_eq _ _ 4 (by decide), emitMovqGprFromXmm_eq _ _ 5 (by decide),
      emitMovqGprFromXmm_eq _ _ 6 (by decide), emitMovqGprFromXmm_eq _ _ 7 (by decide),
      emitMovqGprFromXmm_eq _ _ 8 (by decide), emitMovqGprFromXmm_eq _ _ 9 (by decide),
      emitMovqGprFromXmm_eq _ _ 10 (by decide), emitMovqGprFromXmm_eq _ _ 11 (by decide),
      emitMovqGprFromXmm_eq _ _ 12 (by decide), emitMovqGprFromXmm_eq _ _ 13 (by decide),
      emitMovqGprFromXmm_eq _ _ 14 (by decide), emitMovqGprFromXmm_eq _ _ 15 (by decide),
      emitMovqXmmFromGpr_eq _ 0 _ (by decide), emitMovqXmmFromGpr_eq _ 1 _ (by decide),
      emitMovqXmmFromGpr_eq _ 2 _ (by decide), emitMovqXmmFromGpr_eq _ 3 _ (by decide),
      emitMovqXmmFromGpr_eq _ 4 _ (by decide), emitMovqXmmFromGpr_eq _ 5 _ (by decide),
      emitMovqXmmFromGpr_eq _ 6 _ (by decide), emitMovqXmmFromGpr_eq _ 7 _ (by decide),
      emitMovqXmmFromGpr_eq _ 8 _ (by decide), emitMovqXmmFromGpr_eq _ 9 _ (by decide),
      emitMovqXmmFromGpr_eq _ 10 _ (by decide), emitMovqXmmFromGpr_eq _ 11 _ (by decide),
      emitMovqXmmFromGpr_eq _ 12 _ (by decide), emitMovqXmmFromGpr_eq _ 13 _ (by decide),
      emitMovqXmmFromGpr_eq _ 14 _ (by decide), emitMovqXmmFromGpr_eq _ 15 _ (by decide),
      emitCallFixup_eq, CodeBuf.withBytes, pushBytes_pushBytes, CodeBuf.pushBytes_size,
      Nat.add_assoc, set!_pushBytes, patchRel32At_pushBytes, patchRel32At_pushBytes_base,
      natCast_add_sub, evalMapBytes, evalAppendBytes, evalSetBytes, evalLengthBytes, evalSetLE32,
      Nat.reduceAdd, hgap, Bool.false_and, Bool.false_eq_true, eq_self, ↓reduceIte,
      (by decide : ((2 : Int32) == 0) = false), (by decide : ((4 : Int32) == 0) = false),
      (by decide : ((3 : Int32) == 0) = false), (by decide : ((0 : Int32) == 0) = true)]
    rfl)

#trjitt_verify_axioms loadHelper_eq

theorem loadHelper_bytes (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : cfg.enableStackFrameGaps = false) :
    (emitX64TranslateHelper ver cfg false b (some refTgt)).bytes =
      CodeBuf.pushBytes b.bytes (loadHelperBytes ver.lowerRodataVaddr) := by
  rw [loadHelper_eq ver cfg b refTgt hgap]

theorem loadHelper_fixups (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : cfg.enableStackFrameGaps = false) :
    (emitX64TranslateHelper ver cfg false b (some refTgt)).fixups =
      b.fixups.push
        ((b.bytes.size + loadHelperCallSlot ver.lowerRodataVaddr).toUInt32, refTgt,
          fixupKindRel32) := by
  rw [loadHelper_eq ver cfg b refTgt hgap]
  exact CodeBuf.toArray_pushFixup _ _ _ _

#trjitt_verify_axioms loadHelper_bytes
#trjitt_verify_axioms loadHelper_fixups

theorem sliceAt_append {buf : ByteArray} {off : Nat} {xs ys : List UInt8}
    (h : CodeBuf.SliceAt buf off (xs ++ ys)) :
    CodeBuf.SliceAt buf off xs ∧ CodeBuf.SliceAt buf (off + xs.length) ys := by
  obtain ⟨hb, hg⟩ := h
  rw [List.length_append] at hb
  refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · rw [hg i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · rw [Nat.add_assoc, hg (xs.length + i) (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp

/-- The load helper sits at offset `off` of the final image `buf`: every byte outside the
    fixup slot is the emitted one, and the slot holds the resolved displacement `disp` of the
    refresh call. -/
structure LoadHelperAt (lower : Bool) (buf : ByteArray) (off : Nat) (disp : Int32) : Prop where
  bound : off + (loadHelperBytes lower).length ≤ buf.size
  bytes : ∀ (k : Nat) (hk : k < (loadHelperBytes lower).length),
            (k < loadHelperCallSlot lower ∨ loadHelperCallSlot lower + 4 ≤ k) →
            buf.get! (off + k) = (loadHelperBytes lower)[k]
  slot  : CodeBuf.SliceAt buf (off + loadHelperCallSlot lower) (CodeBuf.i32LEBytes disp)

/-- The two parts of the code at the `translateLoad` label: the fast path, then the helper. -/
def LoadTargetAt (lower : Bool) (buf : ByteArray) (off : Nat) (disp : Int32) : Prop :=
  ExtFastAt false buf off ∧ LoadHelperAt lower buf (off + (extFastBytes false).length) disp

theorem LoadHelperAt.bytesAt {lower : Bool} {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : LoadHelperAt lower buf off disp) (k : Nat) (enc : List Byte)
    (henc : ((loadHelperBytes lower).drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ loadHelperCallSlot lower ∨ loadHelperCallSlot lower + 4 ≤ k) :
    BytesAt feat s (base.add (off + k)) enc := by
  intro i hi
  have hi' : i < (((loadHelperBytes lower).drop k).take enc.length).length := by
    rw [henc, List.length_map]; exact hi
  have hlen : k + i < (loadHelperBytes lower).length := by
    rw [List.length_take, List.length_drop] at hi'; omega
  have hel : (loadHelperBytes lower)[k + i] = byteToU8 enc[i] := by
    have h1 := List.getElem_of_eq henc hi'
    rw [List.getElem_take, List.getElem_drop, List.getElem_map] at h1
    exact h1
  obtain ⟨hcan, hchk, hrd⟩ := hload (off + k + i) (by have := h.bound; omega)
  rw [addr_add_add]
  refine ⟨hcan, hchk, ?_⟩
  rw [hrd, Nat.add_assoc, h.bytes (k + i) hlen (by omega), hel, byteToU8_toBitVec]

theorem LoadHelperAt.bytesAt_entry {lower : Bool} {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : LoadHelperAt lower buf off disp) (k : Nat) (enc : List Byte)
    (henc : ((loadHelperBytes lower).drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ loadHelperCallSlot lower ∨ loadHelperCallSlot lower + 4 ≤ k) :
    BytesAt feat s ((base.add off).add k) enc := by
  rw [addr_add_add]; exact h.bytesAt hload k enc henc hfix

theorem LoadHelperAt.bytesAt_call {lower : Bool} {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : LoadHelperAt lower buf off disp) :
    BytesAt feat s ((base.add off).add (loadExtOff lower + 488)) (callRel32 disp) := by
  rw [addr_add_add]
  apply bytesAt_of_sliceAt_x64 hload
  show CodeBuf.SliceAt buf (off + (loadExtOff lower + 488)) (0xE8 :: CodeBuf.i32LEBytes disp)
  have hs := h.slot
  have hb := h.bound
  rw [loadHelperBytes_length] at hb
  unfold loadHelperCallSlot at hs
  refine ⟨by simp only [List.length_cons, CodeBuf.i32LEBytes, CodeBuf.u32LEBytes, List.length_nil]; omega, ?_⟩
  intro i hi
  cases i with
  | zero =>
    cases lower
    · have h0 := h.bytes (loadExtOff false + 488) (by rw [loadHelperBytes_length]; omega)
        (Or.inl (by unfold loadHelperCallSlot; omega))
      have h1 : (loadHelperBytes false)[loadExtOff false + 488]'(by decide +kernel) = 0xE8 := by
        decide +kernel
      rw [Nat.add_zero, h0, List.getElem_cons_zero]
      exact h1
    · have h0 := h.bytes (loadExtOff true + 488) (by rw [loadHelperBytes_length]; omega)
        (Or.inl (by unfold loadHelperCallSlot; omega))
      have h1 : (loadHelperBytes true)[loadExtOff true + 488]'(by decide +kernel) = 0xE8 := by
        decide +kernel
      rw [Nat.add_zero, h0, List.getElem_cons_zero]
      exact h1
  | succ j =>
    have hj := hs.2 j (by simpa using hi)
    rw [List.getElem_cons_succ, ← hj]
    congr 1
    show off + (loadExtOff lower + 488) + (j + 1) = off + (loadExtOff lower + 489) + j
    omega

theorem insnAt_of_loadHelperAt {lower : Bool} {feat : Features} {s : State} {env : HostEnv}
    {buf : ByteArray} {off : Nat} {disp : Int32}
    (hload : CodeBuf.LoadedX64 feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (h : LoadHelperAt lower buf off disp) (k : Nat) (enc : List Byte)
    (henc : ((loadHelperBytes lower).drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ loadHelperCallSlot lower ∨ loadHelperCallSlot lower + 4 ≤ k)
    (hk : k + enc.length ≤ (loadHelperBytes lower).length) : InsnAt feat s env off k enc :=
  ⟨h.bytesAt_entry hload k enc henc hfix, by have := h.bound; omega⟩

#trjitt_verify_axioms LoadHelperAt.bytesAt_entry
#trjitt_verify_axioms LoadHelperAt.bytesAt_call
#trjitt_verify_axioms insnAt_of_loadHelperAt

/-- The test of `rax` against region tag `t`: `cmp rax, t`, or `test rax, rax` for tag 0. -/
def TagP (P : Nat → List Byte → Prop) (k t k' : Nat) : Prop :=
  (∃ imm : Int32, P k (alu64ri32 .cmp rax imm) ∧ k + (alu64ri32 .cmp rax imm).length = k' ∧
    imm.toBitVec.signExtend 64 = BitVec.ofNat 64 t) ∨
  (t = 0 ∧ P k (Trjitt.Emit.X64Encoder.test64rr rax rax) ∧ k + 3 = k')

theorem TagP.imp {P Q : Nat → List Byte → Prop} {k t k' : Nat} (h : ∀ k bs, P k bs → Q k bs) :
    TagP P k t k' → TagP Q k t k'
  | .inl ⟨imm, c, r⟩ => .inl ⟨imm, h _ _ c, r⟩
  | .inr ⟨h0, c, r⟩ => .inr ⟨h0, h _ _ c, r⟩

/-- The bounds test and the two outcomes of a region attempt, from the offset in `rax` with the
    address on the stack: `a` is the first instruction, `u` the subtraction of the width, `v` the
    addition of the host pointer, `v + 10` the miss landing. -/
structure TailCode (P : Nat → List Byte → Prop) (a u v : Nat) (ptrOff lenOff : Int32) : Prop where
  ctx1 : P a (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  len  : P (a + 5) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff)
  sub  : P u (alu64rr .sub r11 rcx)
  jb   : JccP P (u + 3) .b (u + 5) (v + 10)
  cmpb : P (u + 5) (alu64rr .cmp rax r11)
  ja   : JccP P (u + 8) .a (u + 10) (v + 10)
  ctx2 : P (u + 10) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  ptr  : P (u + 15) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff)
  add  : P v (alu64rr .add rax r11)
  drop : P (v + 3) (alu64ri32 .add rsp 8)
  pop2 : P (v + 7) (Trjitt.Emit.X64Encoder.pop64 r11)
  ret  : P (v + 9) Trjitt.Emit.X64Encoder.ret
  pop3 : P (v + 10) (Trjitt.Emit.X64Encoder.pop64 rax)
  ctx3 : P (v + 11) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 32)

theorem TailCode.imp {P Q : Nat → List Byte → Prop} {a u v : Nat} {ptrOff lenOff : Int32}
    (hi : ∀ k bs, P k bs → Q k bs) (c : TailCode P a u v ptrOff lenOff) :
    TailCode Q a u v ptrOff lenOff := by
  cases c
  constructor <;> first | (apply hi; assumption) | (apply JccP.imp hi; assumption)

/-- One region attempt by tag `t` at `k0`; the instruction after the tag test is at `p`. -/
structure LRegionCode (P : Nat → List Byte → Prop) (k0 p u v t : Nat) (ptrOff lenOff : Int32) :
    Prop where
  push1 : P k0 (Trjitt.Emit.X64Encoder.push64 rax)
  shr   : P (k0 + 1) (Trjitt.Emit.X64Encoder.shift64imm .shr rax 32)
  tag   : TagP P (k0 + 5) t p
  pop1  : P p (Trjitt.Emit.X64Encoder.pop64 rax)
  jne   : JccP P (p + 1) .ne (p + 3) (v + 16)
  push2 : P (p + 3) (Trjitt.Emit.X64Encoder.push64 rax)
  zext  : P (p + 4) (Trjitt.Emit.X64Encoder.mov32rr rax rax)
  tail  : TailCode P (p + 6) u v ptrOff lenOff

theorem LRegionCode.imp {P Q : Nat → List Byte → Prop} {k0 p u v t : Nat} {ptrOff lenOff : Int32}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LRegionCode P k0 p u v t ptrOff lenOff) :
    LRegionCode Q k0 p u v t ptrOff lenOff := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption)
    | (apply TagP.imp hi; assumption) | (apply TailCode.imp hi; assumption)

/-- The attempt on `rodata` at the address `ctx.rodata_vaddr`. -/
structure RodataCode (P : Nat → List Byte → Prop) (k0 u v : Nat) : Prop where
  push : P k0 (Trjitt.Emit.X64Encoder.push64 rax)
  ctx0 : P (k0 + 1) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  base : P (k0 + 6) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0xA8)
  sub0 : P (k0 + 13) (alu64rr .sub rax r11)
  jb0  : JccP P (k0 + 16) .b (k0 + 18) (v + 10)
  tail : TailCode P (k0 + 18) u v 0x68 0x70

theorem RodataCode.imp {P Q : Nat → List Byte → Prop} {k0 u v : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : RodataCode P k0 u v) : RodataCode Q k0 u v := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption) | (apply TailCode.imp hi; assumption)

/-- The table part of the load helper, at `K`, including the `TRJITT_EXT_REGION_LAZY_READ`
    (`flags & 8`) check at `K + 523`. -/
structure LExtCode (P : Nat → List Byte → Prop) (K : Nat) : Prop where
  push10   : P K (Trjitt.Emit.X64Encoder.push64 r10)
  push12   : P (K + 2) (Trjitt.Emit.X64Encoder.push64 r12)
  push13   : P (K + 4) (Trjitt.Emit.X64Encoder.push64 r13)
  push14   : P (K + 6) (Trjitt.Emit.X64Encoder.push64 r14)
  ctx      : P (K + 8) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 64)
  count    : P (K + 13) (Trjitt.Emit.X64Encoder.mov64rm r12 r11 0x110)
  test_cnt : P (K + 20) (Trjitt.Emit.X64Encoder.test64rr r12 r12)
  je_cnt   : JccP P (K + 23) .e (K + 29) (K + 178)
  ptr      : P (K + 29) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x108)
  test_ptr : P (K + 36) (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_ptr   : JccP P (K + 39) .e (K + 45) (K + 178)
  zero_lo  : P (K + 45) (alu32rr .xor r13 r13)
  loop     : LoopCode P (K + 48) (K + 57) (K + 103)
  test_lo  : P (K + 103) (Trjitt.Emit.X64Encoder.test64rr r13 r13)
  je_lo    : JccP P (K + 106) .e (K + 112) (K + 178)
  dec      : P (K + 112) (alu64ri32 .sub r13 1)
  shl_ix   : P (K + 116) (Trjitt.Emit.X64Encoder.shift64imm .shl r13 5)
  add_ix   : P (K + 120) (alu64rr .add r11 r13)
  mov_off  : P (K + 123) (Trjitt.Emit.X64Encoder.mov64rr r12 rax)
  load_vm  : P (K + 126) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 0)
  sub_off  : P (K + 129) (alu64rr .sub r12 r13)
  jb_low   : JccP P (K + 132) .b (K + 138) (K + 178)
  load_ln  : P (K + 138) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 8)
  sub_ln   : P (K + 142) (alu64rr .sub r13 rcx)
  jb_ln    : JccP P (K + 145) .b (K + 151) (K + 531)
  cmp_off  : P (K + 151) (alu64rr .cmp r12 r13)
  ja_off   : JccP P (K + 154) .a (K + 160) (K + 531)
  load_hp  : P (K + 160) (Trjitt.Emit.X64Encoder.mov64rm rax r11 16)
  add_hp   : P (K + 164) (alu64rr .add rax r12)
  hpop14   : P (K + 167) (Trjitt.Emit.X64Encoder.pop64 r14)
  hpop13   : P (K + 169) (Trjitt.Emit.X64Encoder.pop64 r13)
  hpop12   : P (K + 171) (Trjitt.Emit.X64Encoder.pop64 r12)
  hpop10   : P (K + 173) (Trjitt.Emit.X64Encoder.pop64 r10)
  hpop11   : P (K + 175) (Trjitt.Emit.X64Encoder.pop64 r11)
  hret     : P (K + 177) Trjitt.Emit.X64Encoder.ret
  fpop14   : P (K + 178) (Trjitt.Emit.X64Encoder.pop64 r14)
  fpop13   : P (K + 180) (Trjitt.Emit.X64Encoder.pop64 r13)
  fpop12   : P (K + 182) (Trjitt.Emit.X64Encoder.pop64 r12)
  fpop10   : P (K + 184) (Trjitt.Emit.X64Encoder.pop64 r10)
  fpop11   : P (K + 186) (Trjitt.Emit.X64Encoder.pop64 r11)
  fxor     : P (K + 188) (alu32rr .xor rax rax)
  fret     : P (K + 190) Trjitt.Emit.X64Encoder.ret
  g_load   : P (K + 531) (Trjitt.Emit.X64Encoder.mov32rm r13 r11 24)
  g_and    : P (K + 535) (alu32ri32 .and r13 8)
  g_jne    : JccP P (K + 539) .ne (K + 545) (K + 191)
  g_jmp    : P (K + 545) (jmpRel32 (-372))

theorem LExtCode.imp {P Q : Nat → List Byte → Prop} {K : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LExtCode P K) : LExtCode Q K := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption) | (apply LoopCode.imp hi; assumption)

/-- The `FAULT_LOAD_AV` (`1`) callback block at `K + 191` (without the `call rel32` of
    `refreshWinTables` at `K + 480`), and its failed-callback tail at `K + 509`. -/
structure LazyCodeP (P : Nat → List Byte → Prop) (K : Nat) : Prop where
  ctx     : P (K + 191) (Trjitt.Emit.X64Encoder.mov64rm r13 rsp 64)
  tramp   : P (K + 196) (Trjitt.Emit.X64Encoder.mov64rm r14 r13 0xB0)
  testCu  : P (K + 203) (Trjitt.Emit.X64Encoder.test64rr r15 r15)
  jgeCu   : P (K + 206) (jccRel8 .ge 3)
  drop    : P (K + 208) (alu32rr .xor r14 r14)
  test    : P (K + 211) (Trjitt.Emit.X64Encoder.test64rr r14 r14)
  jeNull  : P (K + 214) (jccRel32 .e (-42))
  pushRax : P (K + 220) (Trjitt.Emit.X64Encoder.push64 rax)
  pushRcx : P (K + 221) (Trjitt.Emit.X64Encoder.push64 rcx)
  pushRdx : P (K + 222) (Trjitt.Emit.X64Encoder.push64 rdx)
  pushRsi : P (K + 223) (Trjitt.Emit.X64Encoder.push64 rsi)
  pushRdi : P (K + 224) (Trjitt.Emit.X64Encoder.push64 rdi)
  pushR8  : P (K + 225) (Trjitt.Emit.X64Encoder.push64 r8)
  pushR9  : P (K + 227) (Trjitt.Emit.X64Encoder.push64 r9)
  arg     : P (K + 229) (Trjitt.Emit.X64Encoder.mov64rr rdi r13)
  stCu    : P (K + 232) (Trjitt.Emit.X64Encoder.mov64mr rdi 0x58 r15)
  stVaddr : P (K + 236) (Trjitt.Emit.X64Encoder.mov64mr rdi 0xF8 rax)
  stLen   : P (K + 243) (Trjitt.Emit.X64Encoder.mov32mr rdi 0x100 rcx)
  stKind  : P (K + 249) (Trjitt.Emit.X64Encoder.mov32mi rdi 0x104 1)
  stExit  : P (K + 259) (Trjitt.Emit.X64Encoder.mov32mi rdi 0x60 0)
  getX    : ∀ x : Fin 16, P (K + 266 + 6 * x.val) (movqGprFromXmmBytes rax x)
  pushX   : ∀ x : Fin 16, P (K + 266 + 6 * x.val + 5) (Trjitt.Emit.X64Encoder.push64 rax)
  call    : P (K + 362) (Trjitt.Emit.X64Encoder.callReg r14)
  popX    : ∀ x : Fin 16, P (K + 365 + 6 * (15 - x.val)) (Trjitt.Emit.X64Encoder.pop64 rax)
  setX    : ∀ x : Fin 16, P (K + 365 + 6 * (15 - x.val) + 1) (movqXmmFromGprBytes x rax)
  ldCu    : P (K + 461) (Trjitt.Emit.X64Encoder.mov64rm r15 r13 0x58)
  ldExit  : P (K + 465) (Trjitt.Emit.X64Encoder.mov32rm rax r13 0x60)
  tstExit : P (K + 469) (Trjitt.Emit.X64Encoder.test32rr rax rax)
  jneFail : P (K + 471) (jccRel32 .ne 40)
  argRef  : P (K + 477) (Trjitt.Emit.X64Encoder.mov64rr rdi r13)
  entRsp  : P (K + 480) (Trjitt.Emit.X64Encoder.mov64rm rsi rsp 160)
  popR9   : P (K + 493) (Trjitt.Emit.X64Encoder.pop64 r9)
  popR8   : P (K + 495) (Trjitt.Emit.X64Encoder.pop64 r8)
  popRdi  : P (K + 497) (Trjitt.Emit.X64Encoder.pop64 rdi)
  popRsi  : P (K + 498) (Trjitt.Emit.X64Encoder.pop64 rsi)
  popRdx  : P (K + 499) (Trjitt.Emit.X64Encoder.pop64 rdx)
  popRcx  : P (K + 500) (Trjitt.Emit.X64Encoder.pop64 rcx)
  popRax  : P (K + 501) (Trjitt.Emit.X64Encoder.pop64 rax)
  popR14  : P (K + 502) (Trjitt.Emit.X64Encoder.pop64 r14)
  popR13  : P (K + 504) (Trjitt.Emit.X64Encoder.pop64 r13)
  popR12  : P (K + 506) (Trjitt.Emit.X64Encoder.pop64 r12)
  popR10  : P (K + 508) (Trjitt.Emit.X64Encoder.pop64 r10)
  popR11  : P (K + 510) (Trjitt.Emit.X64Encoder.pop64 r11)
  jmpTop  : P (K + 512) (jmpRel32 (Int32.ofInt (-(Int.ofNat (K + 517)))))
  fpopR9  : P (K + 517) (Trjitt.Emit.X64Encoder.pop64 r9)
  fpopR8  : P (K + 519) (Trjitt.Emit.X64Encoder.pop64 r8)
  fpopRdi : P (K + 521) (Trjitt.Emit.X64Encoder.pop64 rdi)
  fpopRsi : P (K + 522) (Trjitt.Emit.X64Encoder.pop64 rsi)
  fpopRdx : P (K + 523) (Trjitt.Emit.X64Encoder.pop64 rdx)
  fpopRcx : P (K + 524) (Trjitt.Emit.X64Encoder.pop64 rcx)
  fpopRax : P (K + 525) (Trjitt.Emit.X64Encoder.pop64 rax)
  fjmp    : P (K + 526) (jmpRel32 (-353))

theorem LazyCodeP.imp {P Q : Nat → List Byte → Prop} {K : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LazyCodeP P K) : LazyCodeP Q K := by
  cases c
  constructor <;> first | (apply hi; assumption) | (intro x; apply hi; apply_assumption)

/-- The load helper, block by block. -/
structure LoadHelperCode (P : Nat → List Byte → Prop) (lower : Bool) : Prop where
  wrap  : WrapCode P
  stack : LRegionCode P 26 35 53 72 2 0x78 0x80
  input : LRegionCode P 88 97 115 137 4 0x98 0xA0
  heap  : LRegionCode P 153 162 180 202 3 0x88 0x90
  ro0   : lower = true → LRegionCode P 218 226 241 260 0 0x68 0x70
  roV   : lower = false → RodataCode P 218 245 264
  ext   : LExtCode P (loadExtOff lower)

theorem LoadHelperCode.imp {P Q : Nat → List Byte → Prop} {lower : Bool}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LoadHelperCode P lower) : LoadHelperCode Q lower :=
  ⟨c.wrap.imp hi, c.stack.imp hi, c.input.imp hi, c.heap.imp hi, fun h => (c.ro0 h).imp hi,
    fun h => (c.roV h).imp hi, c.ext.imp hi⟩

/-- The wrap guard and the regions both versions share. -/
theorem loadHelperCode_shared {feat : Features} {s : State} {env : HostEnv} {off : Nat}
    {lower : Bool}
    (P : ∀ (k : Nat) (enc : List Byte),
      ((loadHelperBytes lower).drop k).take enc.length = enc.map byteToU8 →
      (k + enc.length ≤ loadHelperCallSlot lower ∨ loadHelperCallSlot lower + 4 ≤ k) →
      k + enc.length ≤ (loadHelperBytes lower).length → InsnAt feat s env off k enc) :
    WrapCode (InsnAt feat s env off) ∧
    LRegionCode (InsnAt feat s env off) 26 35 53 72 2 0x78 0x80 ∧
    LRegionCode (InsnAt feat s env off) 88 97 115 137 4 0x98 0xA0 ∧
    LRegionCode (InsnAt feat s env off) 153 162 180 202 3 0x88 0x90 := by
  cases lower <;> exact
    ⟨by constructor <;> exact P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
     { push1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨2, P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 50 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } },
     { push1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨4, P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 53 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           jb := jcc8P 27 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 22 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } },
     { push1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨3, P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 53 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
           jb := jcc8P 27 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 22 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }⟩

/-- Every instruction of the load helper is in place where its bytes are loaded. -/
theorem loadHelperCode_of_at {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {disp : Int32} {lower : Bool}
    (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : LoadHelperAt lower buf off disp) :
    LoadHelperCode (InsnAt feat s env off) lower := by
  have P := insnAt_of_loadHelperAt hload hlen h
  obtain ⟨h1, h2, h3, h4⟩ := loadHelperCode_shared P
  cases lower
  · refine ⟨h1, h2, h3, h4, fun h => (by cases h), fun _ => ?_, ?_⟩
    · exact
        { push := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          ctx0 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          base := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          sub0 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          jb0 := jcc8P 38 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          tail := by exact
            { ctx1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              len := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              sub := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmpb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ctx2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              drop := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              pop2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              pop3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ctx3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }
    · exact
        { push10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          ctx := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          count := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_hp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          add_hp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop11 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop11 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fxor := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_load := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_and := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_jne := jcc32P (-354) (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          g_jmp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 149 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 133 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 66 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 40 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 380 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 371 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }
  · refine ⟨h1, h2, h3, h4, fun _ => ?_, fun h => (by cases h), ?_⟩
    · exact
        { push1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          shr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          pop1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          zext := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          tag := .inr ⟨rfl, P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), rfl⟩
          jne := jcc8P 47 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          tail := by exact
            { ctx1 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              len := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              sub := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmpb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ctx2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              drop := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              pop2 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              pop3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              ctx3 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }
    · exact
        { push10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          push14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          ctx := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          count := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          load_hp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          add_hp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hpop11 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop14 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop13 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop12 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop10 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fpop11 := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fxor := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          fret := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_load := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_and := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          g_jne := jcc32P (-354) (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          g_jmp := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 149 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 133 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 66 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 40 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 380 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 371 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }

/-- Every instruction of the lazy-read callback block is in place where the load helper is loaded. -/
theorem lazyCode_of_at {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {disp : Int32} {lower : Bool}
    (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : LoadHelperAt lower buf off disp) :
    LazyCodeP (InsnAt feat s env off) (loadExtOff lower) := by
  have fin16 : ∀ (Q : Fin 16 → Prop),
      Q 0 → Q 1 → Q 2 → Q 3 → Q 4 → Q 5 → Q 6 → Q 7 →
      Q 8 → Q 9 → Q 10 → Q 11 → Q 12 → Q 13 → Q 14 → Q 15 →
      ∀ x : Fin 16, Q x := by
    intro Q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
    | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
    | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
    | n + 16, hi => omega
  have P := insnAt_of_loadHelperAt hload hlen h
  cases lower <;> (
    constructor
    all_goals first
      | exact P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | (apply fin16 <;> exact P _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)))

#trjitt_verify_axioms loadHelperCode_of_at
#trjitt_verify_axioms lazyCode_of_at

end Trjitt.Backend.X64StoreFault
