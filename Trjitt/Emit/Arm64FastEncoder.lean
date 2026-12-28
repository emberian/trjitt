import Trjitt.Emit.Arm64Encoder

/-!
# ARM64 instruction words in machine arithmetic (`Trjitt.Emit.Arm64FastEncoder`)

The runtime holds a `BitVec` as a `Nat`, so an encoder of `Trjitt.Emit.Arm64Encoder` computes every field with calls that reduce modulo a power of two.
Here each encoder has a twin that places the fields with shifts of a `UInt32`, and a `@[csimp]` equation puts the twin in its place in the modules that import this one.
-/

namespace Trjitt.Emit.Arm64Encoder

/-- The field `x` from bit `s` on. -/
@[inline] def fld {n : Nat} (x : BitVec n) (s : UInt32) : UInt32 := UInt32.ofNat x.toNat <<< s
@[inline] def low {n : Nat} (x : BitVec n) : UInt32 := UInt32.ofNat x.toNat

theorem low_word {n : Nat} (x : BitVec n) : (low x).toBitVec = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [low]

theorem fld_word {n : Nat} (x : BitVec n) (s : UInt32) : (fld x s).toBitVec = x.setWidth 32 <<< (s.toNat % 32) := by
  have h : (fld x s).toBitVec = (low x).toBitVec <<< (s.toBitVec % 32#32) := rfl
  rw [h, low_word, BitVec.shiftLeft_eq']; rfl

def encodeAddImm64W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0x91000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddImm64_eq : @encodeAddImm64 = @encodeAddImm64W := by
  funext rd rn imm12 sh; simp only [encodeAddImm64, encodeAddImm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddsImm64W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0xb1000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddsImm64_eq : @encodeAddsImm64 = @encodeAddsImm64W := by
  funext rd rn imm12 sh; simp only [encodeAddsImm64, encodeAddsImm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubImm64W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0xd1000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubImm64_eq : @encodeSubImm64 = @encodeSubImm64W := by
  funext rd rn imm12 sh; simp only [encodeSubImm64, encodeSubImm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubsImm64W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0xf1000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubsImm64_eq : @encodeSubsImm64 = @encodeSubsImm64W := by
  funext rd rn imm12 sh; simp only [encodeSubsImm64, encodeSubsImm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddImm32W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0x11000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddImm32_eq : @encodeAddImm32 = @encodeAddImm32W := by
  funext rd rn imm12 sh; simp only [encodeAddImm32, encodeAddImm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddsImm32W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0x31000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddsImm32_eq : @encodeAddsImm32 = @encodeAddsImm32W := by
  funext rd rn imm12 sh; simp only [encodeAddsImm32, encodeAddsImm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubImm32W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0x51000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubImm32_eq : @encodeSubImm32 = @encodeSubImm32W := by
  funext rd rn imm12 sh; simp only [encodeSubImm32, encodeSubImm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubsImm32W (rd : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := UInt32.toBitVec (0x71000000 ||| fld sh 22 ||| fld imm12 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubsImm32_eq : @encodeSubsImm32 = @encodeSubsImm32W := by
  funext rd rn imm12 sh; simp only [encodeSubsImm32, encodeSubsImm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovz64W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0xd2800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovz64_eq : @encodeMovz64 = @encodeMovz64W := by
  funext rd imm16 hw; simp only [encodeMovz64, encodeMovz64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovn64W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0x92800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovn64_eq : @encodeMovn64 = @encodeMovn64W := by
  funext rd imm16 hw; simp only [encodeMovn64, encodeMovn64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovk64W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0xf2800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovk64_eq : @encodeMovk64 = @encodeMovk64W := by
  funext rd imm16 hw; simp only [encodeMovk64, encodeMovk64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovz32W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0x52800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovz32_eq : @encodeMovz32 = @encodeMovz32W := by
  funext rd imm16 hw; simp only [encodeMovz32, encodeMovz32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovn32W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0x12800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovn32_eq : @encodeMovn32 = @encodeMovn32W := by
  funext rd imm16 hw; simp only [encodeMovn32, encodeMovn32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMovk32W (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 := UInt32.toBitVec (0x72800000 ||| fld hw 21 ||| fld imm16 5 ||| low rd)
@[csimp] theorem encodeMovk32_eq : @encodeMovk32 = @encodeMovk32W := by
  funext rd imm16 hw; simp only [encodeMovk32, encodeMovk32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndImm64W (rd : BitVec 5) (rn : BitVec 5) (immr : BitVec 6) (imms : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x92400000 ||| fld immr 16 ||| fld imms 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAndImm64_eq : @encodeAndImm64 = @encodeAndImm64W := by
  funext rd rn immr imms; simp only [encodeAndImm64, encodeAndImm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeUbfm64W (rd : BitVec 5) (rn : BitVec 5) (immr : BitVec 6) (imms : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xd3400000 ||| fld immr 16 ||| fld imms 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeUbfm64_eq : @encodeUbfm64 = @encodeUbfm64W := by
  funext rd rn immr imms; simp only [encodeUbfm64, encodeUbfm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSbfm64W (rd : BitVec 5) (rn : BitVec 5) (immr : BitVec 6) (imms : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x93400000 ||| fld immr 16 ||| fld imms 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSbfm64_eq : @encodeSbfm64 = @encodeSbfm64W := by
  funext rd rn immr imms; simp only [encodeSbfm64, encodeSbfm64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeUbfm32W (rd : BitVec 5) (rn : BitVec 5) (immr : BitVec 5) (imms : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x53000000 ||| fld immr 16 ||| fld imms 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeUbfm32_eq : @encodeUbfm32 = @encodeUbfm32W := by
  funext rd rn immr imms; simp only [encodeUbfm32, encodeUbfm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSbfm32W (rd : BitVec 5) (rn : BitVec 5) (immr : BitVec 5) (imms : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x13000000 ||| fld immr 16 ||| fld imms 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSbfm32_eq : @encodeSbfm32 = @encodeSbfm32W := by
  funext rd rn immr imms; simp only [encodeSbfm32, encodeSbfm32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x8b000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddReg64_eq : @encodeAddReg64 = @encodeAddReg64W := by
  funext rd rn rm shift imm6; simp only [encodeAddReg64, encodeAddReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddsReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xab000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddsReg64_eq : @encodeAddsReg64 = @encodeAddsReg64W := by
  funext rd rn rm shift imm6; simp only [encodeAddsReg64, encodeAddsReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xcb000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubReg64_eq : @encodeSubReg64 = @encodeSubReg64W := by
  funext rd rn rm shift imm6; simp only [encodeSubReg64, encodeSubReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubsReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xeb000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubsReg64_eq : @encodeSubsReg64 = @encodeSubsReg64W := by
  funext rd rn rm shift imm6; simp only [encodeSubsReg64, encodeSubsReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAddReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x0b000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAddReg32_eq : @encodeAddReg32 = @encodeAddReg32W := by
  funext rd rn rm shift imm6; simp only [encodeAddReg32, encodeAddReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x4b000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubReg32_eq : @encodeSubReg32 = @encodeSubReg32W := by
  funext rd rn rm shift imm6; simp only [encodeSubReg32, encodeSubReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSubsReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x6b000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSubsReg32_eq : @encodeSubsReg32 = @encodeSubsReg32W := by
  funext rd rn rm shift imm6; simp only [encodeSubsReg32, encodeSubsReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x8a000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAndReg64_eq : @encodeAndReg64 = @encodeAndReg64W := by
  funext rd rn rm shift imm6; simp only [encodeAndReg64, encodeAndReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeOrrReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xaa000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeOrrReg64_eq : @encodeOrrReg64 = @encodeOrrReg64W := by
  funext rd rn rm shift imm6; simp only [encodeOrrReg64, encodeOrrReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeEorReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xca000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeEorReg64_eq : @encodeEorReg64 = @encodeEorReg64W := by
  funext rd rn rm shift imm6; simp only [encodeEorReg64, encodeEorReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndsReg64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0xea000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAndsReg64_eq : @encodeAndsReg64 = @encodeAndsReg64W := by
  funext rd rn rm shift imm6; simp only [encodeAndsReg64, encodeAndsReg64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x0a000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAndReg32_eq : @encodeAndReg32 = @encodeAndReg32W := by
  funext rd rn rm shift imm6; simp only [encodeAndReg32, encodeAndReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeOrrReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x2a000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeOrrReg32_eq : @encodeOrrReg32 = @encodeOrrReg32W := by
  funext rd rn rm shift imm6; simp only [encodeOrrReg32, encodeOrrReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeEorReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x4a000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeEorReg32_eq : @encodeEorReg32 = @encodeEorReg32W := by
  funext rd rn rm shift imm6; simp only [encodeEorReg32, encodeEorReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndsReg32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) : BitVec 32 := UInt32.toBitVec (0x6a000000 ||| fld shift 22 ||| fld rm 16 ||| fld imm6 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAndsReg32_eq : @encodeAndsReg32 = @encodeAndsReg32W := by
  funext rd rn rm shift imm6; simp only [encodeAndsReg32, encodeAndsReg32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCsel64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (cond : BitVec 4) : BitVec 32 := UInt32.toBitVec (0x9a800000 ||| fld rm 16 ||| fld cond 12 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeCsel64_eq : @encodeCsel64 = @encodeCsel64W := by
  funext rd rn rm cond; simp only [encodeCsel64, encodeCsel64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCsel32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (cond : BitVec 4) : BitVec 32 := UInt32.toBitVec (0x1a800000 ||| fld rm 16 ||| fld cond 12 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeCsel32_eq : @encodeCsel32 = @encodeCsel32W := by
  funext rd rn rm cond; simp only [encodeCsel32, encodeCsel32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLslv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac02000 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeLslv64_eq : @encodeLslv64 = @encodeLslv64W := by
  funext rd rn rm; simp only [encodeLslv64, encodeLslv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLsrv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac02400 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeLsrv64_eq : @encodeLsrv64 = @encodeLsrv64W := by
  funext rd rn rm; simp only [encodeLsrv64, encodeLsrv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAsrv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac02800 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAsrv64_eq : @encodeAsrv64 = @encodeAsrv64W := by
  funext rd rn rm; simp only [encodeAsrv64, encodeAsrv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeRorv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac02c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeRorv64_eq : @encodeRorv64 = @encodeRorv64W := by
  funext rd rn rm; simp only [encodeRorv64, encodeRorv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLslv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac02000 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeLslv32_eq : @encodeLslv32 = @encodeLslv32W := by
  funext rd rn rm; simp only [encodeLslv32, encodeLslv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLsrv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac02400 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeLsrv32_eq : @encodeLsrv32 = @encodeLsrv32W := by
  funext rd rn rm; simp only [encodeLsrv32, encodeLsrv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAsrv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac02800 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAsrv32_eq : @encodeAsrv32 = @encodeAsrv32W := by
  funext rd rn rm; simp only [encodeAsrv32, encodeAsrv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeRorv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac02c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeRorv32_eq : @encodeRorv32 = @encodeRorv32W := by
  funext rd rn rm; simp only [encodeRorv32, encodeRorv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeUdiv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac00800 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeUdiv64_eq : @encodeUdiv64 = @encodeUdiv64W := by
  funext rd rn rm; simp only [encodeUdiv64, encodeUdiv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSdiv64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9ac00c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSdiv64_eq : @encodeSdiv64 = @encodeSdiv64W := by
  funext rd rn rm; simp only [encodeSdiv64, encodeSdiv64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeUdiv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac00800 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeUdiv32_eq : @encodeUdiv32 = @encodeUdiv32W := by
  funext rd rn rm; simp only [encodeUdiv32, encodeUdiv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSdiv32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1ac00c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSdiv32_eq : @encodeSdiv32 = @encodeSdiv32W := by
  funext rd rn rm; simp only [encodeSdiv32, encodeSdiv32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMadd64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (ra : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9b000000 ||| fld rm 16 ||| fld ra 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeMadd64_eq : @encodeMadd64 = @encodeMadd64W := by
  funext rd rn rm ra; simp only [encodeMadd64, encodeMadd64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMsub64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (ra : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9b008000 ||| fld rm 16 ||| fld ra 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeMsub64_eq : @encodeMsub64 = @encodeMsub64W := by
  funext rd rn rm ra; simp only [encodeMsub64, encodeMsub64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMadd32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (ra : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1b000000 ||| fld rm 16 ||| fld ra 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeMadd32_eq : @encodeMadd32 = @encodeMadd32W := by
  funext rd rn rm ra; simp only [encodeMadd32, encodeMadd32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeMsub32W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (ra : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x1b008000 ||| fld rm 16 ||| fld ra 10 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeMsub32_eq : @encodeMsub32 = @encodeMsub32W := by
  funext rd rn rm ra; simp only [encodeMsub32, encodeMsub32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeUmulh64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9bc07c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeUmulh64_eq : @encodeUmulh64 = @encodeUmulh64W := by
  funext rd rn rm; simp only [encodeUmulh64, encodeUmulh64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeSmulh64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9b407c00 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSmulh64_eq : @encodeSmulh64 = @encodeSmulh64W := by
  funext rd rn rm; simp only [encodeSmulh64, encodeSmulh64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeRev16_32W (rd : BitVec 5) (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x5ac00400 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeRev16_32_eq : @encodeRev16_32 = @encodeRev16_32W := by
  funext rd rn; simp only [encodeRev16_32, encodeRev16_32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeRev32W (rd : BitVec 5) (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x5ac00800 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeRev32_eq : @encodeRev32 = @encodeRev32W := by
  funext rd rn; simp only [encodeRev32, encodeRev32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeRev64W (rd : BitVec 5) (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0xdac00c00 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeRev64_eq : @encodeRev64 = @encodeRev64W := by
  funext rd rn; simp only [encodeRev64, encodeRev64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeBW (imm26 : BitVec 26) : BitVec 32 := UInt32.toBitVec (0x14000000 ||| low imm26)
@[csimp] theorem encodeB_eq : @encodeB = @encodeBW := by
  funext imm26; simp only [encodeB, encodeBW, UInt32.toBitVec_or, low_word]; rfl

def encodeBlW (imm26 : BitVec 26) : BitVec 32 := UInt32.toBitVec (0x94000000 ||| low imm26)
@[csimp] theorem encodeBl_eq : @encodeBl = @encodeBlW := by
  funext imm26; simp only [encodeBl, encodeBlW, UInt32.toBitVec_or, low_word]; rfl

def encodeBcondW (cond : BitVec 4) (imm19 : BitVec 19) : BitVec 32 := UInt32.toBitVec (0x54000000 ||| fld imm19 5 ||| low cond)
@[csimp] theorem encodeBcond_eq : @encodeBcond = @encodeBcondW := by
  funext cond imm19; simp only [encodeBcond, encodeBcondW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCbz64W (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 := UInt32.toBitVec (0xb4000000 ||| fld imm19 5 ||| low rt)
@[csimp] theorem encodeCbz64_eq : @encodeCbz64 = @encodeCbz64W := by
  funext rt imm19; simp only [encodeCbz64, encodeCbz64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCbnz64W (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 := UInt32.toBitVec (0xb5000000 ||| fld imm19 5 ||| low rt)
@[csimp] theorem encodeCbnz64_eq : @encodeCbnz64 = @encodeCbnz64W := by
  funext rt imm19; simp only [encodeCbnz64, encodeCbnz64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCbz32W (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 := UInt32.toBitVec (0x34000000 ||| fld imm19 5 ||| low rt)
@[csimp] theorem encodeCbz32_eq : @encodeCbz32 = @encodeCbz32W := by
  funext rt imm19; simp only [encodeCbz32, encodeCbz32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeCbnz32W (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 := UInt32.toBitVec (0x35000000 ||| fld imm19 5 ||| low rt)
@[csimp] theorem encodeCbnz32_eq : @encodeCbnz32 = @encodeCbnz32W := by
  funext rt imm19; simp only [encodeCbnz32, encodeCbnz32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeBrW (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0xd61f0000 ||| fld rn 5)
@[csimp] theorem encodeBr_eq : @encodeBr = @encodeBrW := by
  funext rn; simp only [encodeBr, encodeBrW, UInt32.toBitVec_or, fld_word]; rfl

def encodeBlrW (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0xd63f0000 ||| fld rn 5)
@[csimp] theorem encodeBlr_eq : @encodeBlr = @encodeBlrW := by
  funext rn; simp only [encodeBlr, encodeBlrW, UInt32.toBitVec_or, fld_word]; rfl

def encodeRetW (rn : BitVec 5) : BitVec 32 := UInt32.toBitVec (0xd65f0000 ||| fld rn 5)
@[csimp] theorem encodeRet_eq : @encodeRet = @encodeRetW := by
  funext rn; simp only [encodeRet, encodeRetW, UInt32.toBitVec_or, fld_word]; rfl

def encodeLdr64W (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0xf9400000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdr64_eq : @encodeLdr64 = @encodeLdr64W := by
  funext rt rn imm12; simp only [encodeLdr64, encodeLdr64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStr64W (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0xf9000000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStr64_eq : @encodeStr64 = @encodeStr64W := by
  funext rt rn imm12; simp only [encodeStr64, encodeStr64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdr32W (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0xb9400000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdr32_eq : @encodeLdr32 = @encodeLdr32W := by
  funext rt rn imm12; simp only [encodeLdr32, encodeLdr32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStr32W (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0xb9000000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStr32_eq : @encodeStr32 = @encodeStr32W := by
  funext rt rn imm12; simp only [encodeStr32, encodeStr32W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdrhW (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0x79400000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdrh_eq : @encodeLdrh = @encodeLdrhW := by
  funext rt rn imm12; simp only [encodeLdrh, encodeLdrhW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStrhW (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0x79000000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStrh_eq : @encodeStrh = @encodeStrhW := by
  funext rt rn imm12; simp only [encodeStrh, encodeStrhW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdrbW (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0x39400000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdrb_eq : @encodeLdrb = @encodeLdrbW := by
  funext rt rn imm12; simp only [encodeLdrb, encodeLdrbW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStrbW (rt : BitVec 5) (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := UInt32.toBitVec (0x39000000 ||| fld imm12 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStrb_eq : @encodeStrb = @encodeStrbW := by
  funext rt rn imm12; simp only [encodeStrb, encodeStrbW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdur64W (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0xf8400000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdur64_eq : @encodeLdur64 = @encodeLdur64W := by
  funext rt rn imm9; simp only [encodeLdur64, encodeLdur64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStur64W (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0xf8000000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStur64_eq : @encodeStur64 = @encodeStur64W := by
  funext rt rn imm9; simp only [encodeStur64, encodeStur64W, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStp64PreW (rt : BitVec 5) (rt2 : BitVec 5) (rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 := UInt32.toBitVec (0xa9800000 ||| fld imm7 15 ||| fld rt2 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStp64Pre_eq : @encodeStp64Pre = @encodeStp64PreW := by
  funext rt rt2 rn imm7; simp only [encodeStp64Pre, encodeStp64PreW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdp64PostW (rt : BitVec 5) (rt2 : BitVec 5) (rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 := UInt32.toBitVec (0xa8c00000 ||| fld imm7 15 ||| fld rt2 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdp64Post_eq : @encodeLdp64Post = @encodeLdp64PostW := by
  funext rt rt2 rn imm7; simp only [encodeLdp64Post, encodeLdp64PostW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeStp64SignedW (rt : BitVec 5) (rt2 : BitVec 5) (rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 := UInt32.toBitVec (0xa9000000 ||| fld imm7 15 ||| fld rt2 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStp64Signed_eq : @encodeStp64Signed = @encodeStp64SignedW := by
  funext rt rt2 rn imm7; simp only [encodeStp64Signed, encodeStp64SignedW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeLdp64SignedW (rt : BitVec 5) (rt2 : BitVec 5) (rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 := UInt32.toBitVec (0xa9400000 ||| fld imm7 15 ||| fld rt2 10 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdp64Signed_eq : @encodeLdp64Signed = @encodeLdp64SignedW := by
  funext rt rt2 rn imm7; simp only [encodeLdp64Signed, encodeLdp64SignedW, UInt32.toBitVec_or, fld_word, low_word]; rfl

def encodeAndLowBits64W (rd rn : BitVec 5) (k : Nat) : BitVec 32 := encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1))
@[csimp] theorem encodeAndLowBits64_eq : @encodeAndLowBits64 = @encodeAndLowBits64W := rfl

def encodeSxtwW (rd rn : BitVec 5) : BitVec 32 := encodeSbfm64 rd rn 0#6 31#6
@[csimp] theorem encodeSxtw_eq : @encodeSxtw = @encodeSxtwW := rfl

def encodeUxth64W (rd rn : BitVec 5) : BitVec 32 := encodeUbfm64 rd rn 0#6 15#6
@[csimp] theorem encodeUxth64_eq : @encodeUxth64 = @encodeUxth64W := rfl

def encodeLslImm64W (rd rn : BitVec 5) (sh : Nat) : BitVec 32 := encodeUbfm64 rd rn (BitVec.ofNat 6 ((64 - sh) % 64)) (BitVec.ofNat 6 (63 - sh))
@[csimp] theorem encodeLslImm64_eq : @encodeLslImm64 = @encodeLslImm64W := rfl

def encodeLsrImm64W (rd rn : BitVec 5) (sh : BitVec 6) : BitVec 32 := encodeUbfm64 rd rn sh 63#6
@[csimp] theorem encodeLsrImm64_eq : @encodeLsrImm64 = @encodeLsrImm64W := rfl

def encodeAsrImm64W (rd rn : BitVec 5) (sh : BitVec 6) : BitVec 32 := encodeSbfm64 rd rn sh 63#6
@[csimp] theorem encodeAsrImm64_eq : @encodeAsrImm64 = @encodeAsrImm64W := rfl

def encodeUbfx64W (rd rn : BitVec 5) (lsb width : Nat) : BitVec 32 := encodeUbfm64 rd rn (BitVec.ofNat 6 lsb) (BitVec.ofNat 6 (lsb + width - 1))
@[csimp] theorem encodeUbfx64_eq : @encodeUbfx64 = @encodeUbfx64W := rfl

def encodeLslImm32W (rd rn : BitVec 5) (sh : Nat) : BitVec 32 := encodeUbfm32 rd rn (BitVec.ofNat 5 ((32 - sh) % 32)) (BitVec.ofNat 5 (31 - sh))
@[csimp] theorem encodeLslImm32_eq : @encodeLslImm32 = @encodeLslImm32W := rfl

def encodeLsrImm32W (rd rn : BitVec 5) (sh : BitVec 5) : BitVec 32 := encodeUbfm32 rd rn sh 31#5
@[csimp] theorem encodeLsrImm32_eq : @encodeLsrImm32 = @encodeLsrImm32W := rfl

def encodeAsrImm32W (rd rn : BitVec 5) (sh : BitVec 5) : BitVec 32 := encodeSbfm32 rd rn sh 31#5
@[csimp] theorem encodeAsrImm32_eq : @encodeAsrImm32 = @encodeAsrImm32W := rfl

def encodeMovReg64W (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg64 rd 31#5 rm
@[csimp] theorem encodeMovReg64_eq : @encodeMovReg64 = @encodeMovReg64W := rfl

def encodeMovReg32W (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg32 rd 31#5 rm
@[csimp] theorem encodeMovReg32_eq : @encodeMovReg32 = @encodeMovReg32W := rfl

def encodeRorImm64W (rd rm : BitVec 5) (sh : BitVec 6) : BitVec 32 := encodeOrrReg64 rd 31#5 rm 0b11#2 sh
@[csimp] theorem encodeRorImm64_eq : @encodeRorImm64 = @encodeRorImm64W := rfl

def encodeRorImm32W (rd rm : BitVec 5) (sh : BitVec 5) : BitVec 32 := encodeOrrReg32 rd 31#5 rm 0b11#2 (sh.setWidth 6)
@[csimp] theorem encodeRorImm32_eq : @encodeRorImm32 = @encodeRorImm32W := rfl

def encodeNegReg64W (rd rm : BitVec 5) : BitVec 32 := encodeSubReg64 rd 31#5 rm
@[csimp] theorem encodeNegReg64_eq : @encodeNegReg64 = @encodeNegReg64W := rfl

def encodeNegReg32W (rd rm : BitVec 5) : BitVec 32 := encodeSubReg32 rd 31#5 rm
@[csimp] theorem encodeNegReg32_eq : @encodeNegReg32 = @encodeNegReg32W := rfl

def encodeCmpReg64W (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg64 31#5 rn rm
@[csimp] theorem encodeCmpReg64_eq : @encodeCmpReg64 = @encodeCmpReg64W := rfl

def encodeCmpReg32W (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg32 31#5 rn rm
@[csimp] theorem encodeCmpReg32_eq : @encodeCmpReg32 = @encodeCmpReg32W := rfl

def encodeCmpImm64W (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encodeSubsImm64 31#5 rn imm12
@[csimp] theorem encodeCmpImm64_eq : @encodeCmpImm64 = @encodeCmpImm64W := rfl

def encodeTstReg64W (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg64 31#5 rn rm
@[csimp] theorem encodeTstReg64_eq : @encodeTstReg64 = @encodeTstReg64W := rfl

def encodeTstReg32W (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg32 31#5 rn rm
@[csimp] theorem encodeTstReg32_eq : @encodeTstReg32 = @encodeTstReg32W := rfl

def encodeMul64W (rd rn rm : BitVec 5) : BitVec 32 := encodeMadd64 rd rn rm 31#5
@[csimp] theorem encodeMul64_eq : @encodeMul64 = @encodeMul64W := rfl

def encodeMul32W (rd rn rm : BitVec 5) : BitVec 32 := encodeMadd32 rd rn rm 31#5
@[csimp] theorem encodeMul32_eq : @encodeMul32 = @encodeMul32W := rfl

#trjitt_verify_axioms encodeAddImm64_eq
#trjitt_verify_axioms encodeAddsImm64_eq
#trjitt_verify_axioms encodeSubImm64_eq
#trjitt_verify_axioms encodeSubsImm64_eq
#trjitt_verify_axioms encodeAddImm32_eq
#trjitt_verify_axioms encodeAddsImm32_eq
#trjitt_verify_axioms encodeSubImm32_eq
#trjitt_verify_axioms encodeSubsImm32_eq
#trjitt_verify_axioms encodeMovz64_eq
#trjitt_verify_axioms encodeMovn64_eq
#trjitt_verify_axioms encodeMovk64_eq
#trjitt_verify_axioms encodeMovz32_eq
#trjitt_verify_axioms encodeMovn32_eq
#trjitt_verify_axioms encodeMovk32_eq
#trjitt_verify_axioms encodeAndImm64_eq
#trjitt_verify_axioms encodeUbfm64_eq
#trjitt_verify_axioms encodeSbfm64_eq
#trjitt_verify_axioms encodeUbfm32_eq
#trjitt_verify_axioms encodeSbfm32_eq
#trjitt_verify_axioms encodeAddReg64_eq
#trjitt_verify_axioms encodeAddsReg64_eq
#trjitt_verify_axioms encodeSubReg64_eq
#trjitt_verify_axioms encodeSubsReg64_eq
#trjitt_verify_axioms encodeAddReg32_eq
#trjitt_verify_axioms encodeSubReg32_eq
#trjitt_verify_axioms encodeSubsReg32_eq
#trjitt_verify_axioms encodeAndReg64_eq
#trjitt_verify_axioms encodeOrrReg64_eq
#trjitt_verify_axioms encodeEorReg64_eq
#trjitt_verify_axioms encodeAndsReg64_eq
#trjitt_verify_axioms encodeAndReg32_eq
#trjitt_verify_axioms encodeOrrReg32_eq
#trjitt_verify_axioms encodeEorReg32_eq
#trjitt_verify_axioms encodeAndsReg32_eq
#trjitt_verify_axioms encodeCsel64_eq
#trjitt_verify_axioms encodeCsel32_eq
#trjitt_verify_axioms encodeLslv64_eq
#trjitt_verify_axioms encodeLsrv64_eq
#trjitt_verify_axioms encodeAsrv64_eq
#trjitt_verify_axioms encodeRorv64_eq
#trjitt_verify_axioms encodeLslv32_eq
#trjitt_verify_axioms encodeLsrv32_eq
#trjitt_verify_axioms encodeAsrv32_eq
#trjitt_verify_axioms encodeRorv32_eq
#trjitt_verify_axioms encodeUdiv64_eq
#trjitt_verify_axioms encodeSdiv64_eq
#trjitt_verify_axioms encodeUdiv32_eq
#trjitt_verify_axioms encodeSdiv32_eq
#trjitt_verify_axioms encodeMadd64_eq
#trjitt_verify_axioms encodeMsub64_eq
#trjitt_verify_axioms encodeMadd32_eq
#trjitt_verify_axioms encodeMsub32_eq
#trjitt_verify_axioms encodeUmulh64_eq
#trjitt_verify_axioms encodeSmulh64_eq
#trjitt_verify_axioms encodeRev16_32_eq
#trjitt_verify_axioms encodeRev32_eq
#trjitt_verify_axioms encodeRev64_eq
#trjitt_verify_axioms encodeB_eq
#trjitt_verify_axioms encodeBl_eq
#trjitt_verify_axioms encodeBcond_eq
#trjitt_verify_axioms encodeCbz64_eq
#trjitt_verify_axioms encodeCbnz64_eq
#trjitt_verify_axioms encodeCbz32_eq
#trjitt_verify_axioms encodeCbnz32_eq
#trjitt_verify_axioms encodeBr_eq
#trjitt_verify_axioms encodeBlr_eq
#trjitt_verify_axioms encodeRet_eq
#trjitt_verify_axioms encodeLdr64_eq
#trjitt_verify_axioms encodeStr64_eq
#trjitt_verify_axioms encodeLdr32_eq
#trjitt_verify_axioms encodeStr32_eq
#trjitt_verify_axioms encodeLdrh_eq
#trjitt_verify_axioms encodeStrh_eq
#trjitt_verify_axioms encodeLdrb_eq
#trjitt_verify_axioms encodeStrb_eq
#trjitt_verify_axioms encodeLdur64_eq
#trjitt_verify_axioms encodeStur64_eq
#trjitt_verify_axioms encodeStp64Pre_eq
#trjitt_verify_axioms encodeLdp64Post_eq
#trjitt_verify_axioms encodeStp64Signed_eq
#trjitt_verify_axioms encodeLdp64Signed_eq
#trjitt_verify_axioms encodeAndLowBits64_eq
#trjitt_verify_axioms encodeSxtw_eq
#trjitt_verify_axioms encodeUxth64_eq
#trjitt_verify_axioms encodeLslImm64_eq
#trjitt_verify_axioms encodeLsrImm64_eq
#trjitt_verify_axioms encodeAsrImm64_eq
#trjitt_verify_axioms encodeUbfx64_eq
#trjitt_verify_axioms encodeLslImm32_eq
#trjitt_verify_axioms encodeLsrImm32_eq
#trjitt_verify_axioms encodeAsrImm32_eq
#trjitt_verify_axioms encodeMovReg64_eq
#trjitt_verify_axioms encodeMovReg32_eq
#trjitt_verify_axioms encodeRorImm64_eq
#trjitt_verify_axioms encodeRorImm32_eq
#trjitt_verify_axioms encodeNegReg64_eq
#trjitt_verify_axioms encodeNegReg32_eq
#trjitt_verify_axioms encodeCmpReg64_eq
#trjitt_verify_axioms encodeCmpReg32_eq
#trjitt_verify_axioms encodeCmpImm64_eq
#trjitt_verify_axioms encodeTstReg64_eq
#trjitt_verify_axioms encodeTstReg32_eq
#trjitt_verify_axioms encodeMul64_eq
#trjitt_verify_axioms encodeMul32_eq

end Trjitt.Emit.Arm64Encoder
