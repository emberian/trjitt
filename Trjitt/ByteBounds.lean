/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.FastByteSlab

/-!
# Words of a byte array whose bounds are proved

As `ByteArray.uget` and `uset` of the core library, for 4 and 8 bytes, little endian. Each is by definition the checked function of `Trjitt.FastByteSlab` at the same place; the proof that
the word lies inside takes the place of its test (one load, or a test for a shared array and a store). A build without `NDEBUG` keeps the test as an assertion.
-/

set_option autoImplicit false

namespace Trjitt.FastByteSlab

/-- The 4 bytes at `off`. -/
@[extern "trjitt_ba_get_u32_le"]
def baGetU32LE (b : @& ByteArray) (off : USize) (_h : off.toNat + 4 ≤ b.size) : UInt32 := baReadU32LE b off.toNat

/-- The 8 bytes at `off`. -/
@[extern "trjitt_ba_get_u64_le"]
def baGetU64LE (b : @& ByteArray) (off : USize) (_h : off.toNat + 8 ≤ b.size) : UInt64 := baReadU64LE b off.toNat

/-- `b` with `v` in the 4 bytes at `off`. A shared array is copied first. -/
@[extern "trjitt_ba_set_u32_le"]
def baSetU32LE (b : ByteArray) (off : USize) (v : UInt32) (_h : off.toNat + 4 ≤ b.size) : ByteArray := baWriteU32LE b off.toNat v

/-- `b` with `v` in the 8 bytes at `off`. A shared array is copied first. -/
@[extern "trjitt_ba_set_u64_le"]
def baSetU64LE (b : ByteArray) (off : USize) (v : UInt64) (_h : off.toNat + 8 ≤ b.size) : ByteArray := baWriteU64LE b off.toNat v

theorem baGetU32LE_eq (b : ByteArray) (off : USize) (h : off.toNat + 4 ≤ b.size) : baGetU32LE b off h = baReadU32LE b off.toNat := rfl
theorem baGetU64LE_eq (b : ByteArray) (off : USize) (h : off.toNat + 8 ≤ b.size) : baGetU64LE b off h = baReadU64LE b off.toNat := rfl
theorem baSetU32LE_eq (b : ByteArray) (off : USize) (v : UInt32) (h : off.toNat + 4 ≤ b.size) : baSetU32LE b off v h = baWriteU32LE b off.toNat v := rfl
theorem baSetU64LE_eq (b : ByteArray) (off : USize) (v : UInt64) (h : off.toNat + 8 ≤ b.size) : baSetU64LE b off v h = baWriteU64LE b off.toNat v := rfl

@[simp] theorem baSetU32LE_size (b : ByteArray) (off : USize) (v : UInt32) (h : off.toNat + 4 ≤ b.size) : (baSetU32LE b off v h).size = b.size := baWriteU32LE_size ..
@[simp] theorem baSetU64LE_size (b : ByteArray) (off : USize) (v : UInt64) (h : off.toNat + 8 ≤ b.size) : (baSetU64LE b off v h).size = b.size := baWriteU64LE_size ..

end Trjitt.FastByteSlab
