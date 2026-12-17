import Trjitt.Sbpf

/-!
# Writing an sBPF program as an ELF64 shared object

`writeElf ver text rodata entryPc` lays out a section-less ELF64
little-endian shared object with program headers only:

| bytes | content |
|---|---|
| 0..64 | file header: `ET_DYN`, `e_machine = 247` (`EM_BPF`), `e_version = 1`, `e_flags` the sBPF version, `e_entry = 0x100000000 + 8 * entryPc`, `e_phoff = 64`, no section headers |
| 64.. | one `PT_LOAD` header per segment, 56 bytes each: read-only data first (`PF_R`, only when `rodata` is not empty), then the bytecode (`PF_X`) |
| after the headers | the read-only data, then the bytecode, with no gaps |

The bytecode is mapped at `0x100000000`; the read-only data at `0` for sBPF
v3 (`Version.lowerRodataVaddr`) and at `0x100000000` for v0 to v2. Each
segment has `p_vaddr = p_paddr` and `p_filesz = p_memsz`.

For sBPF v3 this is the layout `solana-sbpf` 0.28.0
(`Executable::load_with_strict_parser`, src/elf.rs) requires: the file-header
checks (identification bytes, `EM_BPF`, `e_phoff`, `e_ehsize`,
`e_phentsize`), the two expected program headers `(PF_R, 0)` and
`(PF_X, 0x100000000)` with the read-only one optional, offsets starting right
after the header table and contiguous, and an entry inside the bytecode. That
parser further requires each segment's size and offset to be a multiple of 8,
which holds when `text.size` and `rodata.size` are; this was checked by
reading that source, not by running it. For v0 to v2 the runtime uses its
section-based parser, which this file does not satisfy; those outputs are
read by trjitt's `parseElf` (the differential tests in `Trjitt.DiffFuzz`).
What is proved downstream (`Trjitt.Lcnf.compileToElf_sound`) is about
trjitt's `parseElf`, which `compileToElf` runs on the bytes it wrote.
-/

namespace Trjitt.Sbpf

/-- The ELF `e_flags` value that selects an sBPF version (inverse of `Version.ofFlags`). -/
def Version.toFlags : Version → UInt32
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

theorem Version.ofFlags_toFlags (v : Version) : Version.ofFlags v.toFlags = some v := by
  cases v <;> rfl

namespace ElfWrite

def pushU16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8

def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE b v.toUInt32) (v >>> 32).toUInt32

/-- One 56-byte `PT_LOAD` program header. -/
def pushLoadHeader (b : ByteArray) (flags : UInt32) (off vaddr size : UInt64) : ByteArray :=
  let b := pushU32LE b 1
  let b := pushU32LE b flags
  let b := pushU64LE b off
  let b := pushU64LE b vaddr
  let b := pushU64LE b vaddr
  let b := pushU64LE b size
  let b := pushU64LE b size
  pushU64LE b 8

end ElfWrite

open ElfWrite in
/-- The ELF64 shared object holding `text` as bytecode, `rodata` as read-only data and entry
    instruction `entryPc`, in the layout described in the module doc. -/
def writeElf (ver : Version) (text : ByteArray) (rodata : ByteArray := ByteArray.empty)
    (entryPc : Nat := 0) : ByteArray :=
  let hasRodata := !rodata.isEmpty
  let phnum : UInt16 := if hasRodata then 2 else 1
  let roFileOff : UInt64 := 64 + phnum.toUInt64 * 56
  let textFileOff : UInt64 := roFileOff + rodata.size.toUInt64
  let textVaddr : UInt64 := 0x100000000
  let roVaddr : UInt64 := if ver.lowerRodataVaddr then 0 else 0x100000000
  let out := ByteArray.emptyWithCapacity (textFileOff.toNat + text.size)
  let out := out.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46
  -- ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_NONE, ABI version 0, 7 bytes of padding
  let out := out.push 2 |>.push 1 |>.push 1 |>.push 0 |>.push 0
  let out := out.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0
  let out := pushU16LE out 3
  let out := pushU16LE out 247
  let out := pushU32LE out 1
  let out := pushU64LE out (textVaddr + (entryPc * 8).toUInt64)
  let out := pushU64LE out 64
  let out := pushU64LE out 0
  let out := pushU32LE out ver.toFlags
  let out := pushU16LE out 64
  let out := pushU16LE out 56
  let out := pushU16LE out phnum
  let out := pushU16LE out 0
  let out := pushU16LE out 0
  let out := pushU16LE out 0
  let out := if hasRodata then pushLoadHeader out 4 roFileOff roVaddr rodata.size.toUInt64 else out
  let out := pushLoadHeader out 1 textFileOff textVaddr text.size.toUInt64
  let out := if hasRodata then out ++ rodata else out
  out ++ text

end Trjitt.Sbpf
