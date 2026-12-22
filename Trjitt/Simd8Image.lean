import Trjitt.ElfReloc
import Trjitt.Backend.X64Simd8Emit

/-!
Offline image builder for the native 8-lane backend.

    lake exe trjitt-simd8-image PROGRAM.so OUT.img OUT.rodata

writes the `X64Simd8Emit.compile` image and the relocated read-only data, and prints the sBPF
version, entry pc and rodata address. `tests/simd8_conformance.c` built with `-DS8_IMAGE_DIR`
loads these files, so the runtime can be exercised without the shared library.
-/

open Trjitt Trjitt.Sbpf

def main (args : List String) : IO UInt32 := do
  match args with
  | [elfPath, imgPath, roPath] =>
    let elf ← IO.FS.readBinFile elfPath
    match Trjitt.ElfReloc.loadRelocatedElf elf with
    | .error msg => IO.eprintln s!"elf: {msg}"; return 1
    | .ok rel =>
      match Version.ofFlags rel.eFlags with
      | none => IO.eprintln "unknown sBPF version"; return 1
      | some ver =>
        match verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } with
        | .error _ => IO.eprintln "verifier rejected the program"; return 1
        | .ok p =>
          let t0 ← IO.monoMsNow
          let img := Trjitt.Backend.X64Simd8Emit.compile p
          let t1 ← IO.monoMsNow
          IO.FS.writeBinFile imgPath img
          IO.FS.writeBinFile roPath rel.rodata
          let roVaddr := if ver.lowerRodataVaddr then 0 else rel.rodataVaddr
          IO.println s!"version={rel.eFlags} entry_pc={rel.entryPc} rodata_vaddr={roVaddr} slots={p.numSlots} blocks={p.blocks.size} image_bytes={img.size} compile_ms={t1 - t0}"
          return 0
  | _ =>
    IO.eprintln "usage: Simd8Image PROGRAM.so OUT.img OUT.rodata"
    return 2
