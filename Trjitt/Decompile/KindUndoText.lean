-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Sbpf

/-!
# The program that takes back what a graph's code did

One fixed text for every graph. `r1` is the end of the journal, `r2` its start.
```
0  jeq r1, r2, 9      3  jeq r3, 0, 0       6  jeq r4, r5, 0       9   mov64 r0, 1
1  add64 r1, -16      4  ldxdw r4, [r1+8]   7  stxdw [r3], r4      10  exit
2  ldxdw r3, [r1]     5  ldxdw r5, [r3]     8  ja 0
```
-/

namespace Trjitt.Decompile.Kind
open Sbpf

def undoText : ByteArray := ⟨#[
  0x1d, 0x21, 8, 0, 0, 0, 0, 0,  0x07, 0x01, 0, 0, 0xf0, 0xff, 0xff, 0xff,  0x79, 0x13, 0, 0, 0, 0, 0, 0,  0x15, 0x03, 0xfc, 0xff, 0, 0, 0, 0,
  0x79, 0x14, 8, 0, 0, 0, 0, 0,  0x79, 0x35, 0, 0, 0, 0, 0, 0,  0x1d, 0x54, 0xf9, 0xff, 0, 0, 0, 0,  0x7b, 0x43, 0, 0, 0, 0, 0, 0,
  0x05, 0, 0xf7, 0xff, 0, 0, 0, 0,  0xb7, 0, 0, 0, 1, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem undo_accepted : (verifyProgramWithConfig .v0 undoText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def undoProg : VerifiedProgram := (verifyProgramWithConfig .v0 undoText 0 (.forVersion .v0)).toOption.get undo_accepted

end Trjitt.Decompile.Kind
