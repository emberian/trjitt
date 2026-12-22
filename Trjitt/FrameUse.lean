import Trjitt.Sbpf

/-!
# What a program asks of the stack before entry (`Trjitt.FrameUse`)

Native code for the fixed-frame versions v0 and v3 reaches `[r10 + off]` with no bounds check.
`Trjitt.Ir.frameAccess_in_stack` proves those accesses stay in the stack when it covers every
frame (`Trjitt.Ir.StackCovers`). `frameUse` tells the host entry points what "every frame" is for
one program, so a leaf program can still run on a one-frame stack.
-/

namespace Trjitt.FrameUse

open Trjitt.Sbpf

/-- Some instruction names `r10`, so frame-relative accesses are possible. -/
def usesFrame : UInt32 := 1
/-- Some instruction calls inside the program, so frames below the entry frame are possible. -/
def callsInside : UInt32 := 2

/-- One pass over `text`. `anyCall` counts every `call` as internal: the host passes it when a
    function registry may turn a hash into an internal call. The second slot of `lddw` has a zero
    opcode and zero registers. -/
def scan (text : ByteArray) (anyCall : Bool) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let opc := text.get! off
    let regs := text.get! (off + 1)
    let acc := if regs &&& 15 == 10 || regs >>> 4 == 10 then acc ||| usesFrame else acc
    let acc :=
      if opc == 0x8d || (opc == 0x85 && (anyCall || regs >>> 4 == 1)) then acc ||| callsInside
      else acc
    if acc == usesFrame ||| callsInside then acc else scan text anyCall rem (off + 8) acc

/-- 0 for v1 and v2, whose stack accesses are all checked. -/
def frameUse (ver : Version) (text : ByteArray) (anyCall : Bool := false) : UInt32 :=
  if ver.manualStackFrameBump then 0 else scan text anyCall (text.size / 8) 0 0

@[export trjitt_frame_use]
def frameUseCAbi (ver : UInt32) (text : ByteArray) (anyCall : UInt8) : UInt32 :=
  match Version.ofFlags ver with
  | none => 0
  | some v => frameUse v text (anyCall != 0)

end Trjitt.FrameUse
