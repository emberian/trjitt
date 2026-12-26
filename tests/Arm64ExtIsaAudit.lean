import Trjitt.Backend.Arm64IsaAuditSound

/-! Replay each Linux signal frame in the production ARM64 semantics. -/
open Trjitt.Backend.Arm64IsaAuditSound Trjitt.Backend.Arm64ExtStepper

private def u64 (b : ByteArray) (p : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [0:8] do
    v := v ||| (b[p+j]!.toNat <<< (8*j))
  return v

private def check (b : ByteArray) (k : Nat) : IO Unit := do
  let off := k * 696
  let tag := u64 b off
  let op := tag % 128
  let illegal := tag ≥ 128
  let word := BitVec.ofNat 32 (u64 b (off+8))
  let base := BitVec.ofNat 64 (u64 b (off+16))
  let pre := off + 24
  let post := pre + 336
  let pc := BitVec.ofNat 64 (u64 b (pre+256))
  let f := u64 b (pre+264)
  let flag := fun j => BitVec.ofNat 1 (f >>> j)
  let s : ArmState := ⟨fun i => BitVec.ofNat 64 (u64 b (pre + i.toNat*8)), fun _ => 0, pc,
    ⟨flag 31, flag 30, flag 29, flag 28⟩, fun a =>
      let j := (a-base).toNat
      if j < 64 then b[pre+272+j]!.toBitVec else 0, [(pc, word)], .None⟩
  let err := fun (msg : String) => IO.userError s!"record {k}, op {op}, 0x{word.toHex}: {msg}"
  let (mask, value) := patterns[op]!
  if illegal then
    unless (op == 3 || op == 4) && (word &&& 0xffe08000) == (value &&& 0xffe08000) &&
        word.extractLsb' 10 5 != 31 do
      throw (err "unexpected SIGILL")
  else if word &&& mask != value then
    throw (err "opcode outside audited mask")
  let t ← match branch? s with
    | some result => do
      if op < 13 then throw (err "unexpected register branch")
      pure result
    | none => do
      if op ≥ 13 then throw (err "missing register branch")
      pure (stepi_arm64_ext s)
  match r .ERR t with
  | .None => if illegal then throw (err "Lean accepted SIGILL")
  | .Unimplemented _ => unless illegal do throw (err "unimplemented")
  | other => throw (err (reprStr other))
  let compare := fun (name : String) (got expected : Nat) => do
    if got != expected then throw (err s!"{name} Lean {got}, QEMU {expected}")
  for i in [0:32] do
    let got := (r (.GPR (BitVec.ofNat 5 i)) t).toNat
    let expected := u64 b (post + i*8)
    if got != expected then compare (if i == 31 then "SP" else s!"X{i}") got expected
  compare "PC" (r .PC t).toNat (u64 b (post+256))
  let p := read_pstate t
  compare "NZCV" ((p.n ++ p.z ++ p.c ++ p.v).toNat <<< 28) (u64 b (post+264))
  for i in [0:64] do
    let got := (t.mem (base + BitVec.ofNat 64 i)).toNat
    let expected := b[post+272+i]!.toNat
    if got != expected then compare s!"memory[{i}]" got expected

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "supply QEMU trace path")
  let b ← IO.FS.readBinFile file
  unless b.size == 99358 * 696 do throw (IO.userError s!"wrong trace length {b.size}")
  let mut counts := Array.replicate 15 0
  let mut bad := 0
  for k in [0:b.size/696] do
    let tag := u64 b (k*696)
    if tag % 128 ≥ 15 then throw (IO.userError "bad tag")
    counts := counts.modify (tag % 128) (· + 1)
    if tag ≥ 128 then bad := bad + 1
    check b k
  unless counts == #[2368,2368,5536,1215,1215,2880,16384,16384,8192,8192,1184,16528,16528,192,192]
      && bad == 62 do throw (IO.userError s!"incomplete trace {counts}, SIGILL {bad}")
  IO.println s!"PASS {b.size/696} single steps ({bad} rejected encodings). X0-X30, SP, PC, NZCV, 64 memory bytes."
