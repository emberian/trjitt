import Trjitt.Decompile.Layout
import Trjitt.Ir.ByteFrame

/-!
# Path decompilation by symbolic execution

The command takes contiguous runs of relocated bytes in execution order.
It emits ordinary terms for the branch conditions and final snapshot, then
builds a proof by composing edges. The symbolic evaluator, choice of path
and computed input addresses have no privileged status in the proof.
-/

namespace Trjitt.Decompile
open Sbpf

/-- The machine at a program's entry: r1 the input region, r10 the frame
    pointer `sp`, and r2 what the runtime passes there (the instruction-data
    address under `provide_instruction_data_offset_in_vm_r2`, zero before it). -/
def entry (pc : Nat) (b : ByteArray) (sp : UInt64) (r2 : UInt64 := 0) : Snap :=
  ⟨pc, #[0, base, r2, 0, 0, 0, 0, 0, 0, 0, sp], b⟩

/-- One eight-byte record from the relocated text. -/
def word (b : ByteArray) : RawWord := (readRawWord b 0).getD default

theorem loadAs {p : VerifiedProgram} {s : Snap} {w : MemWidth} {d r : Reg}
    {off : Int16} {i : Nat} {v : UInt64} (h : Fetch p s.pc (.ldx w d r off))
    (ha : addr s r off = base + UInt64.ofNat i) (bound : base.toNat + i < UInt64.size)
    (fit : i + w.bytes.toNat ≤ s.data.size) (hz : readInput s.data w i = v) :
    Edge p s (s.put d v) := by
  have he := load h ha bound fit
  rw [hz] at he
  exact he

open Lean Elab Command

def lit (n : Nat) : Term := Syntax.mkNumLit (toString n)

def fromHex (s : String) : CommandElabM ByteArray := do
  let mut b := ByteArray.empty
  let mut high := none
  for c in s.toList do
    if c.isWhitespace then continue
    let some i := "0123456789abcdef".toList.idxOf? c.toLower
      | throwError "invalid hex character '{c}'"
    match high with
    | none => high := some i
    | some j =>
      b := b.push (16 * j + i).toUInt8
      high := none
  unless high.isNone && b.size % 8 == 0 do throwError "expected whole sBPF slots"
  return b

def conjunction (xs : Array Term) : CommandElabM Term := do
  let mut t ← `(True)
  for x in xs.reverse do t ← `($x ∧ $t)
  return t

def project (h : Term) (n : Nat) : CommandElabM Term := do
  let mut t := h
  for _ in [:n] do t ← `(($t).2)
  `(($t).1)

def snapshot (pc : Nat) (regs : Array Term) (b : Term) : CommandElabM Term := do
  `(Snap.mk $(lit pc) #[$regs,*] $b)

def alu (op : AluOp) (x y : Term) : CommandElabM Term := do
  match op with
  | .mov => return y
  | .add => `($x + $y)
  | .sub => `($x - $y)
  | .and => `($x &&& $y)
  | _ => throwError "unsupported ALU op {repr op}"

def test (c : JmpCond) (x y : Term) : CommandElabM Term := do
  let x ← `(($x : UInt64))
  match c with
  | .eq => `($x == $y)
  | .ne => `($x != $y)
  | .gt => `(decide ($x > $y))
  | .lt => `(decide ($x < $y))
  | _ => throwError "unsupported jump {repr c}"

def width (w : MemWidth) : CommandElabM Term := do
  match w with
  | .b1 => `(MemWidth.b1)
  | .b8 => `(MemWidth.b8)
  | _ => throwError "unsupported width {repr w}"

/-- For the supported one-slot, PC-independent instructions only.
The proof checks the full decoder at the original PC as well. -/
def single (bytes : ByteArray) : Insn :=
  match decodeAt .v0 bytes 0 with
  | .ok i => i
  | .error _ => default

elab "#decompile " name:ident " from "
    "[" spans:(num str),* "]" : command => do
  let mut slots : Array (Nat × ByteArray) := #[]
  for span in spans.getElems do
    let pc := span.raw[0].isNatLit?.get!
    let b ← fromHex span.raw[1].isStrLit?.get!
    for k in [:b.size / 8] do slots := slots.push (pc + k, b.extract (8*k) (8*k+8))
  if slots.isEmpty then throwError "empty path"
  let codeName := mkIdent (name.getId.appendAfter "Code")
  let guardName := mkIdent (name.getId.appendAfter "Guard")
  let certName := mkIdent (name.getId.appendAfter "_returns")
  let mut buf ← `(b)
  let mut regs := (← `(0)) |> Array.replicate 11
  regs := ((regs.set! 1 (← `(base))).set! 2 (← `(r2))).set! 10 (← `(sp))
  let mut facts : Array Term := #[]
  let mut guards : Array Term := #[]
  let mut edges : Array Term := #[]
  let mut writes : Array (Nat × Nat) := #[]
  let mut staticWrites := true
  let mut size := 0
  let mut exitProof ← `(True)
  for k in [:slots.size] do
    let (pc, bytes) := slots[k]!
    let bs := bytes.data.map (fun x => lit x.toNat)
    let raw ← `(ByteArray.mk #[$bs,*])
    let .ok insn := decodeAt .v0 bytes 0 | throwError "invalid slot at {pc}"
    let s ← snapshot pc regs buf
    let eq ← `(readRawWord text $(lit pc) = some (word $raw))
    facts := facts.push eq
    let hw ← project (← `(hc)) k
    let fetch ← `(show Fetch p $(lit pc) (single $raw) from
      hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw)]; rfl))
    let last := k + 1 == slots.size
    let next := if last then pc else slots[k+1]!.1
    let mut edge ← `(True)
    match insn with
    | .exit =>
      unless last do throwError "early exit at {pc}"
      exitProof := fetch
      continue
    | .alu64Imm op d imm =>
      let y ← alu op regs[d.toNat]! (lit (sext32To64 imm).toNat)
      regs := regs.set! d.toNat y
      edge ← `(aluI (s := $s) (v := $y) $fetch rfl)
    | .alu64Reg op d r =>
      let y ← alu op regs[d.toNat]! regs[r.toNat]!
      regs := regs.set! d.toNat y
      edge ← `(aluR (s := $s) (v := $y) $fetch rfl)
    | .ldx w d _ off | .stx w d _ off =>
      if off < 0 then throwError "expected nonnegative input offset at {pc}"
      let i := off.toInt.toNat
      let wi ← width w
      let ptr := match insn with
        | .ldx _ _ r _ | .stx _ r .. => regs[r.toNat]!
        | _ => unreachable!
      if ptr.raw == (← `(sp)).raw then throwError "stack access at {pc} needs the component compiler"
      let fixed := ptr.raw == (← `(base)).raw
      let mut pos := lit i
      let mut ha ← `(rfl)
      let mut bound ← `(by decide)
      let mut fit ← `(by
        dsimp only
        try simp only [writeBytesLE_size]
        exact Nat.le_trans (by decide) hsize)
      if fixed then
        size := max size (i + w.bytes.toNat)
      else
        pos ← `(offset $ptr $(lit i))
        ha ← `(offset_addr $ptr $(lit i))
        let h ← project (← `(hg)) guards.size
        guards := guards.push (← `(base.toNat + $pos < UInt64.size ∧
          $pos + $(lit w.bytes.toNat) ≤ b.size))
        bound ← `(($h).1)
        fit ← `(by
          dsimp only
          try simp only [writeBytesLE_size]
          exact ($h).2)
      match insn with
      | .ldx .. =>
        -- Cancel independent stores in the generated expression. Each skipped
        -- store requires a proof about the complete byte range of the read.
        let skip := fixed && staticWrites && !writes.isEmpty && writes.all fun (lo, hi) => i + w.bytes.toNat ≤ lo || hi ≤ i
        let src ← if skip then `(b) else pure buf
        let val ← if w == .b8 then `(readU64LE $src $pos)
                  else `((ByteArray.get! $src $pos).toUInt64)
        let mut eqProof ← `(rfl)
        if skip then
          let lemmaName := if w == .b8 then mkIdent ``Ir.readU64LE_writeBytesLE_disjoint
                           else mkIdent ``Ir.writeBytesLE_get!_out
          eqProof ← `(by
            dsimp only [readInput]
            repeat rw [$lemmaName:ident _ _ _ _ _ (by decide)]
            all_goals exact $eqProof)
        regs := regs.set! d.toNat val
        edge ← `(loadAs (s := $s) (v := $val) (i := $pos) $fetch $ha $bound $fit $eqProof)
      | .stx _ _ r _ =>
        staticWrites := staticWrites && fixed
        writes := writes.push (i, i + w.bytes.toNat)
        buf ← `(writeBytesLE $buf $pos $wi $(regs[r.toNat]!))
        edge ← `(store (s := $s) (i := $pos) $fetch $ha $bound $fit)
      | _ => unreachable!
    | .jcc64Imm c d off _ | .jcc64Reg c d _ off =>
      let y := match insn with
        | .jcc64Imm _ _ _ x => lit (sext32To64 x).toNat
        | .jcc64Reg _ _ r _ => regs[r.toNat]!
        | _ => unreachable!
      let cond ← test c regs[d.toNat]! y
      unless next == pc + 1 || next == jumpTargetPc pc off do throwError "invalid branch at {pc}"
      if pc + 1 == jumpTargetPc pc off then
        match insn with
        | .jcc64Imm .. => edge ← `(neutralI (s := $s) $fetch rfl)
        | _ => edge ← `(neutralR (s := $s) $fetch rfl)
      else
        let taken ← if next == jumpTargetPc pc off then `(true) else `(false)
        let proof ← project (← `(hg)) guards.size
        guards := guards.push (← `($cond = $taken))
        match insn with
        | .jcc64Imm .. => edge ← `(branchI (s := $s) (taken := $taken) $fetch $proof)
        | _ => edge ← `(branchR (s := $s) (taken := $taken) $fetch $proof)
    | _ => throwError "unsupported instruction at {pc}: {repr insn}"
    if last then throwError "expected a final exit"
    unless insn.isBlockTerminator || pc + 1 == next do throwError "invalid successor of {pc}"
    let t ← snapshot next regs buf
    edges := edges.push (← `(let e := $edge; show Edge p $s $t from e))
  let final ← snapshot slots.back!.1 regs buf
  let mut path ← `(Path.done p $final)
  for e in edges.reverse do path ← `(Edge.cons $e $path)
  let code ← conjunction facts
  let cond ← conjunction guards
  elabCommand (← `(def $codeName (text : ByteArray) : Prop := $code))
  elabCommand (← `(def $guardName (b : ByteArray) : Prop := $(lit size) ≤ b.size ∧ $cond))
  elabCommand (← `(instance (t : ByteArray) : Decidable ($codeName t) := by
    unfold $codeName:ident
    infer_instance))
  elabCommand (← `(instance (b : ByteArray) : Decidable ($guardName b) := by
    unfold $guardName:ident
    infer_instance))
  elabCommand (← `(def $name (b : ByteArray) (sp : UInt64) (r2 : UInt64 := 0) : Snap := $final))
  elabCommand (← `(theorem $certName {p : VerifiedProgram} {text b : ByteArray} (sp : UInt64)
      {r2 : UInt64} (hd : Decoded p .v0 text false) (hc : $codeName text) (h : $guardName b) :
      Returns p (entry $(lit slots[0]!.1) b sp r2) $(lit slots.size) ($name b sp r2) := by
    have hsize := h.1
    have hg := h.2
    exact Path.exit $path $exitProof))

end Trjitt.Decompile
