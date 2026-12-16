import Trjitt.Decompile.Rules
import Trjitt.Ir.ByteFrame

/-!
# Path decompilation by symbolic execution

The command takes contiguous runs of relocated bytes in execution order.
It emits ordinary terms for the branch conditions and final snapshot, then
builds a proof by composing edges. The symbolic evaluator, choice of path
and optional zero specializations have no privileged status in the proof.
-/

namespace Trjitt.Decompile
open Sbpf

def entry (pc : Nat) (b : ByteArray) (sp : UInt64) : Snap :=
  ⟨pc, #[0, base, 0, 0, 0, 0, 0, 0, 0, 0, sp], b⟩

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

private def lit (n : Nat) : Term := Syntax.mkNumLit (toString n)

private def fromHex (s : String) : CommandElabM ByteArray := do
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

private def conjunction (xs : Array Term) : CommandElabM Term := do
  let mut t ← `(True)
  for x in xs.reverse do t ← `($x ∧ $t)
  return t

private def project (h : Term) (n : Nat) : CommandElabM Term := do
  let mut t := h
  for _ in [:n] do t ← `(($t).2)
  `(($t).1)

private def snapshot (pc : Nat) (regs : Array Term) (b : Term) : CommandElabM Term := do
  `(Snap.mk $(lit pc) #[$regs,*] $b)

private def alu (op : AluOp) (x y : Term) : CommandElabM Term := do
  match op with
  | .mov => return y
  | .add => `($x + $y)
  | .sub => `($x - $y)
  | .and => `($x &&& $y)
  | _ => throwError "unsupported ALU op {repr op}"

private def test (c : JmpCond) (x y : Term) : CommandElabM Term := do
  let x ← `(($x : UInt64))
  match c with
  | .eq => `($x == $y)
  | .ne => `($x != $y)
  | .gt => `(decide ($x > $y))
  | .lt => `(decide ($x < $y))
  | _ => throwError "unsupported jump {repr c}"

private def width (w : MemWidth) : CommandElabM Term := do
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

elab "#decompile " name:ident " zero " "[" zeros:num,* "]" " from "
    "[" spans:(num str),* "]" : command => do
  let mut slots : Array (Nat × ByteArray) := #[]
  for span in spans.getElems do
    let pc := span.raw[0].isNatLit?.get!
    let b ← fromHex span.raw[1].isStrLit?.get!
    for k in [:b.size / 8] do slots := slots.push (pc + k, b.extract (8*k) (8*k+8))
  if slots.isEmpty then throwError "empty path"
  let spec := zeros.getElems.map (·.getNat)
  for pc in spec do
    unless slots.any (·.1 == pc) do throwError "no instruction at {pc}"
  let codeName := mkIdent (name.getId.appendAfter "Code")
  let guardName := mkIdent (name.getId.appendAfter "Guard")
  let certName := mkIdent (name.getId.appendAfter "_returns")
  let mut buf ← `(b)
  let mut regs := (← `(0)) |> Array.replicate 11
  regs := (regs.set! 1 (← `(base))).set! 10 (← `(sp))
  let mut facts : Array Term := #[]
  let mut guards : Array Term := #[]
  let mut edges : Array Term := #[]
  let mut writes : Array (Nat × Nat) := #[]
  let mut size := 0
  let mut exitProof ← `(True)
  for k in [:slots.size] do
    let (pc, bytes) := slots[k]!
    let bs := bytes.data.map (fun x => lit x.toNat)
    let raw ← `(ByteArray.mk #[$bs,*])
    let .ok insn := decodeAt .v0 bytes 0 | throwError "invalid slot at {pc}"
    if spec.contains pc then
      unless insn matches .ldx .. do throwError "expected a load at {pc}"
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
      size := max size (i + w.bytes.toNat)
      let fit ← `(by
        dsimp only
        try simp only [writeBytesLE_size]
        exact Nat.le_trans (by decide) hsize)
      match insn with
      | .ldx .. =>
        -- Cancel independent stores in the generated expression. Each skipped
        -- store requires a proof about the complete byte range of the read.
        let skip := !writes.isEmpty && writes.all fun (lo, hi) => i + w.bytes.toNat ≤ lo || hi ≤ i
        let src ← if skip then `(b) else pure buf
        let val ← if w == .b8 then `(readU64LE $src $(lit i))
                  else `((ByteArray.get! $src $(lit i)).toUInt64)
        let mut eqProof ← `(rfl)
        let mut out := val
        if spec.contains pc then
          eqProof ← project (← `(hg)) guards.size
          guards := guards.push (← `($val = 0))
          out ← `(0)
        if skip then
          let lemmaName := if w == .b8 then mkIdent ``Ir.readU64LE_writeBytesLE_disjoint
                           else mkIdent ``Ir.writeBytesLE_get!_out
          eqProof ← `(by
            dsimp only [readInput]
            repeat rw [$lemmaName:ident _ _ _ _ _ (by decide)]
            all_goals exact $eqProof)
        regs := regs.set! d.toNat out
        edge ← `(loadAs (s := $s) (v := $out) (i := $(lit i)) $fetch rfl (by decide) $fit $eqProof)
      | .stx _ _ r _ =>
        writes := writes.push (i, i + w.bytes.toNat)
        buf ← `(writeBytesLE $buf $(lit i) $wi $(regs[r.toNat]!))
        edge ← `(store (s := $s) (i := $(lit i)) $fetch rfl (by decide) $fit)
      | _ => unreachable!
    | .jcc64Imm c d off _ | .jcc64Reg c d _ off =>
      let y := match insn with
        | .jcc64Imm _ _ _ x => lit (sext32To64 x).toNat
        | .jcc64Reg _ _ r _ => regs[r.toNat]!
        | _ => unreachable!
      let cond ← test c regs[d.toNat]! y
      unless next == pc + 1 || next == jumpTargetPc pc off do throwError "invalid branch at {pc}"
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
  elabCommand (← `(def $name (b : ByteArray) (sp : UInt64) : Snap := $final))
  elabCommand (← `(theorem $certName {p : VerifiedProgram} {text b : ByteArray} (sp : UInt64)
      (hd : Decoded p .v0 text false) (hc : $codeName text) (h : $guardName b) :
      Returns p (entry $(lit slots[0]!.1) b sp) $(lit slots.size) ($name b sp) := by
    have hsize := h.1
    have hg := h.2
    exact Path.exit $path $exitProof))

end Trjitt.Decompile
