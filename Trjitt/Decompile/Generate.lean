import Trjitt.Decompile.Layout
import Trjitt.Decompile.Memory
import Trjitt.Ir.ByteFrame

/-!
# Path decompilation by symbolic execution

The command takes contiguous runs of relocated bytes in execution order.
It emits ordinary terms for the branch conditions and final snapshot, then
builds a proof by composing edges. The symbolic evaluator, choice of path
and computed input addresses have no privileged status in the proof.

A snapshot does not name the stack. Eight-byte stores and loads at a fixed
displacement from the frame pointer `sp` are spills: the path keeps the frame
it started with plus the list of spills, and a load reads back the latest
spill to its slot. Such a path holds for every frame whose stack contains the
slots in its first frame, and it ends in that frame with the spills applied.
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

/-! ## Spill slots in the first stack frame -/

/-- An eight-byte slot at `a` inside the first frame of the stack of `f`, where
the flat and the gapped address translations agree. -/
def Slot (cfg : AgaveConfig) (f : VmState) (a : UInt64) : Prop :=
  f.mem.stack.vaddr ≤ a ∧ f.mem.stack.writable = true ∧
    (a - f.mem.stack.vaddr).toNat + 8 ≤ f.mem.stack.data.size ∧
    (cfg.stackFrameSize = 0 ∨ (a - f.mem.stack.vaddr).toNat + 8 ≤ cfg.stackFrameSize)

instance (cfg : AgaveConfig) (f : VmState) (a : UInt64) : Decidable (Slot cfg f a) := by
  unfold Slot; infer_instance

/-- `f` after an eight-byte store of `v` at stack address `a`. -/
def poke (f : VmState) (a v : UInt64) : VmState :=
  { f with mem := { f.mem with stack := { f.mem.stack with
      data := writeBytesLE f.mem.stack.data (a - f.mem.stack.vaddr).toNat .b8 v } } }

/-- Spills as displacements from the frame pointer `sp`, the latest first. -/
def pokes (f : VmState) (sp : UInt64) : List (UInt64 × UInt64) → VmState
  | [] => f
  | (k, v) :: ws => poke (pokes f sp ws) (sp + k) v

def SpillApart (k k' : UInt64) : Prop := 8 ≤ (k - k').toNat ∧ 8 ≤ (k' - k).toNat

instance (k k' : UInt64) : Decidable (SpillApart k k') := by unfold SpillApart; infer_instance

/-- The value the latest spill to slot `k` left there, if every later spill is apart. -/
def spillLookup (k : UInt64) : List (UInt64 × UInt64) → Option UInt64
  | [] => none
  | (k', v) :: ws => if k' = k then some v else if SpillApart k k' then spillLookup k ws else none

theorem poke_stack (f : VmState) (a v : UInt64) : (poke f a v).mem.stack =
    { f.mem.stack with data := writeBytesLE f.mem.stack.data (a - f.mem.stack.vaddr).toNat .b8 v } :=
  rfl

@[simp] theorem poke_vaddr (f : VmState) (a v : UInt64) :
    (poke f a v).mem.stack.vaddr = f.mem.stack.vaddr := by unfold poke; rfl
@[simp] theorem poke_writable (f : VmState) (a v : UInt64) :
    (poke f a v).mem.stack.writable = f.mem.stack.writable := by unfold poke; rfl
@[simp] theorem poke_size (f : VmState) (a v : UInt64) :
    (poke f a v).mem.stack.data.size = f.mem.stack.data.size := by
  dsimp only [poke]; exact writeBytesLE_size ..

theorem pokes_cons (f : VmState) (sp k v : UInt64) (ws : List (UInt64 × UInt64)) :
    pokes f sp ((k, v) :: ws) = poke (pokes f sp ws) (sp + k) v := rfl

theorem pokes_stack (f : VmState) (sp : UInt64) (ws : List (UInt64 × UInt64)) :
    (pokes f sp ws).mem.stack.vaddr = f.mem.stack.vaddr ∧
    (pokes f sp ws).mem.stack.writable = f.mem.stack.writable ∧
    (pokes f sp ws).mem.stack.data.size = f.mem.stack.data.size := by
  induction ws with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x ws ih =>
    obtain ⟨k, v⟩ := x
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [pokes_cons, poke_vaddr, poke_writable, poke_size]
    exact ⟨h₁, h₂, h₃⟩

theorem Slot.pokes {cfg : AgaveConfig} {f : VmState} {a : UInt64} (h : Slot cfg f a)
    (sp : UInt64) (ws : List (UInt64 × UInt64)) : Slot cfg (pokes f sp ws) a := by
  obtain ⟨h₁, h₂, h₃⟩ := pokes_stack f sp ws
  unfold Slot
  rw [h₁, h₂, h₃]
  exact h

theorem StackBelow.pokes {f : VmState} (h : StackBelow f) (sp : UInt64)
    (ws : List (UInt64 × UInt64)) : StackBelow (Decompile.pokes f sp ws) := by
  obtain ⟨h₁, -, h₃⟩ := pokes_stack f sp ws
  unfold StackBelow
  rw [h₁, h₃]
  exact h

theorem Slot.offsets {cfg : AgaveConfig} {f : VmState} {a : UInt64} (h : Slot cfg f a) :
    f.mem.stack.offsetOf a 8 = some (a - f.mem.stack.vaddr).toNat ∧
    f.mem.stack.offsetOfGapped cfg.stackFrameSize a 8 = some (a - f.mem.stack.vaddr).toNat := by
  obtain ⟨h₁, -, h₃, h₄⟩ := h
  have e : f.mem.stack.offsetOf a 8 = some (a - f.mem.stack.vaddr).toNat := by
    simp only [MemRegion.offsetOf, h₁, show UInt64.toNat 8 = 8 from rfl, h₃, ite_true]
  refine ⟨e, ?_⟩
  unfold MemRegion.offsetOfGapped
  split
  · exact e
  · rename_i hz
    have h₄ := h₄.resolve_left (by simpa using hz)
    have hd : (a - f.mem.stack.vaddr).toNat / cfg.stackFrameSize = 0 := Nat.div_eq_of_lt (by omega)
    have hm : (a - f.mem.stack.vaddr).toNat % cfg.stackFrameSize = (a - f.mem.stack.vaddr).toNat :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hd, hm, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add,
      show UInt64.toNat 8 = 8 from rfl, h₃]
    simp only [gt_iff_lt, Nat.not_lt.mpr h₄]
    rfl

private theorem nonpositive {cu : Int64} (h : 0 < cu) : ¬cu ≤ 0 :=
  fun hl => Int.not_le_of_gt (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp hl)

variable {p : VerifiedProgram} {s : Snap} {d r : Reg} {off : Int16} {a : UInt64}

theorem spill (h : Fetch p s.pc (.stx .b8 d r off)) (ha : addr s d off = a)
    (sys : SyscallHandler) {f : VmState} {cu : Int64} (slot : Slot p.cfg f a) (hc : 0 < cu) :
    stepInsn p sys (s.vm f cu) =
      .cont ({ s with pc := s.pc + 1 }.vm (poke f a (s.get r)) (cu - 1)) := by
  obtain ⟨e₁, e₂⟩ := slot.offsets
  have hw := slot.2.1
  let m := (s.vm f cu).mem
  have hl : m.storeWithCfg p.cfg .b8 a (s.get r) =
      some ({ s with pc := s.pc + 1 }.vm (poke f a (s.get r)) (cu - 1)).mem := by
    cases g : p.cfg.enableStackFrameGaps <;>
      simp only [GuestMem.storeWithCfg, g, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, GuestMem.store, m, Snap.vm, MemWidth.bytes, e₁, e₂, hw] <;>
      simp only [poke, hw]
  dsimp only [m, Snap.vm] at hl ⊢
  unfold Snap.get at hl
  rw [stepInsn, ite_eq_right (nonpositive hc), ite_eq_right (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at ha
  rw [ha, hl]
  simp only [poke, Snap.get]

theorem reload (h : Fetch p s.pc (.ldx .b8 d r off)) (ha : addr s r off = a)
    (sys : SyscallHandler) {f : VmState} {cu : Int64} (slot : Slot p.cfg f a) (hc : 0 < cu) :
    stepInsn p sys (s.vm f cu) =
      .cont ((s.put d (readU64LE f.mem.stack.data (a - f.mem.stack.vaddr).toNat)).vm f (cu - 1)) := by
  obtain ⟨e₁, e₂⟩ := slot.offsets
  let m := (s.vm f cu).mem
  have hl : m.loadWithCfg p.cfg .b8 a =
      some (readU64LE f.mem.stack.data (a - f.mem.stack.vaddr).toNat) := by
    cases g : p.cfg.enableStackFrameGaps <;>
      simp only [GuestMem.loadWithCfg, g, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, GuestMem.load, m, Snap.vm, MemWidth.bytes, e₁, e₂]
  dsimp only [m, Snap.vm] at hl ⊢
  rw [stepInsn, ite_eq_right (nonpositive hc), ite_eq_right (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at ha
  rw [ha, hl]
  rfl

theorem read_pokes {f : VmState} {sp k v : UInt64} :
    ∀ {ws : List (UInt64 × UInt64)}, spillLookup k ws = some v →
      (sp + k - f.mem.stack.vaddr).toNat + 8 ≤ f.mem.stack.data.size →
      readU64LE (pokes f sp ws).mem.stack.data (sp + k - f.mem.stack.vaddr).toNat = v
  | [], h, _ => by cases h
  | (k', v') :: ws, h, hs => by
    obtain ⟨h₁, -, h₃⟩ := pokes_stack f sp ws
    change readU64LE (writeBytesLE (pokes f sp ws).mem.stack.data
      (sp + k' - (pokes f sp ws).mem.stack.vaddr).toNat .b8 v') _ = v
    rw [h₁]
    unfold spillLookup at h
    by_cases e : k' = k
    · simp only [e, ↓reduceIte] at h
      cases h
      subst e
      exact read64_write64 _ _ _ (by rw [h₃]; exact hs)
    · simp only [e, ↓reduceIte] at h
      split at h
      · rename_i hap
        obtain ⟨x, y⟩ := hap
        rw [Ir.readU64LE_writeBytesLE_disjoint]
        · exact read_pokes h hs
        · have := sp.toNat_lt_size
          have := k.toNat_lt_size
          have := k'.toNat_lt_size
          have := f.mem.stack.vaddr.toNat_lt_size
          simp only [UInt64.toNat_sub, UInt64.toNat_add, MemWidth.bytes] at x y ⊢
          change _ + 8 ≤ _ ∨ _
          simp only [UInt64.size] at *
          omega
      · cases h

/-- One step from `s` with the spills `ws` applied to the frame to `t` with `ws'`. -/
def StackStep (p : VerifiedProgram) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (ws : List (UInt64 × UInt64)) (t : Snap) (ws' : List (UInt64 × UInt64)) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64), StackBelow f →
    (∀ k ∈ ks, Slot p.cfg f (sp + k)) → 0 < cu →
    stepInsn p sys (s.vm (pokes f sp ws) cu) = .cont (t.vm (pokes f sp ws') (cu - 1))

/-- `n` steps from `s` with the spills `ws` to `t` with `ws'`, for every frame whose
stack holds the slots `ks` below the frame pointer `sp`. -/
def StackPath (p : VerifiedProgram) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (ws : List (UInt64 × UInt64)) (n : Nat) (t : Snap)
    (ws' : List (UInt64 × UInt64)) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), StackBelow f →
    (∀ k ∈ ks, Slot p.cfg f (sp + k)) → (n : Int) ≤ cu.toInt →
    runFuel p sys (fuel + n) (s.vm (pokes f sp ws) cu) =
      runFuel p sys fuel (t.vm (pokes f sp ws') (cu - Int64.ofInt n))

/-- A successful exit after `n` instructions, leaving the frame with the spills `ws`. -/
def StackReturns (p : VerifiedProgram) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (n : Nat) (t : Snap) (ws : List (UInt64 × UInt64)) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), StackBelow f →
    (∀ k ∈ ks, Slot p.cfg f (sp + k)) → (n : Int) ≤ cu.toInt →
    runFuel p sys (fuel + n) (s.vm f cu) = .halt .ok (t.vm (pokes f sp ws) (cu - Int64.ofInt n))

variable {sp : UInt64} {ks : List UInt64} {t u : Snap} {ws ws' ws'' : List (UInt64 × UInt64)}
  {n : Nat} {k v : UInt64}

theorem Edge.step (e : Edge p s t) : StackStep p sp ks s ws t ws :=
  fun sys _ cu hf _ hc => e sys _ cu (hf.pokes sp ws) hc

theorem spillStep (h : Fetch p s.pc (.stx .b8 d r off)) (ha : addr s d off = sp + k)
    (hv : s.get r = v) (hk : k ∈ ks) :
    StackStep p sp ks s ws { s with pc := s.pc + 1 } ((k, v) :: ws) := by
  intro sys _ cu _ hs hc
  rw [spill h ha sys ((hs k hk).pokes sp ws) hc, hv, pokes_cons]

theorem reloadStep (h : Fetch p s.pc (.ldx .b8 d r off)) (ha : addr s r off = sp + k)
    (hk : k ∈ ks) (hv : spillLookup k ws = some v) :
    StackStep p sp ks s ws (s.put d v) ws := by
  intro sys f cu _ hs hc
  have slot := (hs k hk).pokes sp ws
  rw [reload h ha sys slot hc, (pokes_stack f sp ws).1, read_pokes hv (hs k hk).2.2.1]

theorem StackPath.done (p : VerifiedProgram) (sp : UInt64) (ks : List UInt64) (s : Snap)
    (ws : List (UInt64 × UInt64)) : StackPath p sp ks s ws 0 s ws := by
  intro sys f cu fuel _ _ _
  simp [show Int64.ofInt 0 = 0 from rfl]

private theorem charge {cu : Int64} (h : ((n + 1 : Nat) : Int) ≤ cu.toInt) :
    0 < cu ∧ (n : Int) ≤ (cu - 1).toInt ∧
      cu - 1 - Int64.ofInt n = cu - Int64.ofInt (n + 1 : Nat) := by
  have hl := cu.toInt_lt
  refine ⟨Int64.lt_iff_toInt_lt.mpr (by change (0 : Int) < _; omega), ?_, ?_⟩
  · rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · rw [Int64.sub_sub, Int64.add_comm, Int.natCast_add, Int64.ofInt_add]
    rfl

theorem StackStep.cons (e : StackStep p sp ks s ws t ws')
    (rest : StackPath p sp ks t ws' n u ws'') : StackPath p sp ks s ws (n + 1) u ws'' := by
  intro sys f cu fuel hf hs hc
  obtain ⟨hp, hn, he⟩ := charge hc
  rw [← Nat.add_assoc, runFuel, e sys f cu hf hs hp, ← he]
  exact rest sys f (cu - 1) fuel hf hs hn

theorem StackPath.exit (path : StackPath p sp ks s [] n t ws) (h : Fetch p t.pc .exit) :
    StackReturns p sp ks s (n + 1) t ws := by
  intro sys f cu fuel hf hs hc
  have hn : (n : Int) ≤ cu.toInt := by omega
  have hl := cu.toInt_lt
  have hcast : (Int64.ofInt n).toInt = n := by
    rw [Int64.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega
  have hr : (1 : Int) ≤ (cu - Int64.ofInt n).toInt := by
    rw [Int64.toInt_sub, hcast, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have last := Path.exit (Path.done p t) h sys (pokes f sp ws) (cu - Int64.ofInt n) fuel
    (hf.pokes sp ws) (by simpa using hr)
  have first := path sys f cu (fuel + 1) hf hs hn
  change runFuel p sys (fuel + 1 + n) (s.vm f cu) = _ at first
  rw [Nat.add_comm n, ← Nat.add_assoc, first]
  change runFuel p sys (fuel + (0 + 1)) _ = _ at last
  rw [Nat.zero_add] at last
  rw [last, Int64.sub_sub, Int.natCast_add, Int64.ofInt_add, Int64.add_comm]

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

/-- The value a stack load at displacement `k` reads back, as `spillLookup` computes it. -/
def spilled (k : UInt64) : List (UInt64 × Term) → Option Term
  | [] => none
  | (k', v) :: ws =>
    if k' == k then some v
    else if 8 ≤ (k - k').toNat ∧ 8 ≤ (k' - k).toNat then spilled k ws else none

def slotKey (k : UInt64) : CommandElabM Term := `(($(lit k.toNat) : UInt64))

def spillList (ws : List (UInt64 × Term)) : CommandElabM Term := do
  let items ← ws.toArray.mapM fun (k, v) => do `(($(← slotKey k), $v))
  `([$items,*])

/-- For the supported PC-independent instructions only; `lddw` takes both of its slots.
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
    let mut k := 0
    while k < b.size / 8 do
      -- `lddw` is one step over two slots; a trace that shows only the first one is refused below.
      let n := if b.get! (8*k) == 0x18 then 2 else 1
      slots := slots.push (pc + k, b.extract (8*k) (8*(k+n)))
      k := k + n
  if slots.isEmpty then throwError "empty path"
  let codeName := mkIdent (name.getId.appendAfter "Code")
  let guardName := mkIdent (name.getId.appendAfter "Guard")
  let certName := mkIdent (name.getId.appendAfter "_returns")
  let mut buf ← `(b)
  let mut regs := (← `(0)) |> Array.replicate 11
  regs := ((regs.set! 1 (← `(base))).set! 2 (← `(r2))).set! 10 (← `(sp))
  let mut facts : Array Term := #[]
  let mut guards : Array Term := #[]
  let mut edges : Array (Term × Option (Term × Term) × Term × Term) := #[]
  let mut slotKeys : Array UInt64 := #[]
  let mut spills : List (UInt64 × Term) := []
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
    let hw ← project (← `(hc)) facts.size
    facts := facts.push (← `(readRawWord text $(lit pc) = some (word $raw)))
    let fetch ← if bytes.size == 16 then do
        let hw2 ← project (← `(hc)) facts.size
        let hi := (bs.extract 8 16)
        facts := facts.push (← `(readRawWord text $(lit (pc + 1)) = some (word (ByteArray.mk #[$hi,*]))))
        `(show Fetch p $(lit pc) (single $raw) from
          hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw), ($hw2)]; rfl))
      else
        `(show Fetch p $(lit pc) (single $raw) from
          hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw)]; rfl))
    let last := k + 1 == slots.size
    let next := if last then pc else slots[k+1]!.1
    let mut edge ← `(True)
    let mut frame : Option (Term × Term) := none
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
    | .lddw d v =>
      regs := regs.set! d.toNat (lit v.toNat)
      edge ← `(wide (s := $s) $fetch)
    | .ja off =>
      unless next == jumpTargetPc pc off do throwError "invalid jump at {pc}"
      edge ← `(jump (s := $s) $fetch)
    | .ldx w d _ off | .stx w d _ off =>
      let ptr := match insn with
        | .ldx _ _ r _ | .stx _ r .. => regs[r.toNat]!
        | _ => unreachable!
      if ptr.raw == (← `(sp)).raw then
        unless w == .b8 do throwError "stack access at {pc} is not an eight-byte slot"
        let slot := (Int64.ofInt off.toInt).toUInt64
        unless slotKeys.contains slot do slotKeys := slotKeys.push slot
        let before ← spillList spills
        match insn with
        | .stx _ _ r _ =>
          spills := (slot, regs[r.toNat]!) :: spills
          edge ← `(spillStep (s := $s) (k := $(← slotKey slot)) (v := $(regs[r.toNat]!))
            $fetch rfl rfl (by decide))
        | .ldx _ d _ _ =>
          let some v := spilled slot spills
            | throwError "stack load at {pc} reads no earlier spill"
          regs := regs.set! d.toNat v
          edge ← `(reloadStep (s := $s) (k := $(← slotKey slot)) (v := $v) $fetch rfl (by decide) rfl)
        | _ => unreachable!
        frame := some (before, ← spillList spills)
      else
        if off < 0 then throwError "expected nonnegative input offset at {pc}"
        let i := off.toInt.toNat
        let wi ← width w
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
    unless insn.isBlockTerminator || pc + bytes.size / 8 == next do throwError "invalid successor of {pc}"
    let t ← snapshot next regs buf
    edges := edges.push (edge, frame, s, t)
  let final ← snapshot slots.back!.1 regs buf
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
  if slotKeys.isEmpty then
    let mut path ← `(Path.done p $final)
    for (e, _, s, t) in edges.reverse do
      path ← `(Edge.cons (let e := $e; show Edge p $s $t from e) $path)
    elabCommand (← `(theorem $certName {p : VerifiedProgram} {text b : ByteArray} (sp : UInt64)
        {r2 : UInt64} (hd : Decoded p .v0 text false) (hc : $codeName text) (h : $guardName b) :
        Returns p (entry $(lit slots[0]!.1) b sp r2) $(lit slots.size) ($name b sp r2) := by
      have hsize := h.1
      have hg := h.2
      exact Path.exit $path $exitProof))
  else
    let ks ← `([$(← slotKeys.mapM slotKey),*])
    let spillsName := mkIdent (name.getId.appendAfter "Spills")
    let ws ← spillList spills
    elabCommand (← `(def $spillsName (b : ByteArray) (sp : UInt64) (r2 : UInt64 := 0) :
        List (UInt64 × UInt64) := $ws))
    let mut path ← `(StackPath.done p sp $ks $final $ws)
    for (e, frame, s, t) in edges.reverse do
      match frame with
      | none =>
        path ← `(StackStep.cons (Edge.step (let e := $e; show Edge p $s $t from e)) $path)
      | some (w, w') =>
        path ← `(StackStep.cons (let e := $e; show StackStep p sp $ks $s $w $t $w' from e) $path)
    elabCommand (← `(theorem $certName {p : VerifiedProgram} {text b : ByteArray} (sp : UInt64)
        {r2 : UInt64} (hd : Decoded p .v0 text false) (hc : $codeName text) (h : $guardName b) :
        StackReturns p sp $ks (entry $(lit slots[0]!.1) b sp r2) $(lit slots.size) ($name b sp r2)
          ($spillsName b sp r2) := by
      have hsize := h.1
      have hg := h.2
      exact StackPath.exit $path $exitProof))

#trjitt_verify_axioms spillStep
#trjitt_verify_axioms reloadStep
#trjitt_verify_axioms StackStep.cons
#trjitt_verify_axioms StackPath.exit
end Trjitt.Decompile
