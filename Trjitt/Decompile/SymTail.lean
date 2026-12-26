import Trjitt.Decompile.SymPlan

/-!
# Symbolic paths whose input has a tail of any length

`Sym.run` knows the input region's size and the place of every byte a path reads. An account of
unknown length moves whatever the serializer puts behind it, so a run at one size says nothing about
the others.

`explore` runs the paths of a program on the first `cx.input.size` bytes of the input, the part whose
places do not depend on such a length. A load that reaches beyond them, or whose address is not a
constant, takes its value from a list of `Look`s, each of which names an address, a width and the value
found there. A branch on values that are not constants takes the direction a list of conditions gives,
and both directions if the list does not decide it, so that paths share the work up to where they part.
`explore_trail`: if the input meets the conditions, its values take one of the paths. `Trail.sound`: if it
meets the looks as well, the reference machine takes that path, on an input of any size.

The proof runs `Sym.step_sound` on the machine whose input region is cut to the known part (`cut`)
and shows that the whole machine takes the same step (`lift`).
-/

namespace Trjitt.Decompile.Sym
open Sbpf SvmSyscalls

/-! ## The machine on the first bytes of its input -/

def cutMem (N : Nat) (m : GuestMem) : GuestMem :=
  { m with input := { m.input with data := m.input.data.extract 0 N } }

/-- `s` with an input region of its first `N` bytes. -/
def cut (N : Nat) (s : VmState) : VmState := { s with mem := cutMem N s.mem }

/-- `m` holds an input as long as `b`, equal to it from byte `N` on, above the other regions. -/
structure Long (N : Nat) (b : ByteArray) (m : GuestMem) : Prop where
  fits : N ≤ b.size
  size : m.input.data.size = b.size
  rest : ∀ j, N ≤ j → m.input.data.get! j = b.get! j
  vaddr : m.input.vaddr = 0x400000000
  writable : m.input.writable = true
  stack : m.stack.vaddr.toNat + 2 * m.stack.data.size ≤ 0x400000000
  heap : m.heap.vaddr.toNat + m.heap.data.size ≤ 0x400000000
  rodata : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 0x400000000
  ext : m.extRegions.size = 0

variable {N : Nat} {b : ByteArray} {m : GuestMem}

theorem extract_get! {d : ByteArray} {j : Nat} (h : N ≤ d.size) (hj : j < N) :
    (d.extract 0 N).get! j = d.get! j := by
  have := svExtract_get! (b := d) (a := 0) (n := N) (i := j) (by omega) hj
  simpa using this

theorem extract_size {d : ByteArray} (h : N ≤ d.size) : (d.extract 0 N).size = N := by
  rw [ByteArray.size_extract]; omega

theorem Long.cutSize (L : Long N b m) : (cutMem N m).input.data.size = N :=
  extract_size (by rw [L.size]; exact L.fits)

theorem readInput_congr {c d : ByteArray} {w : MemWidth} {o : Nat}
    (h : ∀ k, k < w.bytes.toNat → c.get! (o + k) = d.get! (o + k)) : readInput c w o = readInput d w o := by
  apply u64_ext
  intro k _
  rw [readInput_bit, readInput_bit]
  unfold byteBit
  by_cases hk : k < 8 * w.bytes.toNat
  · rw [h (k / 8) (by omega)]
  · simp [hk]

theorem offsetOf_some {r : MemRegion} {a l : UInt64} {o : Nat} :
    r.offsetOf a l = some o ↔ r.vaddr ≤ a ∧ o = (a - r.vaddr).toNat ∧ o + l.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf
  dsimp only
  by_cases ha : r.vaddr ≤ a
  · rw [ite_eq_left ha]
    by_cases hf : (a - r.vaddr).toNat + l.toNat ≤ r.data.size
    · rw [ite_eq_left hf, Option.some.injEq]
      exact ⟨fun h => ⟨ha, h.symm, by rw [← h]; exact hf⟩, fun h => h.2.1.symm⟩
    · rw [ite_eq_right hf]
      exact ⟨fun h => (nomatch h), fun h => absurd (h.2.1 ▸ h.2.2) hf⟩
  · rw [ite_eq_right ha]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 ha⟩

/-- Where the cut region translates an address, the whole one does too. -/
theorem offsetOf_cut (L : Long N b m) {a l : UInt64} {o : Nat} (h : (cutMem N m).input.offsetOf a l = some o) :
    m.input.offsetOf a l = some o ∧ o + l.toNat ≤ N := by
  obtain ⟨h1, h2, h3⟩ := offsetOf_some.mp h
  rw [L.cutSize] at h3
  exact ⟨offsetOf_some.mpr ⟨h1, h2, by rw [L.size]; exact Nat.le_trans h3 L.fits⟩, h3⟩

/-- Below the input region the whole machine finds no input either. -/
theorem offsetOf_below (L : Long N b m) {r : MemRegion} (hr : r.vaddr.toNat + r.data.size ≤ 0x400000000)
    {a l : UInt64} {o : Nat} (hl : 0 < l.toNat) (h : r.offsetOf a l = some o) : m.input.offsetOf a l = none := by
  obtain ⟨h1, h2, h3⟩ := offsetOf_some.mp h
  rw [uint64_sub_toNat_of_le h1] at h2
  have := UInt64.le_iff_toNat_le.mp h1
  cases hi : m.input.offsetOf a l with
  | none => rfl
  | some i =>
    have h4 := UInt64.le_iff_toNat_le.mp (offsetOf_some.mp hi).1
    rw [L.vaddr] at h4
    change 0x400000000 ≤ a.toNat at h4
    omega

theorem offsetOf_none_cut (L : Long N b m) {a l : UInt64} (h : m.input.offsetOf a l = none) :
    (cutMem N m).input.offsetOf a l = none := by
  cases hc : (cutMem N m).input.offsetOf a l with
  | none => rfl
  | some o => rw [(offsetOf_cut L hc).1] at h; cases h

theorem load_cut (L : Long N b m) {cfg : AgaveConfig} {w : MemWidth} {a v : UInt64}
    (h : (cutMem N m).loadWithCfg cfg w a = some v) : m.loadWithCfg cfg w a = some v := by
  have pos := (memWidth_bytes_pos w).1
  have he : (cutMem N m).extRegions.isEmpty = true := by
    rw [Array.isEmpty_iff_size_eq_zero]; exact L.ext
  have he' : m.extRegions.isEmpty = true := he
  have hin : ∀ {o}, (cutMem N m).input.offsetOf a w.bytes = some o →
      m.input.offsetOf a w.bytes = some o ∧ readInput (cutMem N m).input.data w o = readInput m.input.data w o := by
    intro o ho
    obtain ⟨h1, h2⟩ := offsetOf_cut L ho
    exact ⟨h1, readInput_congr fun k hk => extract_get! (by rw [L.size]; exact L.fits) (by omega)⟩
  have hb : ∀ {r : MemRegion}, r.vaddr.toNat + r.data.size ≤ 0x400000000 → ∀ {o}, r.offsetOf a w.bytes = some o →
      m.input.offsetOf a w.bytes = none := fun hr _ ho => offsetOf_below L hr pos ho
  -- One shape for both configurations: the stack, then input, heap and read-only data.
  have key : ∀ (stk : Option UInt64),
      (match stk with
        | some v => some v
        | none => match (cutMem N m).input.offsetOf a w.bytes with
          | some o => some (readInput (cutMem N m).input.data w o)
          | none => match m.heap.offsetOf a w.bytes with
            | some o => some (readInput m.heap.data w o)
            | none => match m.rodata.offsetOf a w.bytes with
              | some o => some (readInput m.rodata.data w o)
              | none => none) = some v →
      (match stk with
        | some v => some v
        | none => match m.input.offsetOf a w.bytes with
          | some o => some (readInput m.input.data w o)
          | none => match m.heap.offsetOf a w.bytes with
            | some o => some (readInput m.heap.data w o)
            | none => match m.rodata.offsetOf a w.bytes with
              | some o => some (readInput m.rodata.data w o)
              | none => none) = some v := by
    intro stk h
    cases stk with
    | some _ => exact h
    | none =>
      dsimp only at h ⊢
      cases hi : (cutMem N m).input.offsetOf a w.bytes with
      | some o =>
        obtain ⟨h1, h2⟩ := hin hi
        rw [hi] at h
        rw [h1]
        dsimp only at h ⊢
        rw [← h2]
        exact h
      | none =>
        rw [hi] at h
        dsimp only at h
        cases hh : m.heap.offsetOf a w.bytes with
        | some o =>
          rw [hh] at h
          rw [hb L.heap hh]
          exact h
        | none =>
          rw [hh] at h
          dsimp only at h
          cases hr : m.rodata.offsetOf a w.bytes with
          | some o =>
            rw [hr] at h
            rw [hb L.rodata hr]
            exact h
          | none => rw [hr] at h; cases h
  cases g : cfg.enableStackFrameGaps
  · have plain : ∀ m' : GuestMem, m'.extRegions.isEmpty = true → m'.loadWithCfg cfg w a =
        (match (m'.stack.offsetOf a w.bytes).map (readInput m'.stack.data w) with
          | some v => some v
          | none => match m'.input.offsetOf a w.bytes with
            | some o => some (readInput m'.input.data w o)
            | none => match m'.heap.offsetOf a w.bytes with
              | some o => some (readInput m'.heap.data w o)
              | none => match m'.rodata.offsetOf a w.bytes with
                | some o => some (readInput m'.rodata.data w o)
                | none => none) := by
      intro m' he
      simp only [GuestMem.loadWithCfg, g, Bool.not_false, ↓reduceIte, GuestMem.load, he]
      cases m'.stack.offsetOf a w.bytes <;> cases m'.input.offsetOf a w.bytes <;> cases m'.heap.offsetOf a w.bytes <;>
        cases m'.rodata.offsetOf a w.bytes <;> cases w <;> rfl
    rw [plain _ he] at h
    rw [plain _ he']
    exact key _ h
  · have gapped : ∀ m' : GuestMem, m'.extRegions.isEmpty = true → m'.loadWithCfg cfg w a =
        (if (m'.stack.offsetOfGapped cfg.stackFrameSize a w.bytes).isNone ∧
            m'.stack.isStackGapFault cfg a w.bytes then none
        else match (m'.stack.offsetOfGapped cfg.stackFrameSize a w.bytes).map (readInput m'.stack.data w) with
          | some v => some v
          | none => match m'.input.offsetOf a w.bytes with
            | some o => some (readInput m'.input.data w o)
            | none => match m'.heap.offsetOf a w.bytes with
              | some o => some (readInput m'.heap.data w o)
              | none => match m'.rodata.offsetOf a w.bytes with
                | some o => some (readInput m'.rodata.data w o)
                | none => none) := by
      intro m' he
      simp only [GuestMem.loadWithCfg, g, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he]
      cases m'.stack.offsetOfGapped cfg.stackFrameSize a w.bytes <;> cases m'.stack.isStackGapFault cfg a w.bytes <;>
        cases m'.input.offsetOf a w.bytes <;> cases m'.heap.offsetOf a w.bytes <;>
        cases m'.rodata.offsetOf a w.bytes <;> cases w <;> rfl
    rw [gapped _ he] at h
    rw [gapped _ he']
    change (if (m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes).isNone ∧
        m.stack.isStackGapFault cfg a w.bytes then none
        else _) = _ at h
    split at h
    · cases h
    · rename_i hn
      rw [ite_eq_right hn]
      exact key _ h

/-- The other regions take a write as they are; the input takes it at the same place. -/
theorem store_cut (L : Long N b m) {cfg : AgaveConfig} {w : MemWidth} {a v : UInt64} {m' : GuestMem}
    (h : (cutMem N m).storeWithCfg cfg w a v = some m') :
    ∃ t, m.storeWithCfg cfg w a v = some t ∧ cutMem N t = m' ∧ Long N b t := by
  have pos := (memWidth_bytes_pos w).1
  have he : (cutMem N m).extRegions.isEmpty = true := by
    rw [Array.isEmpty_iff_size_eq_zero]; exact L.ext
  have he' : m.extRegions.isEmpty = true := he
  have hN : N ≤ m.input.data.size := by rw [L.size]; exact L.fits
  have onStack : ∀ o, ∃ t, t = { m with stack := { m.stack with data := writeBytesLE m.stack.data o w v } } ∧
      cutMem N t = { cutMem N m with stack := { m.stack with data := writeBytesLE m.stack.data o w v } } ∧ Long N b t :=
    fun o => ⟨_, rfl, rfl, { L with stack := by dsimp only; rw [writeBytesLE_size]; exact L.stack }⟩
  have onHeap : ∀ o, ∃ t, t = { m with heap := { m.heap with data := writeBytesLE m.heap.data o w v } } ∧
      cutMem N t = { cutMem N m with heap := { m.heap with data := writeBytesLE m.heap.data o w v } } ∧ Long N b t :=
    fun o => ⟨_, rfl, rfl, { L with heap := by dsimp only; rw [writeBytesLE_size]; exact L.heap }⟩
  have onInput : ∀ o, o + w.bytes.toNat ≤ N →
      ∃ t, t = { m with input := { m.input with data := writeBytesLE m.input.data o w v } } ∧
      cutMem N t = { cutMem N m with input := { m.input with
        data := writeBytesLE (m.input.data.extract 0 N) o w v } } ∧ Long N b t := by
    intro o ho
    refine ⟨_, rfl, ?_, { L with size := ?_, rest := ?_ }⟩
    · have e : (writeBytesLE m.input.data o w v).extract 0 N = writeBytesLE (m.input.data.extract 0 N) o w v := by
        have hs : N ≤ (writeBytesLE m.input.data o w v).size := by rw [writeBytesLE_size]; exact hN
        refine svBytes_ext (by rw [extract_size hs, writeBytesLE_size, extract_size hN]) fun j hj => ?_
        rw [extract_size hs] at hj
        rw [extract_get! hs hj, writeBytesLE_get! _ _ _ _ _ (by omega),
          writeBytesLE_get! _ _ _ _ _ (by rw [extract_size hN]; exact ho), extract_get! hN hj]
      unfold cutMem
      dsimp only
      rw [e]
    · dsimp only; rw [writeBytesLE_size]; exact L.size
    · intro j hj
      dsimp only
      rw [Ir.writeBytesLE_get!_out _ _ _ _ _ (.inr (by omega))]
      exact L.rest j hj
  have key : (match (cutMem N m).input.offsetOf a w.bytes with
        | some o => if (cutMem N m).input.writable then
            some { cutMem N m with
              input := { (cutMem N m).input with data := writeBytesLE (cutMem N m).input.data o w v } } else none
        | none => match m.heap.offsetOf a w.bytes with
          | some o => if m.heap.writable then
              some { cutMem N m with heap := { m.heap with data := writeBytesLE m.heap.data o w v } } else none
          | none => none) = some m' →
      ∃ t, (match m.input.offsetOf a w.bytes with
        | some o => if m.input.writable then
            some { m with input := { m.input with data := writeBytesLE m.input.data o w v } } else none
        | none => match m.heap.offsetOf a w.bytes with
          | some o => if m.heap.writable then
              some { m with heap := { m.heap with data := writeBytesLE m.heap.data o w v } } else none
          | none => none) = some t ∧ cutMem N t = m' ∧ Long N b t := by
    intro h
    cases hi : (cutMem N m).input.offsetOf a w.bytes with
    | some o =>
      obtain ⟨h1, h2⟩ := offsetOf_cut L hi
      rw [hi] at h
      have hw : (cutMem N m).input.writable = true := L.writable
      dsimp only at h
      rw [ite_eq_left hw] at h
      obtain ⟨t, rfl, ht, hL⟩ := onInput o h2
      exact ⟨_, by rw [h1]; dsimp only; rw [ite_eq_left L.writable], ht.trans (Option.some.inj h), hL⟩
    | none =>
      rw [hi] at h
      dsimp only at h
      cases hh : m.heap.offsetOf a w.bytes with
      | some o =>
        rw [hh] at h
        dsimp only at h
        split at h
        · rename_i hw
          obtain ⟨t, rfl, ht, hL⟩ := onHeap o
          exact ⟨_, by rw [offsetOf_below L L.heap pos hh]; dsimp only; rw [ite_eq_left hw],
            ht.trans (Option.some.inj h), hL⟩
        · cases h
      | none => rw [hh] at h; cases h
  cases g : cfg.enableStackFrameGaps
  · have plain : ∀ m' : GuestMem, m'.extRegions.isEmpty = true → m'.storeWithCfg cfg w a v =
        (match m'.stack.offsetOf a w.bytes with
          | some o => if m'.stack.writable then
              some { m' with stack := { m'.stack with data := writeBytesLE m'.stack.data o w v } } else none
          | none => match m'.input.offsetOf a w.bytes with
            | some o => if m'.input.writable then
                some { m' with input := { m'.input with data := writeBytesLE m'.input.data o w v } } else none
            | none => match m'.heap.offsetOf a w.bytes with
              | some o => if m'.heap.writable then
                  some { m' with heap := { m'.heap with data := writeBytesLE m'.heap.data o w v } } else none
              | none => none) := by
      intro m' he
      simp only [GuestMem.storeWithCfg, g, Bool.not_false, ↓reduceIte, GuestMem.store, he]
      cases m'.stack.offsetOf a w.bytes <;> cases m'.input.offsetOf a w.bytes <;> cases m'.heap.offsetOf a w.bytes <;> rfl
    rw [plain _ he] at h
    rw [plain _ he']
    change (match m.stack.offsetOf a w.bytes with | some o => _ | none => _) = _ at h
    cases hs : m.stack.offsetOf a w.bytes with
    | some o =>
      rw [hs] at h
      dsimp only at h ⊢
      split at h
      · rename_i hw
        have hw' : m.stack.writable = true := hw
        obtain ⟨t, rfl, ht, hL⟩ := onStack o
        exact ⟨_, ite_eq_left hw', ht.trans (Option.some.inj h), hL⟩
      · cases h
    | none => rw [hs] at h; exact key h
  · have gapped : ∀ m' : GuestMem, m'.extRegions.isEmpty = true → m'.storeWithCfg cfg w a v =
        (match m'.stack.offsetOfGapped cfg.stackFrameSize a w.bytes with
          | some o => if m'.stack.writable then
              some { m' with stack := { m'.stack with data := writeBytesLE m'.stack.data o w v } } else none
          | none => if m'.stack.isStackGapFault cfg a w.bytes then none else
            match m'.input.offsetOf a w.bytes with
            | some o => if m'.input.writable then
                some { m' with input := { m'.input with data := writeBytesLE m'.input.data o w v } } else none
            | none => match m'.heap.offsetOf a w.bytes with
              | some o => if m'.heap.writable then
                  some { m' with heap := { m'.heap with data := writeBytesLE m'.heap.data o w v } } else none
              | none => none) := by
      intro m' he
      simp only [GuestMem.storeWithCfg, g, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he]
      cases m'.stack.offsetOfGapped cfg.stackFrameSize a w.bytes <;> cases m'.stack.isStackGapFault cfg a w.bytes <;>
        cases m'.input.offsetOf a w.bytes <;> cases m'.heap.offsetOf a w.bytes <;> rfl
    rw [gapped _ he] at h
    rw [gapped _ he']
    change (match m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes with
      | some o => _ | none => if m.stack.isStackGapFault cfg a w.bytes then none else _) = _ at h
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes with
    | some o =>
      rw [hs] at h
      dsimp only at h ⊢
      split at h
      · rename_i hw
        have hw' : m.stack.writable = true := hw
        obtain ⟨t, rfl, ht, hL⟩ := onStack o
        exact ⟨_, ite_eq_left hw', ht.trans (Option.some.inj h), hL⟩
      · cases h
    | none =>
      rw [hs] at h
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hf
        rw [ite_eq_right hf]
        exact key h

/-! ## One step of the whole machine -/

/-- The instructions `walk` runs. -/
def plain : Insn → Bool
  | .alu64Imm .. | .alu64Reg .. | .lddw .. | .ldx .. | .stx .. | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .exit => true
  | _ => false

/-- What the machine on the cut input does, the whole machine does. -/
theorem lift {p : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {i : Insn} (L : Long N b s.mem)
    (hf : Fetch p s.pc i) (hi : plain i = true) :
    (∀ t, stepInsn p sys (cut N s) = .cont t → ∃ s', stepInsn p sys s = .cont s' ∧ cut N s' = t ∧ Long N b s'.mem) ∧
    (∀ t, stepInsn p sys (cut N s) = .halt .ok t →
      ∃ s', stepInsn p sys s = .halt .ok s' ∧ cut N s' = t ∧ Long N b s'.mem) := by
  have hpc := Nat.not_le.mpr hf.1
  by_cases hcu : s.cu ≤ 0
  · have e : stepInsn p sys (cut N s) = .halt .outOfCompute (cut N s) := by
      unfold stepInsn; exact ite_eq_left hcu
    rw [e]
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  -- `on` is the step of both machines, which agree on the PC and the meter.
  cases i <;> first | (exact Bool.noConfusion hi) | skip
  case alu64Imm op d x =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u =
        match evalAlu64 p.version op true (u.getReg d) (sext32To64 x) with
        | none => .halt .divByZeroOrOverflow
            { u with cu := u.cu - 1, faultKind := divFaultKind64 op (u.getReg d) (sext32To64 x) }
        | some v => .cont { { u with cu := u.cu - 1 }.setReg d v with pc := u.pc + 1 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    cases ev : evalAlu64 p.version op true (s.getReg d) (sext32To64 x) with
    | none =>
      have ev' : evalAlu64 p.version op true ((cut N s).getReg d) (sext32To64 x) = none := ev
      rw [ev']
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | some v =>
      have ev' : evalAlu64 p.version op true ((cut N s).getReg d) (sext32To64 x) = some v := ev
      rw [ev']
      exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case alu64Reg op d r =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u =
        match evalAlu64 p.version op false (u.getReg d) (u.getReg r) with
        | none => .halt .divByZeroOrOverflow
            { u with cu := u.cu - 1, faultKind := divFaultKind64 op (u.getReg d) (u.getReg r) }
        | some v => .cont { { u with cu := u.cu - 1 }.setReg d v with pc := u.pc + 1 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    cases ev : evalAlu64 p.version op false (s.getReg d) (s.getReg r) with
    | none =>
      have ev' : evalAlu64 p.version op false ((cut N s).getReg d) ((cut N s).getReg r) = none := ev
      rw [ev']
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | some v =>
      have ev' : evalAlu64 p.version op false ((cut N s).getReg d) ((cut N s).getReg r) = some v := ev
      rw [ev']
      exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case lddw d x =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u = .cont { { u with cu :=
        u.cu - 1 }.setReg d x with pc := u.pc + 2 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case ja off =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u =
        .cont { u with cu := u.cu - 1, pc := jumpTargetPc u.pc off } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case jcc64Imm c d off x =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u = .cont { u with
        cu := u.cu - 1
        pc := if evalJcc64 c (u.getReg d) (sext32To64 x) then jumpTargetPc u.pc off else u.pc + 1 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case jcc64Reg c d r off =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u = .cont { u with
        cu := u.cu - 1
        pc := if evalJcc64 c (u.getReg d) (u.getReg r) then jumpTargetPc u.pc off else u.pc + 1 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case ldx w d r off =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → ∀ v,
        u.mem.loadWithCfg p.cfg w (u.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) = some v →
        stepInsn p sys u = .cont { { u with cu := u.cu - 1 }.setReg d v with pc := u.pc + 1 } := fun u h1 h2 v hv => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2]; dsimp only
      change (match u.mem.loadWithCfg p.cfg w (u.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) with
        | none => _ | some v => _) = _
      rw [hv]; rfl
    have no : (cutMem N s.mem).loadWithCfg p.cfg w (s.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) = none →
        ∃ t, stepInsn p sys (cut N s) = .halt .accessViolation t := fun hv => by
      unfold stepInsn; rw [show (cut N s).cu = s.cu from rfl, ite_eq_right hcu, show (cut N s).pc = s.pc from rfl,
        ite_eq_right hpc, hf.2]; dsimp only
      refine ⟨?_, ?_⟩
      rotate_left
      · change (match (cutMem N s.mem).loadWithCfg p.cfg w (s.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) with
          | none => _ | some v => _) = _
        rw [hv]
    cases hl : (cutMem N s.mem).loadWithCfg p.cfg w (s.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) with
    | none =>
      obtain ⟨t, e⟩ := no hl
      rw [e]
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | some v =>
      rw [on (cut N s) rfl rfl v hl, on s rfl rfl v (load_cut L hl)]
      exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
  case stx w d r off =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → ∀ m',
        u.mem.storeWithCfg p.cfg w (u.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt)) (u.getReg r) = some m' →
        stepInsn p sys u = .cont { u with cu := u.cu - 1, mem := m', pc := u.pc + 1 } := fun u h1 h2 v hv => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2]; dsimp only
      change (match u.mem.storeWithCfg p.cfg w (u.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt)) (u.getReg r) with
        | none => _ | some v => _) = _
      rw [hv]; rfl
    have no : (cutMem N s.mem).storeWithCfg p.cfg w (s.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt))
        (s.getReg r) = none →
        ∃ t, stepInsn p sys (cut N s) = .halt .accessViolation t := fun hv => by
      unfold stepInsn; rw [show (cut N s).cu = s.cu from rfl, ite_eq_right hcu, show (cut N s).pc = s.pc from rfl,
        ite_eq_right hpc, hf.2]; dsimp only
      refine ⟨?_, ?_⟩
      rotate_left
      · change (match (cutMem N s.mem).storeWithCfg p.cfg w (s.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt))
            (s.getReg r) with
          | none => _ | some v => _) = _
        rw [hv]
    cases hl : (cutMem N s.mem).storeWithCfg p.cfg w (s.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt))
        (s.getReg r) with
    | none =>
      obtain ⟨t, e⟩ := no hl
      rw [e]
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | some m' =>
      obtain ⟨mt, hw, hm, hL⟩ := store_cut L hl
      rw [on (cut N s) rfl rfl m' hl, on s rfl rfl mt hw]
      exact ⟨fun _ h => ⟨_, rfl, by cases h; rw [← hm]; rfl, hL⟩, fun _ h => (nomatch h)⟩
  case exit =>
    have on : ∀ u : VmState, u.pc = s.pc → u.cu = s.cu → stepInsn p sys u =
        if u.frames.size > 0 then
          .cont { (((({ u with cu := u.cu - 1 }.setReg 6 u.frames.back!.savedR6).setReg 7 u.frames.back!.savedR7).setReg 8
            u.frames.back!.savedR8).setReg 9 u.frames.back!.savedR9).setReg 10 u.frames.back!.savedR10 with
            frames := u.frames.pop, pc := u.frames.back!.returnPc }
        else .halt .ok { u with cu := u.cu - 1 } := fun u h1 h2 => by
      unfold stepInsn; rw [h2, ite_eq_right hcu, h1, ite_eq_right hpc, hf.2] <;> rfl
    rw [on (cut N s) rfl rfl, on s rfl rfl]
    by_cases h0 : s.frames.size > 0
    · have h0' : (cut N s).frames.size > 0 := h0
      rw [ite_eq_left h0, ite_eq_left h0']
      exact ⟨fun _ h => ⟨_, rfl, by cases h; rfl, L⟩, fun _ h => (nomatch h)⟩
    · have h0' : ¬(cut N s).frames.size > 0 := h0
      rw [ite_eq_right h0, ite_eq_right h0']
      exact ⟨fun _ h => (nomatch h), fun _ h => ⟨_, rfl, by cases h; rfl, L⟩⟩

/-! ## Paths -/

/-- A load behind the known part of the input: at `addr + off`, `w` wide, the value `val`. -/
structure Look where
  addr : E
  off : Int16
  w : MemWidth
  val : E
  deriving DecidableEq

/-- The place lies in the input, behind its first `N` bytes, and the value is there. -/
def Look.holds (N : Nat) (ρ : Env) (x : Look) : Prop :=
  ∃ i, x.addr.eval ρ + offU x.off = 0x400000000 + UInt64.ofNat i ∧ N ≤ i ∧ i + x.w.bytes.toNat ≤ ρ.input.size ∧
    readInput ρ.input x.w i = x.val.eval ρ

/-- An address that is not a constant, or lies behind the known part of the input. -/
def beyond (cx : Ctx) (e : E) (off : Int16) : Bool :=
  match e with
  | .k a => decide (cx.input.vaddr.toNat + cx.input.size ≤ (a + offU off).toNat)
  | _ => true

/-- The branch `σ` stands at, if it stands at one: the condition and its operands. -/
def branchAt (cx : Ctx) (σ : St) : Option (JmpCond × E × E) :=
  match cx.code.fetch σ.pc with
  | some (.jcc64Imm c d _ x) => some (c, σ.reg d, .k (sext32To64 x))
  | some (.jcc64Reg c d r _) => some (c, σ.reg d, σ.reg r)
  | _ => none

/-- The direction the list `K` gives a branch. -/
def direction (K : List Cond) (c : JmpCond) (a b : E) : Option Bool :=
  K.findSome? fun
    | .jcc false c' a' b' t => if c' = c ∧ a' = a ∧ b' = b then some t else none
    | _ => none

/-- The directions to follow from `σ`, each with the condition it adds. -/
def ways (cx : Ctx) (K : List Cond) (σ : St) : List (List Bool × List Cond) :=
  match branchAt cx σ with
  | none => [([], [])]
  | some (_, .k _, .k _) => [([], [])]
  | some (c, a, b) =>
    match direction K c a b with
    | some t => [([t], [])]
    | none => [([true], [.jcc false c a b true]), ([false], [.jcc false c a b false])]

/-- The load `i`, if it needs a look: its width, registers and displacement. -/
def lookAt (cx : Ctx) (σ : St) : Insn → Option (MemWidth × Reg × Reg × Int16)
  | .ldx w d r off => if beyond cx (σ.reg r) off then some (w, d, r, off) else none
  | _ => none

/-- One instruction in the direction `h`, with the looks `T`. -/
def advance (cx : Ctx) (T : List Look) (σ : St) (h : List Bool) : Option Out :=
  match cx.code.fetch σ.pc with
  | none => none
  | some i =>
    if plain i = false then none else
    match lookAt cx σ i with
    | some (w, d, r, off) =>
      if σ.frames.size = 0 ∧ regOk d ∧ regOk r then
        (T.find? fun x => x.w = w ∧ x.off = off ∧ x.addr = σ.reg r).map fun x =>
          .next { σ.put d x.val with pc := σ.pc + 1, used := σ.used + 1, steps := σ.steps + 1 }
      else none
    | none =>
      match step cx none σ h with
      | .error _ => none
      | .ok (o, _, c) => if o.st.used = σ.used + 1 ∧ (c.isEmpty ∨ (branchAt cx σ).isSome) then some o else none

/-- Every path of at most `n` instructions from `σ` to a PC in `stop` or to the end of the program ends in
a state `leaf` accepts, given the conditions the path added to `acc`. A path is left as soon as `dead`
says that its conditions do not hold together. -/
def explore (cx : Ctx) (K : List Cond) (T : List Look) (stop : Nat → Bool) (dead : List Cond → Bool)
    (leaf : List Cond → Out → Bool) : Nat → List Cond → St → Bool
  | 0, _, _ => false
  | n + 1, acc, σ =>
    if stop σ.pc then leaf acc (.next σ) else
    (ways cx K σ).all fun w =>
      if !w.2.isEmpty && dead (w.2 ++ acc) then true else
      match advance cx T σ w.1 with
      | none => false
      | some (.exit t) => leaf (w.2 ++ acc) (.exit t)
      | some (.next t) => explore cx K T stop dead leaf n (w.2 ++ acc) t

variable {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env} {c0 : Int} {sv : SysvarTable}

/-- A load behind the known part, on the whole machine. -/
theorem look_sound (ha : Agrees cx p) {σ : St} {s : VmState} (hR : Rel cx ρ c0 σ (cut N s)) (L : Long N ρ.input s.mem)
    (small : ρ.input.size < 2 ^ 63)
        {w : MemWidth} {d r : Reg} {off : Int16} (hf : cx.code.fetch σ.pc = some (.ldx w d r off))
    (h0 : σ.frames.size = 0) (hd : regOk d = true) (hr : regOk r = true) (hu : ((σ.used + 1 : Nat) : Int) ≤ c0)
    {x : Look} (hx : x.holds N ρ) (e1 : x.addr = σ.reg r) (e2 : x.off = off) (e3 : x.w = w) :
    ∃ s', stepInsn p sys s = .cont s' ∧ Long N ρ.input s'.mem ∧
      Rel cx ρ c0 { σ.put d x.val with pc := σ.pc + 1, used := σ.used + 1, steps := σ.steps + 1 } (cut N s') := by
  obtain ⟨i, ea, lo, hi, ev⟩ := hx
  subst e2 e3
  have hpc : s.pc = σ.pc := hR.pc
  have fr : s.frames = #[] := Array.eq_empty_of_size_eq_zero (hR.nframes.trans h0)
  have hcu : s.cu.toInt = c0 - σ.used := hR.cu
  have pos : 0 < s.cu := Int64.lt_iff_toInt_lt.mpr (by change (0 : Int) < _; omega)
  have hreg : s.getReg r = (σ.reg r).eval ρ := hR.regs _ (by simpa [regOk] using hr)
  let S : Snap := ⟨s.pc, s.regs, s.mem.input.data⟩
  have hs : S.vm s s.cu = s := by
    have : (⟨base, s.mem.input.data, true⟩ : MemRegion) = s.mem.input := by
      have h1 := L.vaddr; have h2 := L.writable
      cases hin : s.mem.input with
      | mk v dd wr => rw [hin] at h1 h2; dsimp only at h1 h2; rw [h1, h2]
    unfold Snap.vm
    dsimp only [S]
    rw [this, ← fr]
  have hread : readInput s.mem.input.data x.w i = x.val.eval ρ := by
    rw [← ev]; exact readInput_congr fun k _ => L.rest _ (by omega)
  have E := load (s := S) (d := d) (r := r) (off := x.off) (w := x.w) (i := i) (p := p)
    (by show Fetch p s.pc _; rw [hpc]; exact ha.code _ _ hf)
    (by show s.getReg r + _ = _; rw [hreg, ← e1]; exact ea)
    (by change 0x400000000 + i < 18446744073709551616; omega)
        (by change i + _ ≤ s.mem.input.data.size; rw [L.size]; exact hi) sys s s.cu
    L.stack pos
  rw [hs] at E
  refine ⟨_, E, ⟨L.fits, L.size, L.rest, rfl, rfl, L.stack, L.heap, L.rodata, L.ext⟩, ?_⟩
  have T := hR.put hd x.val
  have hin : ({ s.mem with input := ⟨base, s.mem.input.data, true⟩ } : GuestMem) = s.mem := by
    have := congrArg VmState.mem hs; exact this
  exact {
    T with
    pc := by show s.pc + 1 = σ.pc + 1; rw [hpc]
    cu := by
      show (s.cu - 1).toInt = _
      rw [cu_pred (fun h => Int.not_le_of_gt (Int64.lt_iff_toInt_lt.mp pos) (Int64.le_iff_toInt_le.mp h)), hcu]
      dsimp only; omega
    regs := by
      intro j hj
      have := T.regs j hj
      show (s.regs.set! d.toNat (readInput s.mem.input.data x.w i))[j]! = _
      rw [hread]
      exact this
    nregs := by show (s.regs.set! d.toNat _).size = 11; rw [array_set_bang_size]; exact hR.nregs
    nframes := by show (#[] : Array CallFrame).size = σ.frames.size; rw [h0]; rfl
    frames := fun j hj => absurd hj (by show ¬j < σ.frames.size; omega)
    stack := T.stack, heap := T.heap, rodata := T.rodata, next := T.next, ext := T.ext
    input := by
      have := T.input
      change Region ρ cx.input (cutMem N { s.mem with input := ⟨base, s.mem.input.data, true⟩ }).input _
      rw [hin]
      exact this }

/-- A branch in the direction its values give assumes nothing that is not so. -/
theorem branch_conds {σ : St} {h h' : List Bool} {c : JmpCond} {a b : E} {off : Int16} {o : Out} {conds : List Cond}
    (hd : (∀ x y, ¬(a = .k x ∧ b = .k y)) → h = [evalJcc false c (a.eval ρ) (b.eval ρ)])
    (hs : branch none σ h false c a b off = .ok (o, h', conds)) : ∀ x ∈ conds, x.holds ρ := by
  unfold branch at hs
  split at hs
  · cases hs; exact fun _ h => (nomatch h)
  · rename_i n
    rw [hd fun x y e => n x y e.1 e.2] at hs
    cases hs
    intro x hx
    rw [List.mem_singleton.mp hx]
    rfl

theorem step_conds {σ : St} {h h' : List Bool} {o : Out} {conds : List Cond} (hb : (branchAt cx σ).isSome)
    (hd : ∀ c a b, branchAt cx σ = some (c, a, b) → (∀ x y, ¬(a = .k x ∧ b = .k y)) →
      h = [evalJcc false c (a.eval ρ) (b.eval ρ)])
    (hs : step cx none σ h = .ok (o, h', conds)) : ∀ x ∈ conds, x.holds ρ := by
  unfold branchAt at hb hd
  unfold step at hs
  split at hb
  · rename_i hf
    rw [hf] at hs hd
    dsimp only at hs
    split at hs
    · exact branch_conds (hd _ _ _ rfl) hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · rename_i hf
    rw [hf] at hs hd
    dsimp only at hs
    split at hs
    · exact branch_conds (hd _ _ _ rfl) hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · cases hb

/-- One instruction of `advance` is one step of the whole machine, if the direction is the one the
values give. -/
theorem advance_sound (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (small : ρ.input.size < 2 ^ 63)
    {T : List Look} (hT : ∀ x ∈ T, x.holds cx.input.size ρ) {σ : St} {s : VmState} {o : Out} {hs : List Bool}
    (hb : ((σ.used + 1 : Nat) : Int) ≤ c0)
    (hw : ∀ c a b, branchAt cx σ = some (c, a, b) → (∀ x y, ¬(a = .k x ∧ b = .k y)) →
      hs = [evalJcc false c (a.eval ρ) (b.eval ρ)])
    (hR : Rel cx ρ c0 σ (cut cx.input.size s)) (L : Long cx.input.size ρ.input s.mem)
    (h : advance cx T σ hs = some o) :
    ∃ s', Rel cx ρ c0 o.st (cut cx.input.size s') ∧ Long cx.input.size ρ.input s'.mem ∧ o.st.used = σ.used + 1 ∧
      stepInsn p sys s = (match o with | .next _ => .cont s' | .exit _ => .halt .ok s') := by
  unfold advance at h
  cases hf : cx.code.fetch σ.pc with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h
    dsimp only at h
    split at h
    · cases h
    rename_i hp
    have hp : plain i = true := by simpa using hp
    have hF : Fetch p s.pc i := by have := hR.pc; change s.pc = σ.pc at this; rw [this]; exact ha.code _ _ hf
    cases hl : lookAt cx σ i with
    | some q =>
      obtain ⟨w, d, r, off⟩ := q
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i hg
        obtain ⟨g1, g2, g3⟩ := hg
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        have hi : i = .ldx w d r off := by
          cases i
          case ldx =>
            dsimp only [lookAt] at hl
            split at hl
            · simp only [Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
              rfl
            · exact nomatch hl
          all_goals exact nomatch hl
        have hm := List.mem_of_find?_eq_some hx
        have hx := List.find?_some hx
        simp only [decide_eq_true_eq] at hx
        obtain ⟨s', e', hL, r'⟩ := look_sound (sys := sys) ha hR L small (hi ▸ hf) g1 g2 g3 hb (hT x hm)
          hx.2.2 hx.2.1 hx.1
        exact ⟨s', r', hL, rfl, e'⟩
      · cases h
    | none =>
      rw [hl] at h
      dsimp only at h
      obtain ⟨r, hst⟩ : ∃ r, step cx none σ hs = r := ⟨_, rfl⟩
      rw [hst] at h
      cases r with
      | error e => cases h
      | ok r =>
        obtain ⟨o1, h1, c1⟩ := r
        dsimp only at h
        split at h
        · rename_i hu
          cases h
          have hc : ∀ x ∈ c1, x.holds ρ := hu.2.elim
            (fun e => by rw [List.isEmpty_iff.mp e]; exact fun _ h => (nomatch h)) fun e => step_conds e hw hst
          have res := step_sound (sys := sys) ha hv hsys hsv hR hst hc hcr (by rw [hu.1]; exact hb)
          obtain ⟨go, halt⟩ := lift (p := p) (sys := sys) L hF hp
          cases o with
          | exit t =>
            cases e : stepInsn p sys (cut cx.input.size s) with
            | cont s1 => rw [e] at res; exact res.elim
            | halt code s1 =>
              rw [e] at res
              cases code <;> first | exact res.elim | skip
              obtain ⟨s', e', hs, hL⟩ := halt _ e
              subst hs
              exact ⟨s', res, hL, hu.1, e'⟩
          | next t =>
            cases e : stepInsn p sys (cut cx.input.size s) with
            | halt code s1 => rw [e] at res; cases code <;> exact res.elim
            | cont s1 =>
              rw [e] at res
              obtain ⟨s', e', hs, hL⟩ := go _ e
              subst hs
              exact ⟨s', res, hL, hu.1, e'⟩
        · cases h

/-- One of the directions is the one the values give, and the condition it adds holds. -/
theorem ways_sound {K : List Cond} (hK : ∀ c ∈ K, c.holds ρ) (σ : St) : ∃ w ∈ ways cx K σ, (∀ c ∈ w.2, c.holds ρ) ∧
    ∀ c a b, branchAt cx σ = some (c, a, b) → (∀ x y, ¬(a = .k x ∧ b = .k y)) →
      w.1 = [evalJcc false c (a.eval ρ) (b.eval ρ)] := by
  unfold ways
  cases hb : branchAt cx σ with
  | none => exact ⟨_, List.mem_singleton_self _, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | some q =>
    obtain ⟨c, a, b⟩ := q
    split
    · rename_i h; cases h
    · rename_i x y h
      cases h
      refine ⟨_, List.mem_singleton_self _, fun _ h => (nomatch h), fun c a b h n => ?_⟩
      cases h
      exact absurd ⟨rfl, rfl⟩ (n x y)
    · rename_i c' a' b' _ h
      cases h
      cases hd : direction K c a b with
      | some t =>
        refine ⟨_, List.mem_singleton_self _, fun _ h => (nomatch h), fun c1 a1 b1 h _ => ?_⟩
        cases h
        obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some hd
        have hh := hK x hx
        split at e
        · split at e
          · rename_i g
            obtain ⟨rfl, rfl, rfl⟩ := g
            cases e
            exact congrArg (fun t => [t]) hh.symm
          · cases e
        · cases e
      | none =>
        obtain ⟨t, ht⟩ : ∃ t, evalJcc false c (a.eval ρ) (b.eval ρ) = t := ⟨_, rfl⟩
        refine ⟨([t], [.jcc false c a b t]), ?_, fun x hx => ?_, fun c1 a1 b1 h _ => ?_⟩
        · cases t
          · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          · exact List.mem_cons_self ..
        · rw [List.mem_singleton.mp hx]; exact ht
        · cases h; rw [ht]

theorem advance_used {T : List Look} {σ : St} {hs : List Bool} {o : Out} (h : advance cx T σ hs = some o) :
    o.st.used = σ.used + 1 := by
  unfold advance at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hu; cases h; exact hu.1
      · cases h

/-- The path the values of `ρ` take from a state to its end. -/
inductive Trail (cx : Ctx) (T : List Look) (ρ : Env) : St → Out → Prop where
  | stop (σ : St) : Trail cx T ρ σ (.next σ)
  | last {σ t : St} {hs : List Bool} : (∀ c a b, branchAt cx σ = some (c, a, b) → (∀ x y, ¬(a = .k x ∧ b = .k y)) →
      hs = [evalJcc false c (a.eval ρ) (b.eval ρ)]) → advance cx T σ hs = some (.exit t) → Trail cx T ρ σ (.exit t)
  | step {σ t : St} {hs : List Bool} {o : Out} : (∀ c a b, branchAt cx σ = some (c, a, b) →
      (∀ x y, ¬(a = .k x ∧ b = .k y)) → hs = [evalJcc false c (a.eval ρ) (b.eval ρ)]) →
      advance cx T σ hs = some (.next t) → Trail cx T ρ t o → Trail cx T ρ σ o

theorem Trail.used {T : List Look} {σ : St} {o : Out} (h : Trail cx T ρ σ o) : σ.used ≤ o.st.used := by
  induction h with
  | stop σ => exact Nat.le_refl _
  | last _ h => have := advance_used h; omega
  | step _ h _ ih => have := advance_used h; change _ = _ at this; dsimp only [Out.st] at this; omega

/-- The values take one of the paths `explore` found: `leaf` accepts its end, under conditions that hold. -/
theorem explore_trail {K : List Cond} {T : List Look} {stop : Nat → Bool} {dead : List Cond → Bool}
    {leaf : List Cond → Out → Bool} (hdead : ∀ acc, (∀ c ∈ acc, c.holds ρ) → dead acc = false)
    (hK : ∀ c ∈ K, c.holds ρ) : ∀ (n : Nat) (acc : List Cond) (σ : St), (∀ c ∈ acc, c.holds ρ) →
      explore cx K T stop dead leaf n acc σ = true →
      ∃ o acc', (∀ c ∈ acc', c.holds ρ) ∧ leaf acc' o = true ∧ Trail cx T ρ σ o := by
  intro n
  induction n with
  | zero => intro acc σ _ h; cases h
  | succ n ih =>
    intro acc σ hacc h
    unfold explore at h
    split at h
    · exact ⟨_, acc, hacc, h, .stop σ⟩
    obtain ⟨w, hw, hc, hdir⟩ := ways_sound (cx := cx) hK σ
    have hacc' : ∀ c ∈ w.2 ++ acc, c.holds ρ := fun c h => (List.mem_append.mp h).elim (hc c) (hacc c)
    have h := List.all_eq_true.mp h w hw
    rw [hdead _ hacc', Bool.and_false, ite_eq_right Bool.false_ne_true] at h
    obtain ⟨r, ho⟩ : ∃ r, advance cx T σ w.1 = r := ⟨_, rfl⟩
    rw [ho] at h
    cases r with
    | none => cases h
    | some o1 =>
      cases o1 with
      | exit t => exact ⟨_, _, hacc', h, .last hdir ho⟩
      | next t =>
        obtain ⟨o, acc', a2, h2, tr⟩ := ih _ t hacc' h
        exact ⟨o, acc', a2, h2, .step hdir ho tr⟩

/-- **A path on an input of any length.** The machine takes it if it has the units: the machine relation
then holds of the known part of the input, the rest of the input is as it was, and the machine took a step
for every unit. -/
theorem Trail.sound (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (small : ρ.input.size < 2 ^ 63) {T : List Look}
    (hT : ∀ x ∈ T, x.holds cx.input.size ρ) {σ : St} {o : Out} (h : Trail cx T ρ σ o) (hb : (o.st.used : Int) ≤ c0) :
    ∀ s : VmState, Rel cx ρ c0 σ (cut cx.input.size s) → Long cx.input.size ρ.input s.mem →
      ∃ s', Rel cx ρ c0 o.st (cut cx.input.size s') ∧ Long cx.input.size ρ.input s'.mem ∧
        ∃ k, σ.used + k = o.st.used ∧ ∀ fuel, runFuel p sys (k + fuel) s = o.after p sys fuel s' := by
  induction h with
  | stop σ => exact fun s hR L => ⟨s, hR, L, 0, rfl, fun fuel => by rw [Nat.zero_add]; rfl⟩
  | last hd h =>
    intro s hR L
    have u := advance_used h
    obtain ⟨s1, r1, l1, u1, e1⟩ := advance_sound (sys :=
        sys) ha hv hsys hsv hcr small hT (by rw [← u]; exact hb) hd hR L h
    exact ⟨s1, r1, l1, 1, u1.symm, fun fuel => by rw [Nat.add_comm, runFuel, e1]; rfl⟩
  | step hd h tr ih =>
    intro s hR L
    have u := advance_used h
    have m := tr.used
    dsimp only [Out.st] at u
    obtain ⟨s1, r1, l1, _, e1⟩ := advance_sound (sys := sys) ha hv hsys hsv hcr small hT (by omega) hd hR L h
    obtain ⟨s2, r2, l2, k, hk, run⟩ := ih hb s1 r1 l1
    exact ⟨s2, r2, l2, k + 1, by omega, fun fuel => by
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, e1]; exact run fuel⟩

/-- Nothing is asked of the handler on no keys. -/
theorem sysOk_nil (cfg : AgaveConfig) (sv : SysvarTable) (height : Nat) (cr : Crypto) (sys : SyscallHandler) :
    SysOkOn [] cfg sv height cr sys :=
  { memcpy := fun h => (nomatch h), memmove := fun h => (nomatch h), memset := fun h => (nomatch h)
    memcmp := fun h => (nomatch h), log := fun h => (nomatch h), typed := fun _ _ _ _ _ _ h => (nomatch h)
    getSysvar := fun h => (nomatch h), stackHeight := fun h => (nomatch h), create := fun h => (nomatch h)
    find := fun h => (nomatch h), logPubkey := fun h => (nomatch h), logData := fun h => (nomatch h) }

/-- The input a run leaves: the stores of the path on the input it started with. -/
theorem Long.data {σ : St} {s : VmState} (hR : Rel cx ρ c0 σ (cut cx.input.size s))
    (L : Long cx.input.size ρ.input s.mem)
    (hkn : ∀ x ∈ cx.known, ρ.input.get! x.1 = x.2) (hfit : ∀ x ∈ σ.input, x.1 + x.2.1.bytes.toNat ≤ cx.input.size) :
    s.mem.input.data = apply ρ σ.input ρ.input := by
  have szA : ∀ l : Log, (apply ρ l ρ.input).size = ρ.input.size := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => obtain ⟨o, w, v⟩ := x; simp only [apply, writeBytesLE_size, ih]
  have fits := L.fits
  have inA : ∀ (l : Log), (∀ x ∈ l, x.1 + x.2.1.bytes.toNat ≤ cx.input.size) → ∀ j,
      (apply ρ l ρ.input).get! j = (((Log.byteAt l j).getD (.byte j)).eval ρ).toUInt8 := by
    intro l; induction l with
    | nil => intro _ j; simp [apply, Log.byteAt, E.eval]
    | cons x l ih =>
      obtain ⟨o, w, v⟩ := x
      intro hf j
      have h1 := hf (o, w, v) (List.mem_cons_self ..)
      simp only [apply, Log.byteAt]
      rw [writeBytesLE_get! _ _ _ _ _ (by rw [szA]; dsimp only at h1; omega)]
      split
      · rw [Option.getD_some, mkBsel_eval]; rfl
      · exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) j
  refine svBytes_ext (by rw [L.size, szA]) fun j hj => ?_
  rw [inA _ hfit]
  by_cases h : j < cx.input.size
  · have hb := hR.input.bytes j h
    change (s.mem.input.data.extract 0 cx.input.size).get! j = _ at hb
    rw [extract_get! (by rw [L.size]; exact fits) h] at hb
    rw [hb]
    simp only [St.cell]
    cases Log.byteAt σ.input j with
    | some e => rfl
    | none =>
      dsimp only [Option.getD]
      cases hl : lookup cx.known j with
      | none => rfl
      | some v =>
        have hm : (j, v) ∈ cx.known := by
          generalize cx.known = l at hl
          induction l with
          | nil => cases hl
          | cons y l ih =>
            obtain ⟨i, w⟩ := y
            simp only [lookup] at hl
            split at hl
            · rename_i e; cases hl; subst e; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih hl)
        simp [E.eval, hkn _ hm]
  · rw [L.rest j (by omega)]
    have none' : ∀ l : Log, (∀ x ∈ l, x.1 + x.2.1.bytes.toNat ≤ cx.input.size) → Log.byteAt l j = none := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        obtain ⟨o, w, v⟩ := x
        intro hf
        have h1 := hf (o, w, v) (List.mem_cons_self ..)
        simp only [Log.byteAt]
        rw [ite_eq_right (by dsimp only at h1; omega)]
        exact ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    rw [none' _ hfit]
    simp [E.eval]

#trjitt_verify_axioms lift
#trjitt_verify_axioms Long.data
#trjitt_verify_axioms explore_trail
#trjitt_verify_axioms Trail.sound

end Trjitt.Decompile.Sym
