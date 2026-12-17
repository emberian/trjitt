import Trjitt.Decompile.SymSound
import Trjitt.Decompile.Contract

/-!
# Soundness of the symbolic executor, part 2: the machine relation

`Rel cx ρ c0 σ s` says that the reference state `s` is the instance of the
symbolic state `σ` under the environment `ρ`: same PC and call depth,
registers and saved registers evaluate to the concrete words, every byte of
the stack, heap and input regions evaluates to the concrete byte, every
read-only byte the context names is the concrete byte, and the remaining
compute units are the initial budget `c0` less the units the run charged.
-/

namespace Trjitt.Decompile.Sym
open Sbpf SvmSyscalls
set_option linter.unusedSimpArgs false

/-! ## Bytes of a write -/

theorem selByte_zero (v : UInt64) : selByte v 0 = (v &&& 0xFF).toUInt8 := by
  unfold selByte
  congr 1

theorem writeBytesLE_get!_in (b : ByteArray) (o j : Nat) (w : MemWidth) (v : UInt64)
    (h1 : o ≤ j) (h2 : j < o + w.bytes.toNat) (h3 : j < b.size) :
    (writeBytesLE b o w v).get! j = selByte v (j - o) := by
  cases w
  · have : j = o := by change j < o + 1 at h2; omega
    subst this
    simp only [writeBytesLE, Contract.set!_get!, Nat.sub_self, selByte_zero]
    simp [h3]
  · change j < o + 2 at h2
    have : j = o ∨ j = o + 1 := by omega
    rcases this with rfl | rfl
    · simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!, Nat.sub_self, selByte_zero]
      simp [h3]
    · simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!]
      simp [h3, selByte]
  · change j < o + 4 at h2
    have : j = o ∨ j = o + 1 ∨ j = o + 2 ∨ j = o + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!, Nat.sub_self, selByte_zero]
      simp [h3]
    all_goals simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!]
    all_goals simp [h3, selByte]
  · change j < o + 8 at h2
    have : j = o ∨ j = o + 1 ∨ j = o + 2 ∨ j = o + 3 ∨ j = o + 4 ∨ j = o + 5 ∨ j = o + 6 ∨
        j = o + 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!, Nat.sub_self, selByte_zero]
      simp [h3]
    all_goals simp only [writeBytesLE, Contract.set!_get!, ByteArray.size_set!]
    all_goals simp [h3, selByte]

theorem writeBytesLE_get! (b : ByteArray) (o j : Nat) (w : MemWidth) (v : UInt64)
    (hfit : o + w.bytes.toNat ≤ b.size) :
    (writeBytesLE b o w v).get! j =
      if o ≤ j ∧ j < o + w.bytes.toNat then selByte v (j - o) else b.get! j := by
  split
  · rename_i h
    exact writeBytesLE_get!_in b o j w v h.1 h.2 (by omega)
  · rename_i h
    exact Ir.writeBytesLE_get!_out b o j w v (by omega)

/-! ## Symbolic cells and the machine relation -/

/-- The symbolic content of byte `j` of a region. -/
def St.cell (cx : Ctx) (σ : St) : Rgn → Nat → E
  | .stack, j => (Log.byteAt σ.stack j).getD (.k 0)
  | .heap, j => (Log.byteAt σ.heap j).getD (.k 0)
  | .input, j =>
    match Log.byteAt σ.input j with
    | some e => e
    | none =>
      match lookup cx.known j with
      | some v => .k v.toUInt64
      | none => .byte j
  | .rodata, j =>
    match lookup cx.ro j with
    | some v => .k v.toUInt64
    | none => .k 0

theorem St.byte_rw (cx : Ctx) (σ : St) (r : Rgn) (hr : r ≠ .rodata) (j : Nat) :
    σ.byte cx r j = .ok (σ.cell cx r j) := by
  cases r
  · rfl
  · simp only [St.byte, St.cell]
    cases Log.byteAt σ.input j with
    | some e => rfl
    | none =>
      dsimp only
      cases lookup cx.known j <;> rfl
  · rfl
  · exact absurd rfl hr

theorem St.byte_ro {cx : Ctx} {σ : St} {j : Nat} {e : E} (h : σ.byte cx .rodata j = .ok e) :
    ∃ v, lookup cx.ro j = some v ∧ e = .k v.toUInt64 := by
  simp only [St.byte] at h
  cases hl : lookup cx.ro j with
  | none => rw [hl] at h; cases h
  | some v => rw [hl] at h; cases h; exact ⟨v, rfl, rfl⟩

def Ctx.shape (cx : Ctx) : Rgn → Shape
  | .stack => cx.stack
  | .heap => cx.heap
  | .input => cx.input
  | .rodata => cx.rodata

def rgnData (m : GuestMem) : Rgn → ByteArray
  | .stack => m.stack.data
  | .heap => m.heap.data
  | .input => m.input.data
  | .rodata => m.rodata.data

/-- A writable region whose bytes are the symbolic cells under `ρ`. -/
structure Region (ρ : Env) (sh : Shape) (r : MemRegion) (cell : Nat → E) : Prop where
  vaddr : r.vaddr = sh.vaddr
  size : r.data.size = sh.size
  writable : r.writable = true
  bytes : ∀ j, j < sh.size → r.data.get! j = ((cell j).eval ρ).toUInt8

/-- The read-only region holds every byte the context names. -/
structure RoRegion (cx : Ctx) (r : MemRegion) : Prop where
  vaddr : r.vaddr = cx.rodata.vaddr
  size : r.data.size = cx.rodata.size
  bytes : ∀ j v, lookup cx.ro j = some v → j < cx.rodata.size → r.data.get! j = v

structure FrameRel (ρ : Env) (fr : Frame) (cf : CallFrame) : Prop where
  r6 : cf.savedR6 = fr.r6.eval ρ
  r7 : cf.savedR7 = fr.r7.eval ρ
  r8 : cf.savedR8 = fr.r8.eval ρ
  r9 : cf.savedR9 = fr.r9.eval ρ
  r10 : cf.savedR10 = fr.r10.eval ρ
  ret : cf.returnPc = fr.ret

structure Rel (cx : Ctx) (ρ : Env) (c0 : Int) (σ : St) (s : VmState) : Prop where
  pc : s.pc = σ.pc
  nregs : s.regs.size = 11
  nsym : σ.regs.size = 11
  regs : ∀ i, i < 11 → s.regs[i]! = (σ.regs[i]!).eval ρ
  nframes : s.frames.size = σ.frames.size
  frames : ∀ i, i < σ.frames.size → FrameRel ρ σ.frames[i]! s.frames[i]!
  cu : s.cu.toInt = c0 - σ.used
  stack : Region ρ cx.stack s.mem.stack (σ.cell cx .stack)
  heap : Region ρ cx.heap s.mem.heap (σ.cell cx .heap)
  input : Region ρ cx.input s.mem.input (σ.cell cx .input)
  rodata : RoRegion cx s.mem.rodata

/-! ## Region dispatch -/

theorem offsetOf_shape {r : MemRegion} {sh : Shape} (hv : r.vaddr = sh.vaddr)
    (hs : r.data.size = sh.size) (a l : UInt64) : r.offsetOf a l = sh.offsetOf a l := by
  unfold MemRegion.offsetOf Shape.offsetOf
  rw [hv, hs]

theorem offsetOfGapped_shape {r : MemRegion} {sh : Shape} (hv : r.vaddr = sh.vaddr)
    (hs : r.data.size = sh.size) (fs : Nat) (a l : UInt64) :
    r.offsetOfGapped fs a l = sh.offsetOfGapped fs a l := by
  unfold MemRegion.offsetOfGapped Shape.offsetOfGapped
  rw [offsetOf_shape hv hs, hv, hs]

theorem gapFault_shape {r : MemRegion} {sh : Shape} (hv : r.vaddr = sh.vaddr)
    (hs : r.data.size = sh.size) (cfg : AgaveConfig) (a l : UInt64) :
    r.isStackGapFault cfg a l = sh.isStackGapFault cfg a l := by
  unfold MemRegion.isStackGapFault Shape.isStackGapFault
  rw [hv, hs]

theorem Shape.offsetOf_fit {sh : Shape} {a l : UInt64} {o : Nat} (h : sh.offsetOf a l = some o) :
    o + l.toNat ≤ sh.size := by
  unfold Shape.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h; assumption
    · cases h
  · cases h

theorem Shape.offsetOfGapped_fit {sh : Shape} {fs : Nat} {a l : UInt64} {o : Nat}
    (h : sh.offsetOfGapped fs a l = some o) : o + l.toNat ≤ sh.size := by
  unfold Shape.offsetOfGapped at h
  split at h
  · exact Shape.offsetOf_fit h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h
    · cases h

theorem Region.offsetOf {ρ : Env} {sh : Shape} {r : MemRegion} {cell : Nat → E}
    (h : Region ρ sh r cell) (a l : UInt64) : r.offsetOf a l = sh.offsetOf a l :=
  offsetOf_shape h.vaddr h.size a l

theorem RoRegion.offsetOf {cx : Ctx} {r : MemRegion} (h : RoRegion cx r) (a l : UInt64) :
    r.offsetOf a l = cx.rodata.offsetOf a l :=
  offsetOf_shape h.vaddr h.size a l

theorem readOff_eq (d : ByteArray) (w : MemWidth) (off : Nat) :
    (match w with
      | .b1 => some (d.get! off).toUInt64
      | .b2 => some (readU16LE d off).toUInt64
      | .b4 => some (readU32LE d off).toUInt64
      | .b8 => some (readU64LE d off)) = some (readInput d w off) := by
  cases w <;> rfl

/-- A symbolic load address resolves to the same region and offset in the
reference memory, which returns the little-endian read there. -/
theorem load_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a : UInt64} {w : MemWidth} {r : Rgn} {o : Nat}
    (h : loadRegion cx a w.bytes = some (r, o)) :
    s.mem.loadWithCfg cx.cfg w a = some (readInput (rgnData s.mem r) w o) ∧
      o + w.bytes.toNat ≤ (cx.shape r).size := by
  have hs := hR.stack.offsetOf
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  have hro := hR.rodata.offsetOf
  have hg := offsetOfGapped_shape hR.stack.vaddr hR.stack.size
  have hf := gapFault_shape hR.stack.vaddr hR.stack.size
  unfold loadRegion at h
  unfold GuestMem.loadWithCfg GuestMem.load
  cases hgap : cx.cfg.enableStackFrameGaps
  · simp only [hgap, Bool.not_false, ↓reduceIte, readRegion] at h ⊢
    simp only [hs, hi, hh, hro]
    cases h1 : cx.stack.offsetOf a w.bytes with
    | some o' =>
      rw [h1] at h; cases h
      exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h1⟩
    | none =>
      rw [h1] at h
      cases h2 : cx.input.offsetOf a w.bytes with
      | some o' =>
        rw [h2] at h; cases h
        exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h2⟩
      | none =>
        rw [h2] at h
        cases h3 : cx.heap.offsetOf a w.bytes with
        | some o' =>
          rw [h3] at h; cases h
          exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h3⟩
        | none =>
          rw [h3] at h
          cases h4 : cx.rodata.offsetOf a w.bytes with
          | some o' =>
            rw [h4] at h; cases h
            exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h4⟩
          | none => rw [h4] at h; cases h
  · simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [hg, hf, hi, hh, hro]
    cases h1 : cx.stack.offsetOfGapped cx.cfg.stackFrameSize a w.bytes with
    | some o' =>
      rw [h1] at h; cases h
      exact ⟨by cases w <;> rfl, Shape.offsetOfGapped_fit h1⟩
    | none =>
      rw [h1] at h
      dsimp only at h ⊢
      cases h0 : cx.stack.isStackGapFault cx.cfg a w.bytes with
      | true => rw [h0] at h; cases h
      | false =>
        rw [h0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h2 : cx.input.offsetOf a w.bytes with
        | some o' =>
          rw [h2] at h; cases h
          exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h2⟩
        | none =>
          rw [h2] at h
          cases h3 : cx.heap.offsetOf a w.bytes with
          | some o' =>
            rw [h3] at h; cases h
            exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h3⟩
          | none =>
            rw [h3] at h
            cases h4 : cx.rodata.offsetOf a w.bytes with
            | some o' =>
              rw [h4] at h; cases h
              exact ⟨by cases w <;> rfl, Shape.offsetOf_fit h4⟩
            | none => rw [h4] at h; cases h

def setRgn (m : GuestMem) : Rgn → ByteArray → GuestMem
  | .stack, d => { m with stack := { m.stack with data := d } }
  | .heap, d => { m with heap := { m.heap with data := d } }
  | .input, d => { m with input := { m.input with data := d } }
  | .rodata, _ => m

/-- A symbolic store address resolves to the same writable region and
offset in the reference memory. -/
theorem store_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a v : UInt64} {w : MemWidth} {r : Rgn} {o : Nat}
    (h : storeRegion cx a w.bytes = some (r, o)) :
    r ≠ .rodata ∧
      s.mem.storeWithCfg cx.cfg w a v = some (setRgn s.mem r (writeBytesLE (rgnData s.mem r) o w v)) ∧
      o + w.bytes.toNat ≤ (cx.shape r).size := by
  have hs := hR.stack.offsetOf
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  have hg := offsetOfGapped_shape hR.stack.vaddr hR.stack.size
  have hf := gapFault_shape hR.stack.vaddr hR.stack.size
  have ws := hR.stack.writable
  have wi := hR.input.writable
  have wh := hR.heap.writable
  unfold storeRegion at h
  unfold GuestMem.storeWithCfg GuestMem.store
  cases hgap : cx.cfg.enableStackFrameGaps
  · simp only [hgap, Bool.not_false, ↓reduceIte, writeRegion] at h ⊢
    simp only [hs, hi, hh, ws, wi, wh, ↓reduceIte]
    cases h1 : cx.stack.offsetOf a w.bytes with
    | some o' =>
      rw [h1] at h; cases h
      exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOf_fit h1⟩
    | none =>
      rw [h1] at h
      cases h2 : cx.input.offsetOf a w.bytes with
      | some o' =>
        rw [h2] at h; cases h
        exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOf_fit h2⟩
      | none =>
        rw [h2] at h
        cases h3 : cx.heap.offsetOf a w.bytes with
        | some o' =>
          rw [h3] at h; cases h
          exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOf_fit h3⟩
        | none => rw [h3] at h; cases h
  · simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [hg, hf, hi, hh, ws, wi, wh, ↓reduceIte]
    cases h1 : cx.stack.offsetOfGapped cx.cfg.stackFrameSize a w.bytes with
    | some o' =>
      rw [h1] at h; cases h
      exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOfGapped_fit h1⟩
    | none =>
      rw [h1] at h
      dsimp only at h ⊢
      cases h0 : cx.stack.isStackGapFault cx.cfg a w.bytes with
      | true => rw [h0] at h; cases h
      | false =>
        rw [h0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h2 : cx.input.offsetOf a w.bytes with
        | some o' =>
          rw [h2] at h; cases h
          exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOf_fit h2⟩
        | none =>
          rw [h2] at h
          cases h3 : cx.heap.offsetOf a w.bytes with
          | some o' =>
            rw [h3] at h; cases h
            exact ⟨by decide, by simp [setRgn, rgnData, ws, wi, wh], Shape.offsetOf_fit h3⟩
          | none => rw [h3] at h; cases h

/-! ## Symbolic loads -/

theorem byte_agree {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Rgn} {j : Nat} {e : E} (h : σ.byte cx r j = .ok e)
    (hj : j < (cx.shape r).size) : (rgnData s.mem r).get! j = (e.eval ρ).toUInt8 := by
  cases r
  · rw [St.byte_rw _ _ _ (by decide)] at h; cases h; exact hR.stack.bytes j hj
  · rw [St.byte_rw _ _ _ (by decide)] at h; cases h; exact hR.input.bytes j hj
  · rw [St.byte_rw _ _ _ (by decide)] at h; cases h; exact hR.heap.bytes j hj
  · obtain ⟨v, hl, rfl⟩ := St.byte_ro h
    simp only [E.eval, UInt8.toUInt8_toUInt64]
    exact hR.rodata.bytes j v hl hj

theorem window_congr8 (w : MemWidth) (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : UInt8)
    (h0 : x0 = y0)
    (h1 : 1 < w.bytes.toNat → x1 = y1) (h2 : 2 < w.bytes.toNat → x2 = y2)
    (h3 : 3 < w.bytes.toNat → x3 = y3) (h4 : 4 < w.bytes.toNat → x4 = y4)
    (h5 : 5 < w.bytes.toNat → x5 = y5) (h6 : 6 < w.bytes.toNat → x6 = y6)
    (h7 : 7 < w.bytes.toNat → x7 = y7) :
    readInput (window x0 x1 x2 x3 x4 x5 x6 x7) w 0 =
      readInput (window y0 y1 y2 y3 y4 y5 y6 y7) w 0 := by
  subst h0
  exact window_congr w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7

theorem load_eval {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Rgn} {o : Nat} {w : MemWidth} {e : E}
    (hld : σ.load cx r o w = .ok e) (hfit : o + w.bytes.toNat ≤ (cx.shape r).size) :
    e.eval ρ = readInput (rgnData s.mem r) w o := by
  unfold St.load at hld
  simp only [bind, Except.bind, pure, Except.pure] at hld
  repeat (split at hld; · cases hld)
  rename_i _ e0 g0 _ e1 g1 _ e2 g2 _ e3 g3 _ e4 g4 _ e5 g5 _ e6 g6 _ e7 g7
  cases hld
  have key : ∀ i e', i < w.bytes.toNat →
      (if i < w.bytes.toNat then σ.byte cx r (o + i) else .ok (.k 0)) = .ok e' →
      (rgnData s.mem r).get! (o + i) = (e'.eval ρ).toUInt8 := fun i e' hi g => by
    rw [ite_eq_left hi] at g
    exact byte_agree hR g (by omega)
  have hn : 0 < w.bytes.toNat := by cases w <;> decide
  rw [mkCat_eval]
  simp only [E.eval]
  rw [readInput_window]
  symm
  exact window_congr8 w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (key 0 e0 hn g0)
    (fun h => key 1 e1 h g1) (fun h => key 2 e2 h g2) (fun h => key 3 e3 h g3)
    (fun h => key 4 e4 h g4) (fun h => key 5 e5 h g5) (fun h => key 6 e6 h g6)
    (fun h => key 7 e7 h g7)

/-! ## Symbolic stores -/

theorem cell_write_same (cx : Ctx) (σ : St) (r : Rgn) (hr : r ≠ .rodata) (o : Nat) (w : MemWidth)
    (v : E) (j : Nat) :
    (σ.write r o w v).cell cx r j =
      if o ≤ j ∧ j < o + w.bytes.toNat then mkBsel (j - o) v else σ.cell cx r j := by
  cases r
  all_goals first | exact absurd rfl hr | skip
  all_goals simp only [St.write, St.cell, Log.byteAt]
  all_goals by_cases hin : o ≤ j ∧ j < o + w.bytes.toNat <;> simp [hin]

theorem cell_write_other (cx : Ctx) (σ : St) {r r' : Rgn} (h : r' ≠ r) (o : Nat) (w : MemWidth)
    (v : E) (j : Nat) : (σ.write r o w v).cell cx r' j = σ.cell cx r' j := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem Region.write {ρ : Env} {sh : Shape} {r : MemRegion} {cell : Nat → E}
    (h : Region ρ sh r cell) (o : Nat) (w : MemWidth) (e : E)
    (hfit : o + w.bytes.toNat ≤ sh.size) :
    Region ρ sh { r with data := writeBytesLE r.data o w (e.eval ρ) }
      (fun j => if o ≤ j ∧ j < o + w.bytes.toNat then mkBsel (j - o) e else cell j) := by
  refine ⟨h.vaddr, by rw [writeBytesLE_size]; exact h.size, h.writable, fun j hj => ?_⟩
  dsimp only
  rw [writeBytesLE_get! _ _ _ _ _ (by rw [h.size]; exact hfit)]
  split
  · rw [mkBsel_eval]; rfl
  · exact h.bytes j hj

theorem Rel.write {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Rgn} (hr : r ≠ .rodata) {o : Nat} {w : MemWidth} (e : E)
    (hfit : o + w.bytes.toNat ≤ (cx.shape r).size) :
    Rel cx ρ c0 (σ.write r o w e)
      { s with mem := setRgn s.mem r (writeBytesLE (rgnData s.mem r) o w (e.eval ρ)) } := by
  have same := funext (cell_write_same cx σ r hr o w e)
  cases r
  · refine { hR with stack := ?_, heap := hR.heap, input := hR.input }
    rw [same]; exact hR.stack.write o w e hfit
  · refine { hR with stack := hR.stack, heap := hR.heap, input := ?_ }
    rw [same]; exact hR.input.write o w e hfit
  · refine { hR with stack := hR.stack, heap := ?_, input := hR.input }
    rw [same]; exact hR.heap.write o w e hfit
  · exact absurd rfl hr

/-! ## Arithmetic -/

theorem totalOp_some {ver : Version} {w32 imm : Bool} {op : AluOp} (h : totalOp w32 op = true)
    (a b : UInt64) : ∃ v, evalAlu ver w32 imm op a b = some v := by
  cases w32 <;> cases op <;> simp [totalOp, evalAlu, evalAlu64, evalAlu32] at h ⊢ <;> split <;> simp

theorem divisorOk_some {ver : Version} {w32 imm : Bool} {op : AluOp} {y : UInt64}
    (h : divisorOk ver w32 imm op y = true) (a : UInt64) :
    ∃ v, evalAlu ver w32 imm op a y = some v := by
  unfold divisorOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hop, hy⟩ := h
  cases w32 <;> cases op <;> first | exact absurd hop (by decide) | simp_all [evalAlu, evalAlu64, evalAlu32]

theorem mkAlu_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {a b e : E} (ρ : Env)
    (hv : ρ.ver = ver) (h : mkAlu ver w32 imm op a b = .ok e) :
    evalAlu ver w32 imm op (a.eval ρ) (b.eval ρ) = some (e.eval ρ) := by
  unfold mkAlu at h
  split at h
  · rename_i x y
    split at h
    · rename_i v hv'
      cases h; exact hv'
    · cases h
  · rename_i hnk
    split at h
    · rename_i hm
      cases h
      revert hm
      cases w32 <;> cases op <;> intro hm <;> first | rfl | exact absurd hm (by decide)
    · split at h
      · rename_i ht
        cases h
        obtain ⟨v, hv'⟩ := totalOp_some (ver := ver) (imm := imm) ht (a.eval ρ) (b.eval ρ)
        simp only [E.eval, hv, hv', Option.getD_some]
      · split at h
        · rename_i y
          split at h
          · rename_i hd
            cases h
            obtain ⟨v, hv'⟩ := divisorOk_some (imm := imm) hd (a.eval ρ)
            simp only [E.eval, hv, hv', Option.getD_some]
          · cases h
        · cases h

end Trjitt.Decompile.Sym
