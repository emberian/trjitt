import Trjitt.Decompile.SymSound
import Trjitt.Decompile.Contract

/-!
# Soundness of the symbolic executor, part 2: the machine relation

`Rel cx ρ c0 σ s` says that the reference state `s` is the instance of the
symbolic state `σ` under the environment `ρ`: same PC and call depth,
registers and saved registers evaluate to the concrete words, every byte of
the stack, heap and input regions evaluates to the concrete byte, every byte of each
further input region (`Ctx.ext`, the machine's `extRegions`) evaluates to its byte, every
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
  | .ext i, j => (extByteAt σ.ext i j).getD (inputByte cx (cx.extBase i + j))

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
  · rfl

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
  | .ext i => (cx.ext[i]?.map ExtShape.toShape).getD ⟨0, 0⟩

def rgnData (m : GuestMem) : Rgn → ByteArray
  | .stack => m.stack.data
  | .heap => m.heap.data
  | .input => m.input.data
  | .rodata => m.rodata.data
  | .ext i => (m.extRegions[i]!).data

/-- A writable region whose bytes are the symbolic cells under `ρ`. -/
structure Region (ρ : Env) (sh : Shape) (r : MemRegion) (cell : Nat → E) : Prop where
  vaddr : r.vaddr = sh.vaddr
  size : r.data.size = sh.size
  writable : r.writable = true
  bytes : ∀ j, j < sh.size → r.data.get! j = ((cell j).eval ρ).toUInt8

/-- A further input region whose bytes are the symbolic cells under `ρ`. -/
structure XRegion (ρ : Env) (sh : ExtShape) (r : MemRegion) (cell : Nat → E) : Prop where
  vaddr : r.vaddr = sh.vaddr
  size : r.data.size = sh.size
  writable : r.writable = sh.writable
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
  next : s.mem.extRegions.size = cx.ext.size
  ext : ∀ i, i < cx.ext.size → XRegion ρ cx.ext[i]! s.mem.extRegions[i]! (σ.cell cx (.ext i))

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

theorem sliceOffset_shape {r : MemRegion} {sh : Shape} (hv : r.vaddr = sh.vaddr)
    (hs : r.data.size = sh.size) (cfg : AgaveConfig) (a l : UInt64) :
    r.sliceOffset cfg a l = sh.sliceOffset cfg a l := by
  unfold MemRegion.sliceOffset Shape.sliceOffset
  rw [offsetOf_shape hv hs, hv, hs]

theorem Shape.sliceOffset_of_nogap {sh : Shape} {cfg : AgaveConfig}
    (h : cfg.enableStackFrameGaps = false) (a l : UInt64) :
    sh.sliceOffset cfg a l = sh.offsetOf a l := by
  simp [Shape.sliceOffset, h]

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

theorem Shape.sliceOffset_fit {sh : Shape} {cfg : AgaveConfig} {a l : UInt64} {o : Nat}
    (h : sh.sliceOffset cfg a l = some o) : o + l.toNat ≤ sh.size := by
  unfold Shape.sliceOffset at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h
    · cases h
  · exact Shape.offsetOf_fit h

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

def setRgn (m : GuestMem) : Rgn → ByteArray → GuestMem
  | .stack, d => { m with stack := { m.stack with data := d } }
  | .heap, d => { m with heap := { m.heap with data := d } }
  | .input, d => { m with input := { m.input with data := d } }
  | .rodata, _ => m
  | .ext i, d => { m with extRegions := m.extRegions.set! i { m.extRegions[i]! with data := d } }

/-! ## Further input regions -/

theorem extFindGo_eq (exts : Array MemRegion) (shs : Array ExtShape) (hn : exts.size = shs.size)
    (hv : ∀ i, i < shs.size → (exts[i]!).vaddr = (shs[i]!).vaddr ∧ (exts[i]!).data.size = (shs[i]!).size)
    (a l : UInt64) (k : Nat) : findExtRegionIdxGo exts a l k = extFindGo shs a l k := by
  unfold findExtRegionIdxGo extFindGo
  by_cases hk : k < shs.size
  · have hk' : k < exts.size := hn ▸ hk
    rw [dif_pos hk', dif_pos hk]
    obtain ⟨h1, h2⟩ := hv k hk
    rw [getElem!_pos exts k hk', getElem!_pos shs k hk] at h1 h2
    have e : exts[k].offsetOf a l = shs[k].toShape.offsetOf a l := offsetOf_shape h1 h2 a l
    rw [e]
    cases shs[k].toShape.offsetOf a l with
    | some _ => rfl
    | none => exact extFindGo_eq exts shs hn hv a l (k + 1)
  · rw [dif_neg (by omega), dif_neg hk]
termination_by shs.size - k

theorem extFindGo_spec {shs : Array ExtShape} {a l : UInt64} :
    ∀ k i o, extFindGo shs a l k = some (i, o) →
      ∃ h : i < shs.size, shs[i].toShape.offsetOf a l = some o := by
  intro k i o h
  unfold extFindGo at h
  split at h
  · rename_i hk
    split at h
    · rename_i o' ho
      cases h
      exact ⟨hk, ho⟩
    · exact extFindGo_spec (k + 1) i o h
  · cases h
termination_by k => shs.size - k

theorem Rel.extFind {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) (a l : UInt64) :
    findExtRegionIdx s.mem.extRegions a l = cx.extFind a l :=
  extFindGo_eq _ _ hR.next (fun i hi => ⟨(hR.ext i hi).vaddr, (hR.ext i hi).size⟩) a l 0

theorem Rel.extFound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a l : UInt64} {i o : Nat} (h : cx.extFind a l = some (i, o)) :
    ∃ hi : i < cx.ext.size, s.mem.extRegions.isEmpty = false ∧
      (cx.shape (.ext i)) = cx.ext[i].toShape ∧ o + l.toNat ≤ cx.ext[i].size := by
  obtain ⟨hi, ho⟩ := extFindGo_spec 0 i o h
  refine ⟨hi, ?_, by simp [Ctx.shape, hi], Shape.offsetOf_fit ho⟩
  rw [Array.isEmpty_eq_false_iff, ne_eq, ← Array.size_eq_zero_iff, hR.next]
  omega

/-- A load the shapes place in a further input region reads it in the machine. -/
theorem ext_load_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a : UInt64} {w : MemWidth} {r : Rgn} {o : Nat}
    (h : extLoad cx a w.bytes = some (r, o)) :
    (if s.mem.extRegions.isEmpty then none else loadExtRegions s.mem.extRegions w a) =
        some (readInput (rgnData s.mem r) w o) ∧
      o + w.bytes.toNat ≤ (cx.shape r).size := by
  unfold extLoad at h
  cases hf : cx.extFind a w.bytes with
  | none => rw [hf] at h; cases h
  | some p =>
    obtain ⟨i, o'⟩ := p
    rw [hf] at h; cases h
    obtain ⟨hi, hne, hsh, hfit⟩ := hR.extFound hf
    refine ⟨?_, by rw [hsh]; exact hfit⟩
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, loadExtRegions, hne, hR.extFind, hf, rgnData]
    cases w <;> rfl

/-- A store the shapes place in a further input region writes it in the machine. -/
theorem ext_store_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a v : UInt64} {w : MemWidth} {r : Rgn} {o : Nat}
    (h : extStore cx a w.bytes = some (r, o)) :
    r ≠ .rodata ∧
      (if s.mem.extRegions.isEmpty then none else
        match s.mem.rodata.offsetOf a w.bytes with
        | some _ => none
        | none =>
          match storeExtRegions s.mem.extRegions w a v with
          | some exts' => some { s.mem with extRegions := exts' }
          | none => none) =
        some (setRgn s.mem r (writeBytesLE (rgnData s.mem r) o w v)) ∧
      o + w.bytes.toNat ≤ (cx.shape r).size := by
  unfold extStore at h
  rw [← hR.rodata.offsetOf] at h
  cases hro : s.mem.rodata.offsetOf a w.bytes with
  | some _ => rw [hro] at h; cases h
  | none =>
    rw [hro] at h
    dsimp only at h
    cases hf : cx.extFind a w.bytes with
    | none => rw [hf] at h; cases h
    | some p =>
      obtain ⟨i, o'⟩ := p
      rw [hf] at h
      dsimp only at h
      obtain ⟨hi, hne, hsh, hfit⟩ := hR.extFound hf
      have hw : (cx.ext[i]?.map (·.writable)).getD false = cx.ext[i].writable := by
        simp [hi]
      rw [hw] at h
      split at h
      · rename_i hwr
        cases h
        refine ⟨fun h => Rgn.noConfusion h, ?_, by rw [hsh]; exact hfit⟩
        have hmw : (s.mem.extRegions[i]!).writable = true := by
          rw [(hR.ext i hi).writable, getElem!_pos cx.ext i hi]; exact hwr
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, storeExtRegions, hne, hR.extFind, hf, hmw,
          setRgn, rgnData]
      · cases h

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
  · simp only [hgap, Bool.not_false, ↓reduceIte, readRegion, Shape.sliceOffset_of_nogap hgap] at h ⊢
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
          | none => rw [h4] at h; exact ext_load_dispatch hR h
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
            | none => rw [h4] at h; exact ext_load_dispatch hR h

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
  · simp only [hgap, Bool.not_false, ↓reduceIte, writeRegion, Shape.sliceOffset_of_nogap hgap] at h ⊢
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
        | none => rw [h3] at h; exact ext_store_dispatch hR h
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
          | none => rw [h3] at h; exact ext_store_dispatch hR h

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
  · rename_i i
    rw [St.byte_rw _ _ _ (fun h => Rgn.noConfusion h)] at h; cases h
    by_cases hi : i < cx.ext.size
    · have hsz : (cx.shape (.ext i)).size = (cx.ext[i]!).size := by
        simp [Ctx.shape, hi, getElem!_pos cx.ext i hi, ExtShape.toShape]
      exact (hR.ext i hi).bytes j (hsz ▸ hj)
    · simp [Ctx.shape, hi] at hj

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
  all_goals simp only [St.write, St.cell, Log.byteAt, extByteAt]
  all_goals by_cases hin : o ≤ j ∧ j < o + w.bytes.toNat <;> simp [hin]

theorem cell_write_other (cx : Ctx) (σ : St) {r r' : Rgn} (h : r' ≠ r) (o : Nat) (w : MemWidth)
    (v : E) (j : Nat) : (σ.write r o w v).cell cx r' j = σ.cell cx r' j := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl | skip
  rename_i a b
  have hne : a ≠ b := fun e => h (by subst e; rfl)
  simp [St.write, St.cell, extByteAt, hne]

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

theorem XRegion.write {ρ : Env} {sh : ExtShape} {r : MemRegion} {cell : Nat → E}
    (h : XRegion ρ sh r cell) (o : Nat) (w : MemWidth) (e : E)
    (hfit : o + w.bytes.toNat ≤ sh.size) :
    XRegion ρ sh { r with data := writeBytesLE r.data o w (e.eval ρ) }
      (fun j => if o ≤ j ∧ j < o + w.bytes.toNat then mkBsel (j - o) e else cell j) := by
  refine ⟨h.vaddr, by rw [writeBytesLE_size]; exact h.size, h.writable, fun j hj => ?_⟩
  dsimp only
  rw [writeBytesLE_get! _ _ _ _ _ (by rw [h.size]; exact hfit)]
  split
  · rw [mkBsel_eval]; rfl
  · exact h.bytes j hj

theorem set!_getElem! (a : Array MemRegion) (i j : Nat) (x : MemRegion) (hi : i < a.size) :
    (a.set! i x)[j]! = if j = i then x else a[j]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; simp [hi]
  · have : ¬ i = j := fun e => h e.symm
    simp [h, this]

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
  · rename_i i
    have hi : i < cx.ext.size := by
      by_cases hn : i < cx.ext.size
      · exact hn
      · have h0 : 0 < w.bytes.toNat := by cases w <;> decide
        simp [Ctx.shape, hn] at hfit
        omega
    have hsz : (cx.shape (.ext i)).size = (cx.ext[i]!).size := by
      simp [Ctx.shape, hi, getElem!_pos cx.ext i hi, ExtShape.toShape]
    have hmi : i < s.mem.extRegions.size := hR.next ▸ hi
    refine { hR with next := by simp [setRgn, Array.set!, hR.next], ext := fun i' hi' => ?_ }
    show XRegion ρ _ (s.mem.extRegions.set! i _)[i']! _
    rw [set!_getElem! _ _ _ _ hmi]
    by_cases e' : i' = i
    · subst e'
      rw [if_pos rfl, same]
      exact (hR.ext i' hi).write o w e (hsz ▸ hfit)
    · rw [if_neg e', funext (cell_write_other cx σ (r := .ext i) (r' := .ext i')
        (fun h => e' (by cases h; rfl)) o w e)]
      exact hR.ext i' hi'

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

/-- An operation `aluC` accepts computes its expression whenever the conditions it assumed hold
(a non-constant divisor is then not zero). -/
theorem aluC_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {a b e : E} {cs : List Cond}
    (ρ : Env) (hv : ρ.ver = ver) (h : aluC ver w32 imm op a b = .ok (e, cs))
    (hc : ∀ x ∈ cs, x.holds ρ) :
    evalAlu ver w32 imm op (a.eval ρ) (b.eval ρ) = some (e.eval ρ) := by
  unfold aluC at h
  split at h
  · cases hm : mkAlu ver w32 imm op a _ with
    | error _ => rw [hm] at h; cases h
    | ok e' => rw [hm] at h; cases h; exact mkAlu_sound ρ hv hm
  · split at h
    · rename_i hop
      cases h
      have hne := hc _ (List.mem_singleton_self _)
      simp only [Cond.holds, E.eval] at hne
      have hd : divisorOk ver w32 imm op (b.eval ρ) = true := by
        have hop' : (op == .div || op == .mod) = true := by revert hop; cases imm <;> simp
        have him : imm = false := by revert hop; cases imm <;> simp
        subst him
        unfold divisorOk
        rw [hop', Bool.true_and]
        revert hne
        cases w32 <;> simp [evalJcc, evalJcc32, evalJcc64]
      obtain ⟨v, hv'⟩ := divisorOk_some hd (a.eval ρ)
      simp only [E.eval, hv, hv', Option.getD_some]
    · cases hm : mkAlu ver w32 imm op a b with
      | error _ => rw [hm] at h; cases h
      | ok e' => rw [hm] at h; cases h; exact mkAlu_sound ρ hv hm

/-- An address `addrOf` takes is the register's value whenever the condition it assumed holds. -/
theorem addrOf_sound {oracle : Option Env} {σ : St} {e : E} {v : UInt64}
    {gs : List UInt64 × List UInt64} {cs : List Cond} {ρ : Env}
    (h : addrOf oracle σ e = .ok (v, gs, cs)) (hc : ∀ x ∈ cs, x.holds ρ) : e.eval ρ = v := by
  unfold addrOf at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
      have := hc _ (List.mem_singleton_self _)
      simpa [Cond.holds, evalJcc, evalJcc64, E.eval] using this
    · split at h
      · cases h
        have := hc _ (List.mem_singleton_self _)
        simpa [Cond.holds, evalJcc, evalJcc64, E.eval] using this
      · cases h

/-- The relation does not look at the address guesses. -/
theorem Rel.guess {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState} (h : Rel cx ρ c0 σ s)
    (a b : List UInt64) : Rel cx ρ c0 { σ with guesses := a, guessed := b } s :=
  ⟨h.pc, h.nregs, h.nsym, h.regs, h.nframes, h.frames, h.cu, h.stack, h.heap, h.input, h.rodata,
    h.next, h.ext⟩

/-! ## Bookkeeping -/

@[simp] theorem St.write_used (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) (v : E) :
    (σ.write r o w v).used = σ.used := by
  cases r <;> rfl

theorem Rel.reg {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Reg} (hr : regOk r = true) : s.getReg r = (σ.reg r).eval ρ :=
  hR.regs r.toNat (by simpa [regOk] using hr)

theorem Rel.put {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {d : Reg} (hd : regOk d = true) (e : E) :
    Rel cx ρ c0 (σ.put d e) (s.setReg d (e.eval ρ)) := by
  have hd' : d.toNat < 11 := by simpa [regOk] using hd
  refine { hR with nregs := ?_, nsym := ?_, regs := ?_ }
  · simp only [VmState.setReg, array_set_bang_size, hR.nregs]
  · simp only [St.put, array_set_bang_size, hR.nsym]
  · intro i hi
    simp only [VmState.setReg, St.put]
    by_cases h : d.toNat = i
    · subst h
      rw [getElem_bang_set_bang_self _ _ _ (by rw [hR.nregs]; exact hd'),
        getElem_bang_set_bang_self _ _ _ (by rw [hR.nsym]; exact hd')]
    · rw [getElem_bang_set_bang_ne _ _ _ _ h, getElem_bang_set_bang_ne _ _ _ _ h]
      exact hR.regs i hi

theorem Rel.jump {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {n m : Nat} (h : m = n) :
    Rel cx ρ c0 { σ with pc := n } { s with pc := m } :=
  { hR with pc := h }

theorem cu_pred {x : Int64} (h : ¬x ≤ 0) : (x - 1).toInt = x.toInt - 1 := by
  have hl := x.toInt_lt
  have hg : 0 < x.toInt := by
    have := mt Int64.le_iff_toInt_le.mpr h
    change ¬x.toInt ≤ 0 at this
    omega
  rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]

theorem Rel.tick {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) (hb : σ.used + 1 ≤ c0) :
    ¬s.cu ≤ 0 ∧ Rel cx ρ c0 { σ with used := σ.used + 1, steps := σ.steps + 1 }
      { s with cu := s.cu - 1 } := by
  have hc := hR.cu
  have hpos : ¬s.cu ≤ 0 := by
    intro h
    have := Int64.le_iff_toInt_le.mp h
    change s.cu.toInt ≤ 0 at this
    omega
  refine ⟨hpos, { hR with cu := ?_ }⟩
  rw [cu_pred hpos, hc]
  push_cast
  omega

/-- Where the reference step lands, for each symbolic outcome. -/
def Res (cx : Ctx) (ρ : Env) (c0 : Int) : Out → StepOutcome → Prop
  | .next σ, .cont s => Rel cx ρ c0 σ s
  | .exit σ, .halt .ok s => Rel cx ρ c0 σ s
  | _, _ => False

def Out.st : Out → St
  | .next σ => σ
  | .exit σ => σ

/-- The context describes the program: same version and configuration, and
every instruction the context lists is the one the program fetches. -/
structure Agrees (cx : Ctx) (p : VerifiedProgram) : Prop where
  ver : cx.ver = p.version
  cfg : cx.cfg = p.cfg
  code : ∀ pc i, cx.code.fetch pc = some i → Fetch p pc i

theorem mkEndian_eval (ρ : Env) (k : EndianKind) (a : E) :
    (mkEndian k a).eval ρ = evalEndian k (a.eval ρ) := by
  cases a <;> rfl

theorem branch_sound {oracle : Option Env} {σ : St} {hints h' : List Bool} {w32 : Bool}
    {c : JmpCond} {a b : E} {off : Int16} {o : Out} {conds : List Cond} {ρ : Env}
    (h : branch oracle σ hints w32 c a b off = .ok (o, h', conds))
    (hc : ∀ x ∈ conds, x.holds ρ) :
    o = Out.next ({ σ with used := σ.used + 1, steps := σ.steps + 1, pc := if evalJcc w32 c (a.eval ρ) (b.eval ρ) then jumpTargetPc σ.pc off else σ.pc + 1 }) := by
  unfold branch at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
      have := hc _ (List.mem_singleton_self _)
      simp only [Cond.holds] at this
      rw [this]
    · split at h
      · cases h
        have := hc _ (List.mem_singleton_self _)
        simp only [Cond.holds] at this
        rw [this]
      · cases h


/-! ## Call frames -/

theorem push_get! {α : Type} [Inhabited α] (a : Array α) (x : α) (i : Nat) : (a.push x)[i]! = if i < a.size then a[i]! else if i = a.size then x else default := by
  simp only [getElem!_def, Array.getElem?_push]
  by_cases h : i < a.size
  · simp [h, Nat.ne_of_lt h]
  · by_cases h2 : i = a.size
    · simp [h2]
    · simp [h, h2]
theorem pop_get! {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size - 1) : a.pop[i]! = a[i]! := by
  simp only [getElem!_def, Array.getElem?_pop, h, ↓reduceIte]
theorem back?_some {α : Type} [Inhabited α] (a : Array α) (x : α) (h : a.back? = some x) : 0 < a.size ∧ a.back! = x := by
  simp only [Array.back?] at h
  obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
  refine ⟨by omega, ?_⟩
  show a[a.size - 1]! = x
  simp [getElem!_def, h]
theorem back?_none {α : Type} (a : Array α) (h : a.back? = none) : a.size = 0 := by
  simp only [Array.back?] at h
  rw [Array.getElem?_eq_none_iff] at h
  omega

theorem Rel.call {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {fr : Frame} {cf : CallFrame} (hfr : FrameRel ρ fr cf) (n : Nat) :
    Rel cx ρ c0 { σ with frames := σ.frames.push fr, pc := n }
      { s with frames := s.frames.push cf, pc := n } := by
  refine { hR with pc := rfl, nframes := ?_, frames := ?_ }
  · simp [hR.nframes]
  · intro i hi
    simp only [Array.size_push] at hi
    rw [push_get!, push_get!, hR.nframes]
    by_cases h : i < σ.frames.size
    · simp only [h, ↓reduceIte]; exact hR.frames i h
    · have hi' : i = σ.frames.size := by omega
      subst hi'
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hfr

theorem Rel.ret {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {n m : Nat} (h : m = n) :
    Rel cx ρ c0 { σ with frames := σ.frames.pop, pc := n }
      { s with frames := s.frames.pop, pc := m } := by
  refine { hR with pc := h, nframes := ?_, frames := ?_ }
  · simp [hR.nframes]
  · intro i hi
    simp only [Array.size_pop] at hi
    rw [pop_get! _ _ hi, pop_get! _ _ (by rw [hR.nframes]; exact hi)]
    exact hR.frames i (by omega)

/-! ## Syscall slices -/


theorem utf8_go_congr (buf buf' : ByteArray) : ∀ (r idx idx' : Nat),
    (∀ i, i < r → buf.get! (idx + i) = buf'.get! (idx' + i)) →
    isValidUtf8Slice.go buf r idx = isValidUtf8Slice.go buf' r idx' := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
  intro idx idx' hk
  have ih' : ∀ m, m < r → ∀ d, d + m ≤ r →
      isValidUtf8Slice.go buf m (idx + d) = isValidUtf8Slice.go buf' m (idx' + d) := by
    intro m hm d hd
    exact ih m hm _ _ (fun i hi => by
      have := hk (d + i) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this)
  match r, hk, ih' with
  | 0, _, _ => rfl
  | 1, hk, ih' =>
    have h0 : buf.get! idx = buf'.get! idx' := by simpa using hk 0 (by omega)
    simp only [isValidUtf8Slice.go, h0]
  | 2, hk, ih' =>
    have h0 : buf.get! idx = buf'.get! idx' := by simpa using hk 0 (by omega)
    simp only [isValidUtf8Slice.go, h0, hk 1 (by omega)]
  | 3, hk, ih' =>
    have h0 : buf.get! idx = buf'.get! idx' := by simpa using hk 0 (by omega)
    conv => lhs; rw [isValidUtf8Slice.go]
    conv => rhs; rw [isValidUtf8Slice.go]
    dsimp only
    rw [h0, hk 1 (by omega), hk 2 (by omega),
      ih' 2 (by omega) 1 (by omega), ih' 1 (by omega) 2 (by omega), ih' 0 (by omega) 3 (by omega)]
  | n + 4, hk, ih' =>
    have h0 : buf.get! idx = buf'.get! idx' := by simpa using hk 0 (by omega)
    conv => lhs; rw [isValidUtf8Slice.go]
    conv => rhs; rw [isValidUtf8Slice.go]
    dsimp only
    rw [h0, hk 1 (by omega), hk 2 (by omega), hk 3 (by omega),
      ih' (n + 3) (by omega) 1 (by omega), ih' (n + 2) (by omega) 2 (by omega),
      ih' (n + 1) (by omega) 3 (by omega), ih' n (by omega) 4 (by omega)]

theorem utf8_congr {buf buf' : ByteArray} {off off' n : Nat}
    (hk : ∀ i, i < n → buf.get! (off + i) = buf'.get! (off' + i)) :
    isValidUtf8Slice buf off n = isValidUtf8Slice buf' off' n :=
  utf8_go_congr buf buf' n off off' hk

def Rgn.id : Rgn → MemRegionId
  | .stack => .stack
  | .heap => .heap
  | .input => .input
  | .rodata => .rodata
  | .ext _ => .rodata

/-- The regions a syscall slice resolves to: the stack, the heap and the first input region. -/
def Rgn.flat : Rgn → Bool
  | .stack | .heap | .input => true
  | _ => false

theorem getRegion_id (m : GuestMem) (r : Rgn) (hr : r.flat = true) :
    (getRegion m r.id).data = rgnData m r := by
  cases r <;> first | rfl | cases hr

/-- A symbolic syscall source slice resolves as `resolveReadSlice` does, in any region, the
further input regions included. -/
theorem resolve_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : readRegion cx a len = some (r, o)) (hz : len ≠ 0) :
    resolveReadSlice cx.cfg s.mem a len = some (rgnData s.mem r, o) ∧ o + len.toNat ≤ (cx.shape r).size := by
  have hs := sliceOffset_shape hR.stack.vaddr hR.stack.size cx.cfg
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  have hro := hR.rodata.offsetOf
  unfold readRegion at h
  unfold resolveReadSlice
  simp only [beq_iff_eq, hz, ↓reduceIte, hs, hi, hh, hro]
  cases h1 : cx.stack.sliceOffset cx.cfg a len with
  | some o' => rw [h1] at h; cases h; exact ⟨rfl, Shape.sliceOffset_fit h1⟩
  | none =>
    rw [h1] at h
    cases h2 : cx.input.offsetOf a len with
    | some o' => rw [h2] at h; cases h; exact ⟨rfl, Shape.offsetOf_fit h2⟩
    | none =>
      rw [h2] at h
      cases h3 : cx.heap.offsetOf a len with
      | some o' => rw [h3] at h; cases h; exact ⟨rfl, Shape.offsetOf_fit h3⟩
      | none =>
        rw [h3] at h
        cases h4 : cx.rodata.offsetOf a len with
        | some o' => rw [h4] at h; cases h; exact ⟨rfl, Shape.offsetOf_fit h4⟩
        | none =>
          rw [h4] at h
          unfold extLoad at h
          rw [hR.extFind]
          cases hf : cx.extFind a len with
          | none => rw [hf] at h; cases h
          | some p =>
            obtain ⟨i, o'⟩ := p
            rw [hf] at h; cases h
            obtain ⟨_, _, hsh, hfit⟩ := hR.extFound hf
            exact ⟨rfl, by rw [hsh]; exact hfit⟩

/-- A symbolic syscall destination slice is located as `Contract.locate` does. -/
theorem locate_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : writeRegion cx a len = some (r, o)) :
    r ≠ .rodata ∧ Contract.locate cx.cfg s.mem a len = some (r.id, o) ∧
      Contract.writable s.mem r.id = true ∧ o + len.toNat ≤ (cx.shape r).size := by
  have hs := sliceOffset_shape hR.stack.vaddr hR.stack.size cx.cfg
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  unfold writeRegion at h
  unfold Contract.locate
  simp only [hs, hi, hh]
  cases h1 : cx.stack.sliceOffset cx.cfg a len with
  | some o' =>
    rw [h1] at h; cases h
    exact ⟨by decide, rfl, hR.stack.writable, Shape.sliceOffset_fit h1⟩
  | none =>
    rw [h1] at h
    cases h2 : cx.input.offsetOf a len with
    | some o' =>
      rw [h2] at h; cases h
      exact ⟨by decide, rfl, hR.input.writable, Shape.offsetOf_fit h2⟩
    | none =>
      rw [h2] at h
      cases h3 : cx.heap.offsetOf a len with
      | some o' =>
        rw [h3] at h; cases h
        exact ⟨by decide, rfl, hR.heap.writable, Shape.offsetOf_fit h3⟩
      | none => rw [h3] at h; cases h

theorem knownBytes_spec (cx : Ctx) (σ : St) (r : Rgn) (o : Nat) :
    ∀ n bytes, knownBytes cx σ r o n = .ok bytes →
      bytes.length = n ∧ ∀ i, i < n → ∃ v, σ.byte cx r (o + i) = .ok (.k v) ∧ bytes[i]! = v.toUInt8 := by
  intro n
  induction n with
  | zero => intro bytes h; cases h; exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro bytes h
    simp only [knownBytes, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i rest hrest
      obtain ⟨hlen, hall⟩ := ih rest hrest
      split at h
      · cases h
      · rename_i e he
        split at h
        · rename_i v
          cases h
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          by_cases hin : i < n
          · obtain ⟨v', hv', hb⟩ := hall i hin
            refine ⟨v', hv', ?_⟩
            have : (rest ++ [v.toUInt8])[i]! = rest[i]! := by
              simp only [getElem!_def, List.getElem?_append_left (show i < rest.length by omega)]
            rw [this]
            exact hb
          · have : i = n := by omega
            subst this
            refine ⟨v, he, ?_⟩
            simp [getElem!_def, List.getElem?_append_right, hlen]
        · cases h

theorem copyBytes_spec (cx : Ctx) (src : St) (sr : Rgn) (so : Nat) (dr : Rgn) (dO : Nat)
    (hdr : dr ≠ .rodata) : ∀ n σ σ', copyBytes cx src sr so dr dO n σ = .ok σ' →
      σ'.regs = σ.regs ∧ σ'.pc = σ.pc ∧ σ'.frames = σ.frames ∧ σ'.used = σ.used ∧
      σ'.steps = σ.steps ∧
      (∀ r, r ≠ dr → ∀ j, σ'.cell cx r j = σ.cell cx r j) ∧
      (∀ j, ¬(dO ≤ j ∧ j < dO + n) → σ'.cell cx dr j = σ.cell cx dr j) ∧
      (∀ j, dO ≤ j → j < dO + n →
        ∃ e, src.byte cx sr (so + (j - dO)) = .ok e ∧ σ'.cell cx dr j = mkBsel 0 e) := by
  intro n
  induction n with
  | zero =>
    intro σ σ' h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro σ σ' h
    simp only [copyBytes, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i σm hm
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := ih σ σm hm
      split at h
      · cases h
      · rename_i e he
        cases h
        have wpc : ∀ (τ : St) r o w v, (τ.write r o w v).pc = τ.pc := by
          intro τ r o w v; cases r <;> rfl
        have wregs : ∀ (τ : St) r o w v, (τ.write r o w v).regs = τ.regs := by
          intro τ r o w v; cases r <;> rfl
        have wframes : ∀ (τ : St) r o w v, (τ.write r o w v).frames = τ.frames := by
          intro τ r o w v; cases r <;> rfl
        have wsteps : ∀ (τ : St) r o w v, (τ.write r o w v).steps = τ.steps := by
          intro τ r o w v; cases r <;> rfl
        refine ⟨by rw [wregs, e1], by rw [wpc, e2], by rw [wframes, e3],
          by simp only [pure, Except.pure, St.write_used, e4], by rw [wsteps, e5], ?_, ?_, ?_⟩
        · intro r hr j
          rw [cell_write_other _ _ hr, e6 r hr j]
        · intro j hj
          rw [cell_write_same _ _ _ hdr]
          rw [ite_eq_right (by change ¬(dO + n ≤ j ∧ j < dO + n + 1); omega)]
          exact e7 j (by omega)
        · intro j h1 h2
          rw [cell_write_same _ _ _ hdr]
          by_cases hin : dO + n ≤ j
          · have : j = dO + n := by change j < dO + n + 1 at h2; omega
            subst this
            rw [ite_eq_left (by change dO + n ≤ dO + n ∧ dO + n < dO + n + 1; omega)]
            refine ⟨e, ?_, by simp⟩
            rw [show dO + n - dO = n by omega]
            exact he
          · rw [ite_eq_right (by change ¬(dO + n ≤ j ∧ j < dO + n + 1); omega)]
            exact e8 j h1 (by omega)

/-- `sol_memcmp_`'s result without the alignment check (`Contract.CmpOk` with it): register 0
cleared, the units charged, and the four bytes at register 4 the little-endian first signed byte
difference of the two slices. -/
def CmpRes (cfg : AgaveConfig) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (Contract.memCost s).toNat ∧
    ∃ b1 o1 b2 o2 rid off,
      resolveReadSlice cfg s.mem (s.getReg 1) (s.getReg 3) = some (b1, o1) ∧
      resolveReadSlice cfg s.mem (s.getReg 2) (s.getReg 3) = some (b2, o2) ∧
      Contract.locate cfg s.mem (s.getReg 4) 4 = some (rid, off) ∧
      ∀ j < 4, (getRegion t.mem rid).data.get! (off + j) =
        (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (s.getReg 3).toNat).toUInt32).get! j

/-- What the symbolic executor assumes of the handler on each syscall key in `keys` it has a
rule for: whenever the reference preconditions hold (enough compute units, readable sources,
a writable destination, nonoverlapping for `sol_memcpy_`, a stack or heap result at an aligned
offset for `sol_memcmp_`, valid UTF-8 for `sol_log_`), the callee continues and meets its
contract. A key outside `keys` asks nothing. `sys_ok_builtin_on` shows this for
`solanaBuiltinSyscallHandler` and every `keys`. -/
structure SysOkOn (keys : List UInt32) (cfg : AgaveConfig) (sys : SyscallHandler) : Prop where
  memcpy : SYS_SOL_MEMCPY ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 → t.getReg 3 ≤ absDiffU64 (t.getReg 1) (t.getReg 2) ∧
      (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
      ∃ rid off, Contract.locate cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        Contract.writable t.mem rid = true) →
    ∃ t', sys SYS_SOL_MEMCPY t = .cont t' ∧ Contract.CopyOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memmove : SYS_SOL_MEMMOVE ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 →
      (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
      ∃ rid off, Contract.locate cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        Contract.writable t.mem rid = true) →
    ∃ t', sys SYS_SOL_MEMMOVE t = .cont t' ∧ Contract.MoveOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memset : SYS_SOL_MEMSET ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 →
      ∃ rid off, Contract.locate cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        Contract.writable t.mem rid = true) →
    ∃ t', sys SYS_SOL_MEMSET t = .cont t' ∧ Contract.SetOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memcmp : SYS_SOL_MEMCMP ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt → t.getReg 3 ≠ 0 →
    (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 3) = some (buf, o)) →
    (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) →
    (∃ rid off, Contract.locate cfg t.mem (t.getReg 4) 4 = some (rid, off) ∧
      Contract.writable t.mem rid = true ∧ rid ≠ .input ∧ off % 4 = 0) →
    ∃ t', sys SYS_SOL_MEMCMP t = .cont t' ∧ CmpRes cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 4) 4) t t'
  log : SYS_SOL_LOG ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.logCost t).toNat : Int) ≤ t.cu.toInt →
    (∃ buf off, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 2) = some (buf, off) ∧
      isValidUtf8Slice buf off (t.getReg 2).toNat = true) →
    ∃ t', sys SYS_SOL_LOG t = .cont t' ∧ Contract.LogOk cfg t t'

/-- The handler meets every rule the executor has (`allKeys`). -/
abbrev SysOk (cfg : AgaveConfig) (sys : SyscallHandler) : Prop := SysOkOn allKeys cfg sys

/-! ## Region-generic facts for syscalls -/

def rgnOf (m : GuestMem) : Rgn → MemRegion
  | .stack => m.stack
  | .heap => m.heap
  | .input => m.input
  | .rodata => m.rodata
  | .ext i => m.extRegions[i]!

theorem rgnOf_data (m : GuestMem) (r : Rgn) : (rgnOf m r).data = rgnData m r := by
  cases r <;> rfl

theorem Rel.region {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Rgn} (hr : r.flat = true) :
    Region ρ (cx.shape r) (rgnOf s.mem r) (σ.cell cx r) := by
  cases r
  · exact hR.stack
  · exact hR.input
  · exact hR.heap
  · cases hr
  · cases hr

theorem XRegion.congr {ρ : Env} {sh : ExtShape} {r : MemRegion} {c c' : Nat → E}
    (h : XRegion ρ sh r c) (hc : ∀ j, c' j = c j) : XRegion ρ sh r c' :=
  ⟨h.vaddr, h.size, h.writable, fun j hj => by rw [hc]; exact h.bytes j hj⟩

theorem writeRegion_flat {cx : Ctx} {a len : UInt64} {r : Rgn} {o : Nat}
    (h : writeRegion cx a len = some (r, o)) : r.flat = true := by
  unfold writeRegion at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- Rebuild the relation from its parts, one region at a time. -/
theorem Rel.ofRegions {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (pc : s.pc = σ.pc) (nregs : s.regs.size = 11) (nsym : σ.regs.size = 11)
    (regs : ∀ i, i < 11 → s.regs[i]! = (σ.regs[i]!).eval ρ)
    (nframes : s.frames.size = σ.frames.size)
    (frames : ∀ i, i < σ.frames.size → FrameRel ρ σ.frames[i]! s.frames[i]!)
    (cu : s.cu.toInt = c0 - σ.used)
    (reg : ∀ r, r.flat = true → Region ρ (cx.shape r) (rgnOf s.mem r) (σ.cell cx r))
    (rodata : RoRegion cx s.mem.rodata)
    (next : s.mem.extRegions.size = cx.ext.size)
    (ext : ∀ i, i < cx.ext.size → XRegion ρ cx.ext[i]! s.mem.extRegions[i]! (σ.cell cx (.ext i))) :
    Rel cx ρ c0 σ s :=
  ⟨pc, nregs, nsym, regs, nframes, frames, cu, reg .stack rfl, reg .heap rfl,
    reg .input rfl, rodata, next, ext⟩

theorem layout_rgn {m m' : GuestMem} (h : MemLayoutEq m m') {r : Rgn} (hr : r.flat = true) :
    (rgnOf m' r).vaddr = (rgnOf m r).vaddr ∧ (rgnOf m' r).data.size = (rgnOf m r).data.size ∧
      (rgnOf m' r).writable = (rgnOf m r).writable := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, -⟩ := h
  cases r
  · exact ⟨a1.symm, a2.symm, a3.symm⟩
  · exact ⟨b1.symm, b2.symm, b3.symm⟩
  · exact ⟨c1.symm, c2.symm, c3.symm⟩
  · cases hr
  · cases hr

/-- A region whose layout and bytes carry over is still a region. -/
theorem Region.carry {ρ : Env} {sh : Shape} {r r' : MemRegion} {cell cell' : Nat → E}
    (h : Region ρ sh r cell) (hv : r'.vaddr = r.vaddr) (hs : r'.data.size = r.data.size)
    (hw : r'.writable = r.writable)
    (hb : ∀ j, j < sh.size → r'.data.get! j = ((cell' j).eval ρ).toUInt8) : Region ρ sh r' cell' :=
  ⟨hv.trans h.vaddr, hs.trans h.size, hw.trans h.writable, hb⟩

/-- Outside the located span, a callee within `writes` keeps every byte. -/
theorem within_frame {cfg : AgaveConfig} {t t' : VmState} {dst len : UInt64} {dr : Rgn} {dO : Nat}
    (hw : Contract.Within (Contract.writes cfg t dst len) t t')
    (hl : len ≠ 0 → Contract.locate cfg t.mem dst len = some (dr.id, dO))
    {r : Rgn} (hr : r.flat = true) (j : Nat)
    (hout : len = 0 ∨ ¬(r = dr ∧ dO ≤ j ∧ j < dO + len.toNat)) :
    (rgnData t'.mem r).get! j = (rgnData t.mem r).get! j := by
  have himg : ∀ r', r' ≠ .rodata → ¬(r' = dr ∧ dO ≤ j ∧ j < dO + len.toNat) ∨ len = 0 →
      (match r' with
        | .stack => (Contract.image cfg t.mem dst len).stack j
        | .heap => (Contract.image cfg t.mem dst len).heap j
        | .input => (Contract.image cfg t.mem dst len).input j
        | .rodata => False
        | .ext _ => False) → False := by
    intro r' hr' hn hin
    by_cases hz : len = 0
    · unfold Contract.image at hin
      rw [ite_eq_left hz] at hin
      cases r' <;> exact hin
    · rw [Contract.image_eq (hl hz) hz] at hin
      rcases hn with hn | hn
      · cases r' <;> cases dr <;> simp_all [Contract.place, Rgn.id, Contract.span]
      · exact hz hn
  have hn : ¬(r = dr ∧ dO ≤ j ∧ j < dO + len.toNat) ∨ len = 0 := by
    rcases hout with h | h
    · exact Or.inr h
    · exact Or.inl h
  cases r
  · exact hw.stack j (fun h => himg .stack (by decide) hn h)
  · exact hw.input j (fun h => himg .input (by decide) hn h)
  · exact hw.heap j (fun h => himg .heap (by decide) hn h)
  · cases hr
  · cases hr

theorem mkBsel0_byte (ρ : Env) (e : E) : ((mkBsel 0 e).eval ρ).toUInt8 = (e.eval ρ).toUInt8 := by
  rw [mkBsel_eval]
  show selByte (e.eval ρ) 0 = _
  rw [selByte_zero]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [toUInt8_bit, toUInt8_bit, UInt64.toBitVec_and, BitVec.getLsbD_and]
  change (decide (k < 8) && (_ && (255 : UInt64).toBitVec.getLsbD k)) = _
  rw [bit255]
  by_cases h : k < 8 <;> simp [h]

theorem invoke_cont {sys : SyscallHandler} {h : UInt32} {s t' : VmState}
    (hc : sys h (Contract.args s) = .cont t') : Contract.invoke sys h s = .cont t' := by
  unfold Contract.invoke
  rw [show ({ s with pc := s.pc + 1, cu := s.cu - 1 } : VmState) = Contract.args s from rfl, hc]


/-! ## Bytes the syscall rules read and write -/

theorem nat_and255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

theorem and255 (x : UInt64) : x &&& 255 = x.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_and, nat_and255]

/-- A byte selected at position zero is the value's low byte. -/
theorem bsel0_eval (ρ : Env) (e : E) : (mkBsel 0 e).eval ρ = (e.eval ρ).toUInt8.toUInt64 := by
  rw [mkBsel_eval]
  simp only [E.eval]
  rw [show ((8 * 0 : Nat).toUInt64) = 0 from rfl, UInt64.shiftRight_zero, and255]

/-- The four bytes `sol_memcmp_` writes for a byte difference are the low bytes of the 64-bit
difference. -/
theorem le32_sel (a b : UInt8) (i : Nat) (hi : i < 4) :
    selByte (a.toUInt64 - b.toUInt64) i =
      (le32Bytes (Int32.ofUInt32 (a.toUInt32 - b.toUInt32)).toUInt32).get! i := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
  · simp [selByte, le32Bytes, ByteArray.get!]
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_and, UInt64.toNat_sub, UInt32.toNat_sub, UInt8.toNat_sub,
      UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, nat_and255]
    try omega

/-- The comparison loop of `sol_memcmp_`, given where the first difference is. -/
theorem cmp_go (s1 s2 : ByteArray) : ∀ (k i1 i2 n : Nat), k ≤ n →
    (∀ i, i < k → s1.get! (i1 + i) = s2.get! (i2 + i)) →
    (k < n → s1.get! (i1 + k) ≠ s2.get! (i2 + k)) →
    compareBytesDiffAt.go s1 s2 i1 i2 n =
      if k < n then Int32.ofUInt32 ((s1.get! (i1 + k)).toUInt32 - (s2.get! (i2 + k)).toUInt32)
      else 0 := by
  intro k
  induction k with
  | zero =>
    intro i1 i2 n _ _ hd
    cases n with
    | zero => rfl
    | succ m =>
      have := hd (by omega)
      simp only [Nat.add_zero] at this
      simp [compareBytesDiffAt.go, this]
  | succ k ih =>
    intro i1 i2 n hk he hd
    cases n with
    | zero => omega
    | succ m =>
      have h0 := he 0 (by omega)
      simp only [Nat.add_zero] at h0
      have := ih (i1 + 1) (i2 + 1) m (by omega)
        (fun i hi => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i]; exact he (i + 1) (by omega))
        (fun h => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 k]; exact hd (by omega))
      simp only [compareBytesDiffAt.go, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [this, Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 k]
      by_cases h : k < m
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

@[simp] theorem St.write_regs (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) (v : E) :
    (σ.write r o w v).regs = σ.regs := by cases r <;> rfl
@[simp] theorem St.write_pc (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) (v : E) :
    (σ.write r o w v).pc = σ.pc := by cases r <;> rfl
@[simp] theorem St.write_frames (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) (v : E) :
    (σ.write r o w v).frames = σ.frames := by cases r <;> rfl

theorem setBytes_spec (cx : Ctx) {dr : Rgn} (hdr : dr ≠ .rodata) (dO : Nat) (e : E) :
    ∀ n σ, (setBytes dr dO e n σ).regs = σ.regs ∧ (setBytes dr dO e n σ).pc = σ.pc ∧
      (setBytes dr dO e n σ).frames = σ.frames ∧ (setBytes dr dO e n σ).used = σ.used ∧
      (∀ r, r ≠ dr → ∀ j, (setBytes dr dO e n σ).cell cx r j = σ.cell cx r j) ∧
      (∀ j, ¬(dO ≤ j ∧ j < dO + n) → (setBytes dr dO e n σ).cell cx dr j = σ.cell cx dr j) ∧
      (∀ j, dO ≤ j → j < dO + n → (setBytes dr dO e n σ).cell cx dr j = mkBsel 0 e) := by
  intro n
  induction n with
  | zero =>
    intro σ
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro σ
    obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := ih σ
    simp only [setBytes]
    refine ⟨by rw [St.write_regs, e1], by rw [St.write_pc, e2], by rw [St.write_frames, e3],
      by rw [St.write_used, e4], ?_, ?_, ?_⟩
    · intro r hr j
      rw [cell_write_other _ _ hr, e6 r hr j]
    · intro j hj
      rw [cell_write_same _ _ _ hdr]
      rw [ite_eq_right (by change ¬(dO + n ≤ j ∧ j < dO + n + 1); omega)]
      exact e7 j (by omega)
    · intro j h1 h2
      rw [cell_write_same _ _ _ hdr]
      by_cases hin : dO + n ≤ j
      · have : j = dO + n := by change j < dO + n + 1 at h2; omega
        subst this
        rw [ite_eq_left (by change dO + n ≤ dO + n ∧ dO + n < dO + n + 1; omega), Nat.sub_self]
      · rw [ite_eq_right (by change ¬(dO + n ≤ j ∧ j < dO + n + 1); omega)]
        exact e8 j h1 (by omega)

theorem symBytes_spec (cx : Ctx) (σ : St) (r : Rgn) (o : Nat) :
    ∀ n l, symBytes cx σ r o n = .ok l →
      l.length = n ∧ ∀ i, i < n → σ.byte cx r (o + i) = .ok (l.getD i (.k 0)) := by
  intro n
  induction n with
  | zero => intro l h; cases h; exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro l h
    simp only [symBytes, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i rest hrest
      obtain ⟨hlen, hall⟩ := ih rest hrest
      split at h
      · cases h
      · rename_i e he
        cases h
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        by_cases hin : i < n
        · rw [hall i hin, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · have : i = n := by omega
          subst this
          rw [he, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
            Nat.sub_self]
          rfl

/-- The relation after a callee that writes at most the located span `[dO, dO + len)` of the
flat region `dr` (`Within`), when the new symbolic state changes no other cell and the span's
bytes are its cells. -/
theorem Rel.afterWrite {cx : Ctx} {ρ : Env} {c0 : Int} {σ σ' : St} {s t' : VmState}
    (hR : Rel cx ρ c0 σ s) {dst len : UInt64} {dr : Rgn} {dO : Nat} (hdr : dr.flat = true)
    (hwith : Contract.Within (Contract.writes cx.cfg (Contract.args s) dst len) (Contract.args s) t')
    (hloc : len ≠ 0 → Contract.locate cx.cfg s.mem dst len = some (dr.id, dO))
    (hregs : σ'.regs = σ.regs) (hframes : σ'.frames = σ.frames) (hpc : σ'.pc = σ.pc + 1)
    (hcu : t'.cu.toInt = c0 - σ'.used)
    (hother : ∀ r, r ≠ dr → ∀ j, σ'.cell cx r j = σ.cell cx r j)
    (hout : ∀ j, ¬(dO ≤ j ∧ j < dO + len.toNat) → σ'.cell cx dr j = σ.cell cx dr j)
    (hin : len ≠ 0 → ∀ j, dO ≤ j → j < dO + len.toNat →
      (rgnData t'.mem dr).get! j = ((σ'.cell cx dr j).eval ρ).toUInt8) :
    Rel cx ρ c0 σ' { Contract.args s with cu := t'.cu, mem := t'.mem } := by
  refine Rel.ofRegions ?_ hR.nregs (by rw [hregs]; exact hR.nsym)
    (by rw [hregs]; exact hR.regs) (by rw [hframes]; exact hR.nframes)
    (by rw [hframes]; exact hR.frames) hcu (fun r hr => ?_) ?_
    (by show t'.mem.extRegions.size = _; rw [hwith.ext]; exact hR.next)
    (fun i hi => by
      show XRegion ρ _ t'.mem.extRegions[i]! _
      rw [hwith.ext]
      exact (hR.ext i hi).congr (hother (.ext i) (fun h => by rw [← h] at hdr; cases hdr)))
  · show s.pc + 1 = σ'.pc
    rw [hpc, hR.pc]
  · have hl := layout_rgn hwith.layout hr
    refine (hR.region hr).carry hl.1 hl.2.1 hl.2.2 (fun j hj => ?_)
    show (rgnOf t'.mem r).data.get! j = ((σ'.cell cx r j).eval ρ).toUInt8
    by_cases hspan : len ≠ 0 ∧ r = dr ∧ dO ≤ j ∧ j < dO + len.toNat
    · obtain ⟨hz, rfl, h1, h2⟩ := hspan
      rw [rgnOf_data]
      exact hin hz j h1 h2
    · have hcell : σ'.cell cx r j = σ.cell cx r j := by
        by_cases hrr : r = dr
        · subst hrr
          refine hout j (fun h => hspan ⟨fun hz => ?_, rfl, h⟩)
          rw [hz] at h
          simp at h
          omega
        · exact hother r hrr j
      have hw : len = 0 ∨ ¬(r = dr ∧ dO ≤ j ∧ j < dO + len.toNat) := by
        by_cases hz : len = 0
        · exact Or.inl hz
        · exact Or.inr (fun h => hspan ⟨hz, h⟩)
      rw [rgnOf_data, within_frame hwith hloc hr j hw,
        show rgnData (Contract.args s).mem r = rgnData s.mem r from rfl, ← rgnOf_data,
        (hR.region hr).bytes j hj, hcell]
  · rw [hwith.rodata]
    exact hR.rodata

section cases
set_option linter.unusedVariables false
variable {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env}
    {c0 : Int} {σ : St} {s : VmState} {oracle : Option Env} {hints h' : List Bool} {o : Out}
    {conds : List Cond}


theorem step_alu64Imm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {op : AluOp} {d : Reg} {imm : Int32} (hf : cx.code.fetch σ.pc = some (.alu64Imm op d imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    cases hm : mkAlu cx.ver false true op (σ.reg d) (.k (sext32To64 imm)) with
    | error _ => rw [hm] at hs; cases hs
    | ok e =>
      rw [hm] at hs
      cases hs
      obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
      have hval := mkAlu_sound ρ hv hm
      have hc : evalAlu64 p.version op true ({ s with cu := s.cu - 1 }.getReg d) (sext32To64 imm) = some (e.eval ρ) := by
        rw [← ha.ver]
        show evalAlu cx.ver false true op (s.getReg d) _ = _
        rw [hR.reg hd]
        exact hval
      rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
      dsimp only
      rw [hc]
      refine Rel.jump (hT.put hd e) ?_
      simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_alu64Reg (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {op : AluOp} {d src : Reg} (hf : cx.code.fetch σ.pc = some (.alu64Reg op d src)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    cases hm : aluC cx.ver false false op (σ.reg d) (σ.reg src) with
    | error _ => rw [hm] at hs; cases hs
    | ok q =>
      obtain ⟨e, cs⟩ := q
      rw [hm] at hs
      cases hs
      obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
      have hval := aluC_sound ρ hv hm hcs
      have hc : evalAlu64 p.version op false ({ s with cu := s.cu - 1 }.getReg d) ({ s with cu := s.cu - 1 }.getReg src) = some (e.eval ρ) := by
        rw [← ha.ver]
        show evalAlu cx.ver false false op (s.getReg d) (s.getReg src) = _
        rw [hR.reg hd, hR.reg hsr]
        exact hval
      rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
      dsimp only
      rw [hc]
      refine Rel.jump (hT.put hd e) ?_
      simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_alu32Imm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {op : AluOp} {d : Reg} {imm : Int32} (hf : cx.code.fetch σ.pc = some (.alu32Imm op d imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    cases hm : mkAlu cx.ver true true op (σ.reg d) (.k (sext32To64 imm)) with
    | error _ => rw [hm] at hs; cases hs
    | ok e =>
      rw [hm] at hs
      cases hs
      obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
      have hval := mkAlu_sound ρ hv hm
      have hc : evalAlu32 p.version op true ({ s with cu := s.cu - 1 }.getReg d) (sext32To64 imm) = some (e.eval ρ) := by
        rw [← ha.ver]
        show evalAlu cx.ver true true op (s.getReg d) _ = _
        rw [hR.reg hd]
        exact hval
      rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
      dsimp only
      rw [hc]
      refine Rel.jump (hT.put hd e) ?_
      simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_alu32Reg (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {op : AluOp} {d src : Reg} (hf : cx.code.fetch σ.pc = some (.alu32Reg op d src)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    cases hm : aluC cx.ver true false op (σ.reg d) (σ.reg src) with
    | error _ => rw [hm] at hs; cases hs
    | ok q =>
      obtain ⟨e, cs⟩ := q
      rw [hm] at hs
      cases hs
      obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
      have hval := aluC_sound ρ hv hm hcs
      have hc : evalAlu32 p.version op false ({ s with cu := s.cu - 1 }.getReg d) ({ s with cu := s.cu - 1 }.getReg src) = some (e.eval ρ) := by
        rw [← ha.ver]
        show evalAlu cx.ver true false op (s.getReg d) (s.getReg src) = _
        rw [hR.reg hd, hR.reg hsr]
        exact hval
      rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
      dsimp only
      rw [hc]
      refine Rel.jump (hT.put hd e) ?_
      simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_endian (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {kind : EndianKind} {d : Reg} (hf : cx.code.fetch σ.pc = some (.endian kind d)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    cases hs
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    have := (hT.put hd (mkEndian kind (σ.reg d)))
    rw [mkEndian_eval, ← hR.reg hd] at this
    refine Rel.jump this ?_
    simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_lddw (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {d : Reg} {imm : UInt64} (hf : cx.code.fetch σ.pc = some (.lddw d imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    cases hs
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    refine Rel.jump (hT.put hd (.k imm)) ?_
    simp [VmState.setReg, hR.pc]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_ja (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {off : Int16} (hf : cx.code.fetch σ.pc = some (.ja off)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  cases hs
  obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
  rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
  dsimp only
  refine Rel.jump hT ?_
  simp [hR.pc]

theorem step_ldx (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {w : MemWidth} {d src : Reg} {off : Int16} (hf : cx.code.fetch σ.pc = some (.ldx w d src off)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    cases hg : addrOf oracle σ (σ.reg src) with
    | error _ => rw [hg] at hs; cases hs
    | ok q =>
      obtain ⟨base, gs, cs⟩ := q
      rw [hg] at hs
      simp only [bind, Except.bind] at hs
      split at hs
      · rename_i r o' hl
        cases hld : σ.load cx r o' w with
        | error _ => rw [hld] at hs; cases hs
        | ok e =>
          rw [hld] at hs
          cases hs
          have hbase := addrOf_sound hg hcs
          obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
          obtain ⟨hmem, hfit⟩ := load_dispatch hR hl
          have he := load_eval hR hld hfit
          have haddr : s.getReg src = base := by rw [hR.reg hsr]; exact hbase
          have hc : s.mem.loadWithCfg p.cfg w
              ({ s with cu := s.cu - 1 }.getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
              some (e.eval ρ) := by
            rw [← ha.cfg]
            show s.mem.loadWithCfg cx.cfg w (s.getReg src + offU off) = _
            rw [haddr, hmem, he]
          rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
          dsimp only
          rw [hc]
          exact (Rel.jump (hT.put hd e) (by simp [VmState.setReg, hR.pc])).guess gs.1 gs.2
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_stx (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {w : MemWidth} {d src : Reg} {off : Int16} (hf : cx.code.fetch σ.pc = some (.stx w d src off)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    cases hg : addrOf oracle σ (σ.reg d) with
    | error _ => rw [hg] at hs; cases hs
    | ok q =>
      obtain ⟨base, gs, cs⟩ := q
      rw [hg] at hs
      simp only [bind, Except.bind] at hs
      split at hs
      · rename_i r o' hl
        cases hs
        have hbase := addrOf_sound hg hcs
        obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.write_used] using hb)
        obtain ⟨hr, hmem, hfit⟩ := store_dispatch hR hl (v := (σ.reg src).eval ρ)
        have haddr : s.getReg d = base := by rw [hR.reg hd]; exact hbase
        have hc : s.mem.storeWithCfg p.cfg w
            ({ s with cu := s.cu - 1 }.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt))
            ({ s with cu := s.cu - 1 }.getReg src) =
            some (setRgn s.mem r (writeBytesLE (rgnData s.mem r) o' w ((σ.reg src).eval ρ))) := by
          rw [← ha.cfg]
          show s.mem.storeWithCfg cx.cfg w (s.getReg d + offU off) (s.getReg src) = _
          rw [haddr, hR.reg hsr, hmem]
        rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
        dsimp only
        rw [hc]
        exact (Rel.jump (hT.write hr (σ.reg src) hfit) (by simp [hR.pc])).guess gs.1 gs.2
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_stImm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {w : MemWidth} {d : Reg} {off : Int16} {imm : Int32}
    (hf : cx.code.fetch σ.pc = some (.stImm w d off imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    cases hg : addrOf oracle σ (σ.reg d) with
    | error _ => rw [hg] at hs; cases hs
    | ok q =>
      obtain ⟨base, gs, cs⟩ := q
      rw [hg] at hs
      simp only [bind, Except.bind] at hs
      split at hs
      · rename_i r o' hl
        cases hs
        have hbase := addrOf_sound hg hcs
        obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.write_used] using hb)
        obtain ⟨hr, hmem, hfit⟩ := store_dispatch hR hl (v := sext32To64 imm)
        have haddr : s.getReg d = base := by rw [hR.reg hd]; exact hbase
        have hc : s.mem.storeWithCfg p.cfg w
            ({ s with cu := s.cu - 1 }.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt))
            (sext32To64 imm) =
            some (setRgn s.mem r (writeBytesLE (rgnData s.mem r) o' w ((E.k (sext32To64 imm)).eval ρ))) := by
          rw [← ha.cfg]
          show s.mem.storeWithCfg cx.cfg w (s.getReg d + offU off) _ = _
          rw [haddr, hmem]
          rfl
        rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
        dsimp only
        rw [hc]
        exact (Rel.jump (hT.write hr (.k (sext32To64 imm)) hfit) (by simp [hR.pc])).guess gs.1 gs.2
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_jcc64Imm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0) (hc : ∀ x ∈ conds, x.holds ρ)
    {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} (hf : cx.code.fetch σ.pc = some (.jcc64Imm c d off imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    have ho := branch_sound hs hc
    subst ho
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
    have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = (σ.reg d).eval ρ := hR.reg hd
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [hg]
    refine Rel.jump hT ?_
    simp [evalJcc, hR.pc, E.eval, Insn.slots]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_jcc64Reg (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0) (hc : ∀ x ∈ conds, x.holds ρ)
    {c : JmpCond} {d src : Reg} {off : Int16} (hf : cx.code.fetch σ.pc = some (.jcc64Reg c d src off)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    have ho := branch_sound hs hc
    subst ho
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
    have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = (σ.reg d).eval ρ := hR.reg hd
    have hg2 : ({ s with cu := s.cu - 1 } : VmState).getReg src = (σ.reg src).eval ρ := hR.reg hsr
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [hg, hg2]
    refine Rel.jump hT ?_
    simp [evalJcc, hR.pc, E.eval, Insn.slots]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_jcc32Imm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0) (hc : ∀ x ∈ conds, x.holds ρ)
    {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} (hf : cx.code.fetch σ.pc = some (.jcc32Imm c d off imm)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hd
    have ho := branch_sound hs hc
    subst ho
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
    have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = (σ.reg d).eval ρ := hR.reg hd
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [hg]
    refine Rel.jump hT ?_
    simp [evalJcc, hR.pc, E.eval, Insn.slots]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_jcc32Reg (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0) (hc : ∀ x ∈ conds, x.holds ρ)
    {c : JmpCond} {d src : Reg} {off : Int16} (hf : cx.code.fetch σ.pc = some (.jcc32Reg c d src off)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hds
    rw [Bool.and_eq_true] at hds
    obtain ⟨hd, hsr⟩ := hds
    have ho := branch_sound hs hc
    subst ho
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
    have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = (σ.reg d).eval ρ := hR.reg hd
    have hg2 : ({ s with cu := s.cu - 1 } : VmState).getReg src = (σ.reg src).eval ρ := hR.reg hsr
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [hg, hg2]
    refine Rel.jump hT ?_
    simp [evalJcc, hR.pc, E.eval, Insn.slots]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_callImm (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {tgt : Nat} (hf : cx.code.fetch σ.pc = some (.callImm tgt)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i i' hft
    split at hs
    · rename_i hdepth
      cases hm : mkAlu cx.ver false false .add (σ.reg 10) (.k (callFrameBump cx.ver cx.cfg)) with
      | error _ => rw [hm] at hs; cases hs
      | ok r10 =>
        rw [hm] at hs
        cases hs
        obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
        have hval := mkAlu_sound ρ hv hm
        have h10 : r10.eval ρ = (σ.reg 10).eval ρ + callFrameBump cx.ver cx.cfg := by
          simp only [evalAlu, evalAlu64, E.eval, Bool.false_eq_true, ↓reduceIte] at hval
          exact (Option.some.inj hval).symm
        have hFt := ha.code _ _ hft
        have c1 : ¬((tgt ≥ p.numSlots || p.insns[tgt]!.isNone) = true) := by
          simp [hFt.2, Nat.not_le.mpr hFt.1]
        have c2 : ¬(s.frames.size + 1 ≥ p.cfg.maxCallDepth) := by
          rw [← ha.cfg, hR.nframes]
          simpa using hdepth
        rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
        dsimp only
        rw [ite_eq_right c1, ite_eq_right c2]
        have hput := hT.put (d := 10) (by decide) r10
        rw [h10, ← hR.reg (r := 10) (by decide), ha.ver, ha.cfg] at hput
        refine (hput.call ?_ tgt)
        exact ⟨hR.reg (by decide), hR.reg (by decide), hR.reg (by decide), hR.reg (by decide),
          hR.reg (by decide), by simp [hR.pc, Insn.slots]⟩
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_callReg (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hcs : ∀ x ∈ conds, x.holds ρ)
    {r : Reg} (hf : cx.code.fetch σ.pc = some (.callReg r)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hr
    cases hg : addrOf oracle σ (σ.reg r) with
    | error _ => rw [hg] at hs; cases hs
    | ok q =>
      obtain ⟨v, gs, cs⟩ := q
      rw [hg] at hs
      simp only [bind, Except.bind] at hs
      split at hs
      · rename_i hge
        split at hs
        · rename_i i' hft
          split at hs
          · rename_i hdepth
            cases hm : mkAlu cx.ver false false .add (σ.reg 10) (.k (callFrameBump cx.ver cx.cfg)) with
            | error _ => rw [hm] at hs; cases hs
            | ok r10 =>
              rw [hm] at hs
              cases hs
              have hv' := addrOf_sound hg hcs
              obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
              have hval := mkAlu_sound ρ hv hm
              have h10 : r10.eval ρ = (σ.reg 10).eval ρ + callFrameBump cx.ver cx.cfg := by
                simp only [evalAlu, evalAlu64, E.eval, Bool.false_eq_true, ↓reduceIte] at hval
                exact (Option.some.inj hval).symm
              have hFt := ha.code _ _ hft
              have hreg : ({ s with cu := s.cu - 1 } : VmState).getReg r = v := by
                show s.getReg r = v
                rw [hR.reg hr]; exact hv'
              have c2 : ¬(s.frames.size + 1 ≥ p.cfg.maxCallDepth) := by
                rw [← ha.cfg, hR.nframes]
                simpa using hdepth
              have c3 : ¬(v < p.cfg.textVaddr) := by
                rw [← ha.cfg]; exact UInt64.not_lt.mpr hge
              have c4 : ¬((v - p.cfg.textVaddr).toNat / 8 ≥ p.numSlots) := by
                rw [← ha.cfg]; exact Nat.not_le.mpr hFt.1
              rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
              dsimp only
              rw [ite_eq_right c2, hreg, ite_eq_right c3, ite_eq_right c4]
              have hput := hT.put (d := 10) (by decide) r10
              rw [h10, ← hR.reg (r := 10) (by decide), ha.ver, ha.cfg] at hput
              have e : (v - p.cfg.textVaddr).toNat / 8 = (v - cx.cfg.textVaddr).toNat / 8 := by
                rw [ha.cfg]
              rw [e]
              have hfr : FrameRel ρ ⟨σ.reg 6, σ.reg 7, σ.reg 8, σ.reg 9, σ.reg 10, σ.pc + 1⟩
                  { savedR6 := s.getReg 6, savedR7 := s.getReg 7, savedR8 := s.getReg 8,
                    savedR9 := s.getReg 9, savedR10 := s.getReg 10,
                    returnPc := s.pc + (Insn.callReg r).slots } :=
                ⟨hR.reg (by decide), hR.reg (by decide), hR.reg (by decide), hR.reg (by decide),
                  hR.reg (by decide), by simp [hR.pc, Insn.slots]⟩
              exact (hput.call hfr _).guess gs.1 gs.2
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_exit (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hf : cx.code.fetch σ.pc = some .exit) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  split at hs
  · rename_i hnone
    cases hs
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st] using hb)
    have hz := back?_none _ hnone
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [ite_eq_right (by rw [hR.nframes, hz]; decide)]
    exact hT
  · rename_i fr hfr
    cases hs
    obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.put] using hb)
    obtain ⟨hsz, hback⟩ := back?_some _ _ hfr
    have hrel : FrameRel ρ fr s.frames.back! := by
      have h1 := hR.frames (σ.frames.size - 1) (by omega)
      have h2 : s.frames.back! = s.frames[σ.frames.size - 1]! := by rw [← hR.nframes]; rfl
      have h3 : σ.frames[σ.frames.size - 1]! = fr := hback
      rw [h2, ← h3]
      exact h1
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr hF.1), hF.2]
    dsimp only
    rw [ite_eq_left (by rw [hR.nframes]; exact hsz)]
    have h6 := hT.put (d := 6) (by decide) fr.r6
    have h7 := h6.put (d := 7) (by decide) fr.r7
    have h8 := h7.put (d := 8) (by decide) fr.r8
    have h9 := h8.put (d := 9) (by decide) fr.r9
    have h10 := h9.put (d := 10) (by decide) fr.r10
    rw [← hrel.r6, ← hrel.r7, ← hrel.r8, ← hrel.r9, ← hrel.r10] at h10
    exact h10.ret hrel.ret

theorem copyOk_move {cfg : AgaveConfig} {s t : VmState} (h : Contract.CopyOk cfg s t) :
    Contract.MoveOk cfg s t :=
  ⟨h.1, h.2.1, fun hz => (h.2.2 hz).2⟩

/-- The copy rule (`sol_memcpy_`, `sol_memmove_`): the handler continues into a state related to
the rule's result. `hsysk` is what `SysOkOn` asks of the handler on the key. -/
theorem sysCopy_sound (hR : Rel cx ρ c0 σ s) {move : Bool} {key : UInt32} {σ2 : St}
    (hs : sysCopy cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } move = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
      (t.getReg 3 ≠ 0 → (move = false → t.getReg 3 ≤ absDiffU64 (t.getReg 1) (t.getReg 2)) ∧
        (∃ buf o, resolveReadSlice cx.cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
        ∃ rid off, Contract.locate cx.cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
          Contract.writable t.mem rid = true) →
      ∃ t', sys key t = .cont t' ∧ Contract.MoveOk cx.cfg t t' ∧
        Contract.Within (Contract.writes cx.cfg t (t.getReg 1) (t.getReg 3)) t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys key (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  have r2 : (Contract.args s).getReg 2 = (σ.reg 2).eval ρ := hR.reg (by decide)
  have r3 : (Contract.args s).getReg 3 = (σ.reg 3).eval ρ := hR.reg (by decide)
  unfold sysCopy at hs
  dsimp only at hs
  split at hs
  · rename_i dst hdst
    split at hs
    · rename_i src hsrc
      split at hs
      · rename_i len hlen
        rw [hdst] at r1
        rw [hsrc] at r2
        rw [hlen] at r3
        simp only [E.eval] at r1 r2 r3
        split at hs
        · rename_i hz
          simp only [pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          have hb' : σ.used + 1 + (memOpCuCost len).toNat ≤ c0 := by
            simpa [St.put] using hb
          obtain ⟨hpos, -⟩ := hR.tick (by omega)
          have hcost : ((Contract.memCost (Contract.args s)).toNat : Int) ≤
              (Contract.args s).cu.toInt := by
            simp only [Contract.memCost, r3]
            show _ ≤ (s.cu - 1).toInt
            rw [cu_pred hpos, hR.cu]
            omega
          obtain ⟨t', hcall, hok, hwith⟩ :=
            hsysk _ (Contract.args_cu hpos) hcost (fun hn => absurd (r3.trans hz) hn)
          obtain ⟨heq, hcu, -⟩ := hok
          refine ⟨hpos, t', hcall, ?_⟩
          have hmid := Rel.afterWrite (σ' := { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1, pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR rfl hwith
            (fun hn => absurd (r3.trans hz) hn) rfl rfl rfl
            (by
              rw [hcu]
              simp only [Contract.memCost, r3]
              show (s.cu - 1).toInt - _ = _
              rw [cu_pred hpos, hR.cu]
              push_cast
              omega)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd (r3.trans hz) hn)
          rw [heq]
          exact hmid.put (d := 0) (by decide) (.k 0)
        · rename_i hz
          split at hs
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
          · rename_i hov
            split at hs
            · rename_i sr so hrd
              split at hs
              · rename_i dr dO hwr
                cases hcp : copyBytes cx σ sr so dr dO len.toNat
                    { σ with used := σ.used + 1 + (memOpCuCost len).toNat,
                             steps := σ.steps + 1 } with
                | error _ => rw [hcp] at hs; cases hs
                | ok σ3 =>
                  rw [hcp] at hs
                  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
                  subst hs
                  obtain ⟨hres, hfitS⟩ := resolve_dispatch hR hrd hz
                  obtain ⟨hdr, hloc, hwrt, hfitD⟩ := locate_dispatch hR hwr
                  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
                    copyBytes_spec cx σ sr so dr dO hdr len.toNat _ σ3 hcp
                  have hb' : σ.used + 1 + (memOpCuCost len).toNat ≤ c0 := by
                    have := hb
                    simp only [St.put] at this
                    rw [e4] at this
                    exact this
                  obtain ⟨hpos, -⟩ := hR.tick (by omega)
                  have hcost : ((Contract.memCost (Contract.args s)).toNat : Int) ≤
                      (Contract.args s).cu.toInt := by
                    simp only [Contract.memCost, r3]
                    show _ ≤ (s.cu - 1).toInt
                    rw [cu_pred hpos, hR.cu]
                    omega
                  have hpre : (Contract.args s).getReg 3 ≠ 0 →
                      (move = false → (Contract.args s).getReg 3 ≤
                        absDiffU64 ((Contract.args s).getReg 1) ((Contract.args s).getReg 2)) ∧
                      (∃ buf o, resolveReadSlice cx.cfg (Contract.args s).mem
                        ((Contract.args s).getReg 2) ((Contract.args s).getReg 3) = some (buf, o)) ∧
                      ∃ rid off, Contract.locate cx.cfg (Contract.args s).mem
                        ((Contract.args s).getReg 1) ((Contract.args s).getReg 3) = some (rid, off) ∧
                        Contract.writable (Contract.args s).mem rid = true := by
                    intro _
                    rw [r1, r2, r3]
                    refine ⟨fun hm => ?_, ⟨_, _, hres⟩, _, _, hloc, hwrt⟩
                    subst hm
                    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hov
                    exact UInt64.not_lt.mp hov
                  obtain ⟨t', hcall, hok, hwith⟩ := hsysk _ (Contract.args_cu hpos) hcost hpre
                  refine ⟨hpos, t', hcall, ?_⟩
                  obtain ⟨heq, hcu, hcopy⟩ := hok
                  obtain ⟨buf, o', rid, off, hres', hloc', hbytes⟩ := hcopy (by rw [r3]; exact hz)
                  rw [r2, r3] at hres'
                  rw [r1, r3] at hloc'
                  rw [r3] at hbytes
                  rw [show (Contract.args s).mem = s.mem from rfl, hres] at hres'
                  rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
                  cases hres'
                  cases hloc'
                  have hfl := writeRegion_flat hwr
                  have hmid := Rel.afterWrite (σ' := { σ3 with pc := σ.pc + 1 }) hR hfl hwith
                    (fun _ => by rw [r1, r3]; exact hloc) (by rw [← e1]) (by rw [← e3]) rfl
                    (by
                      show t'.cu.toInt = _
                      rw [hcu, e4]
                      simp only [Contract.memCost, r3]
                      show (s.cu - 1).toInt - _ = _
                      rw [cu_pred hpos, hR.cu]
                      push_cast
                      omega)
                    (fun r hr j => e6 r hr j) (fun j hj => by rw [r3] at hj; exact e7 j hj)
                    (fun _ j h1 h2 => by
                      rw [r3] at h2
                      have hj' := hbytes (j - dO) (by omega)
                      rw [getRegion_id _ _ hfl, show dO + (j - dO) = j by omega] at hj'
                      obtain ⟨e, he, hcell⟩ := e8 j h1 h2
                      show _ = ((σ3.cell cx dr j).eval ρ).toUInt8
                      rw [hj', byte_agree hR he (by omega), hcell, mkBsel0_byte])
                  rw [heq]
                  exact hmid.put (d := 0) (by decide) (.k 0)
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

/-- The fill rule (`sol_memset_`): the handler continues into a state related to the rule's
result. `hsysk` is what `SysOkOn` asks of the handler on the key. -/
theorem sysSet_sound (hR : Rel cx ρ c0 σ s) {σ2 : St}
    (hs : sysSet cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
      (t.getReg 3 ≠ 0 →
        ∃ rid off, Contract.locate cx.cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
          Contract.writable t.mem rid = true) →
      ∃ t', sys SYS_SOL_MEMSET t = .cont t' ∧ Contract.SetOk cx.cfg t t' ∧
        Contract.Within (Contract.writes cx.cfg t (t.getReg 1) (t.getReg 3)) t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_MEMSET (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  have r2 : (Contract.args s).getReg 2 = (σ.reg 2).eval ρ := hR.reg (by decide)
  have r3 : (Contract.args s).getReg 3 = (σ.reg 3).eval ρ := hR.reg (by decide)
  unfold sysSet at hs
  dsimp only at hs
  split at hs
  · rename_i dst hdst
    split at hs
    · rename_i len hlen
      rw [hdst] at r1
      rw [hlen] at r3
      simp only [E.eval] at r1 r3
      have hb' : σ.used + 1 + (memOpCuCost len).toNat ≤ c0 := by
        split at hs
        · simp only [pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          simpa [St.put] using hb
        · split at hs
          · simp only [pure, Except.pure, Except.ok.injEq] at hs
            subst hs
            rename_i dr dO hwr
            have := hb
            simp only [St.put] at this
            rw [(setBytes_spec cx (locate_dispatch hR hwr).1 dO (σ.reg 2) len.toNat _).2.2.2.1] at this
            exact this
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
      obtain ⟨hpos, -⟩ := hR.tick (by omega)
      have hcost : ((Contract.memCost (Contract.args s)).toNat : Int) ≤
          (Contract.args s).cu.toInt := by
        simp only [Contract.memCost, r3]
        show _ ≤ (s.cu - 1).toInt
        rw [cu_pred hpos, hR.cu]
        omega
      have hcu' : ∀ t' : VmState, t'.cu.toInt = (Contract.args s).cu.toInt -
          (Contract.memCost (Contract.args s)).toNat →
          t'.cu.toInt = c0 - (σ.used + 1 + (memOpCuCost len).toNat : Nat) := by
        intro t' h
        rw [h]
        simp only [Contract.memCost, r3]
        show (s.cu - 1).toInt - _ = _
        rw [cu_pred hpos, hR.cu]
        push_cast
        omega
      split at hs
      · rename_i hz
        simp only [pure, Except.pure, Except.ok.injEq] at hs
        subst hs
        obtain ⟨t', hcall, hok, hwith⟩ :=
          hsysk _ (Contract.args_cu hpos) hcost (fun hn => absurd (r3.trans hz) hn)
        obtain ⟨heq, hcu, -⟩ := hok
        refine ⟨hpos, t', hcall, ?_⟩
        have hmid := Rel.afterWrite (σ' := { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1, pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR rfl hwith
          (fun hn => absurd (r3.trans hz) hn) rfl rfl rfl (hcu' t' hcu)
          (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd (r3.trans hz) hn)
        rw [heq]
        exact hmid.put (d := 0) (by decide) (.k 0)
      · rename_i hz
        split at hs
        · rename_i dr dO hwr
          simp only [pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          obtain ⟨hdr, hloc, hwrt, hfitD⟩ := locate_dispatch hR hwr
          obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := setBytes_spec cx hdr dO (σ.reg 2) len.toNat
            { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1 }
          obtain ⟨t', hcall, hok, hwith⟩ := hsysk _ (Contract.args_cu hpos) hcost
            (fun _ => ⟨_, _, by rw [r1, r3]; exact hloc, hwrt⟩)
          refine ⟨hpos, t', hcall, ?_⟩
          obtain ⟨heq, hcu, hset⟩ := hok
          obtain ⟨rid, off, hloc', hbytes⟩ := hset (by rw [r3]; exact hz)
          rw [r1, r3] at hloc'
          rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
          cases hloc'
          rw [r3] at hbytes
          have hfl := writeRegion_flat hwr
          generalize setBytes dr dO (σ.reg 2) len.toNat { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1 } = τ at e1 e2 e3 e4 e6 e7 e8 ⊢
          have hmid := Rel.afterWrite (σ' := { τ with pc := σ.pc + 1 })
            hR hfl hwith (fun _ => by rw [r1, r3]; exact hloc) e1 e3 rfl
            (by show t'.cu.toInt = _; rw [e4]; exact hcu' t' hcu)
            (fun r hr j => e6 r hr j) (fun j hj => by rw [r3] at hj; exact e7 j hj)
            (fun _ j h1 h2 => by
              rw [r3] at h2
              have hj' := hbytes (j - dO) (by omega)
              rw [getRegion_id _ _ hfl, show dO + (j - dO) = j by omega] at hj'
              show _ = ((τ.cell cx dr j).eval ρ).toUInt8
              rw [hj', e8 j h1 h2, mkBsel0_byte, ← r2])
          rw [heq]
          exact hmid.put (d := 0) (by decide) (.k 0)
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

/-- The log rule (`sol_log_`): the handler continues into a state related to the rule's result.
`hsysk` is what `SysOkOn` asks of the handler on the key. -/
theorem sysLog_sound (hR : Rel cx ρ c0 σ s) {σ2 : St}
    (hs : sysLog cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → ((Contract.logCost t).toNat : Int) ≤ t.cu.toInt →
      (∃ buf off, resolveReadSlice cx.cfg t.mem (t.getReg 1) (t.getReg 2) = some (buf, off) ∧
        isValidUtf8Slice buf off (t.getReg 2).toNat = true) →
      ∃ t', sys SYS_SOL_LOG t = .cont t' ∧ Contract.LogOk cx.cfg t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_LOG (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  have r2 : (Contract.args s).getReg 2 = (σ.reg 2).eval ρ := hR.reg (by decide)
  unfold sysLog at hs
  dsimp only at hs
  split at hs
  · rename_i ptr hptr
    split at hs
    · rename_i len hlen
      rw [hptr] at r1
      rw [hlen] at r2
      simp only [E.eval] at r1 r2
      split at hs
      · rename_i r o' hrd
        cases hk : knownBytes cx σ r o' len.toNat with
        | error _ => rw [hk] at hs; cases hs
        | ok bytes =>
          rw [hk] at hs
          simp only [bind, Except.bind] at hs
          split at hs
          · rename_i hcond
            simp only [pure, Except.pure, Except.ok.injEq] at hs
            subst hs
            rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hz, hval⟩ := hcond
            obtain ⟨hres, hfit⟩ := resolve_dispatch hR hrd hz
            obtain ⟨hblen, hall⟩ := knownBytes_spec cx σ r o' len.toNat bytes hk
            have hvalid : isValidUtf8Slice (rgnData s.mem r) o' len.toNat = true := by
              rw [utf8_congr (buf' := ⟨bytes.toArray⟩) (off' := 0) (fun i hi => ?_)]
              · exact hval
              · obtain ⟨v, hv', hbv⟩ := hall i hi
                rw [byte_agree hR hv' (by omega)]
                simp [E.eval, ByteArray.get!, hbv]
            have hb' : σ.used + 1 + (logCost len).toNat ≤ c0 := by
              simpa [Out.st, St.put] using hb
            obtain ⟨hpos, -⟩ := hR.tick (by omega)
            have hcost : ((Contract.logCost (Contract.args s)).toNat : Int) ≤
                (Contract.args s).cu.toInt := by
              simp only [Contract.logCost, r2]
              show _ ≤ (s.cu - 1).toInt
              rw [cu_pred hpos, hR.cu]
              have : (if len ≥ 100 then len else 100) = logCost len := rfl
              rw [this]
              omega
            obtain ⟨t', hcall, hok⟩ := hsysk _ (Contract.args_cu hpos) hcost
              ⟨_, _, by rw [r1, r2]; exact hres, by rw [r2]; exact hvalid⟩
            refine ⟨hpos, t', hcall, ?_⟩
            obtain ⟨heq, hcu, -⟩ := hok
            have hmid : Rel cx ρ c0
                { σ with used := σ.used + 1 + (logCost len).toNat, steps := σ.steps + 1,
                         pc := σ.pc + 1 }
                { Contract.args s with cu := t'.cu } := by
              refine Rel.ofRegions ?_ hR.nregs hR.nsym hR.regs hR.nframes hR.frames ?_
                (fun r hr => hR.region hr) hR.rodata hR.next (fun i hi => hR.ext i hi)
              · show s.pc + 1 = σ.pc + 1
                rw [hR.pc]
              · show t'.cu.toInt = _
                rw [hcu]
                simp only [Contract.logCost, r2]
                show (s.cu - 1).toInt - _ = _
                rw [cu_pred hpos, hR.cu]
                have : (if len ≥ 100 then len else 100) = logCost len := rfl
                rw [this]
                push_cast
                omega
            rw [heq]
            exact hmid.put (d := 0) (by decide) (.k 0)
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem le32_zero (i : Nat) (hi : i < 4) : (le32Bytes (0 : Int32).toUInt32).get! i = selByte 0 i := by
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem toUInt64_inj8 {a b : UInt8} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt8.toNat_inj.mp
  have := congrArg UInt64.toNat h
  simpa using this

/-- The comparison rule (`sol_memcmp_`): when the conditions it records hold, the handler
continues into a state related to the rule's result. `hsysk` is what `SysOkOn` asks of the
handler on the key. -/
theorem sysCmp_sound (hR : Rel cx ρ c0 σ s) {σ2 : St} {cs : List Cond}
    (hs : sysCmp cx oracle σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok (σ2, cs))
    (hb : σ2.used ≤ c0) (hc : ∀ x ∈ cs, x.holds ρ)
    (hsysk : ∀ t : VmState, Contract.Clean t → ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
      t.getReg 3 ≠ 0 →
      (∃ buf o, resolveReadSlice cx.cfg t.mem (t.getReg 1) (t.getReg 3) = some (buf, o)) →
      (∃ buf o, resolveReadSlice cx.cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) →
      (∃ rid off, Contract.locate cx.cfg t.mem (t.getReg 4) 4 = some (rid, off) ∧
        Contract.writable t.mem rid = true ∧ rid ≠ .input ∧ off % 4 = 0) →
      ∃ t', sys SYS_SOL_MEMCMP t = .cont t' ∧ CmpRes cx.cfg t t' ∧
        Contract.Within (Contract.writes cx.cfg t (t.getReg 4) 4) t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_MEMCMP (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  have r2 : (Contract.args s).getReg 2 = (σ.reg 2).eval ρ := hR.reg (by decide)
  have r3 : (Contract.args s).getReg 3 = (σ.reg 3).eval ρ := hR.reg (by decide)
  have r4 : (Contract.args s).getReg 4 = (σ.reg 4).eval ρ := hR.reg (by decide)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  unfold sysCmp at hs
  dsimp only at hs
  split at hs
  · rename_i a ha
    split at hs
    · rename_i b hb2
      split at hs
      · rename_i len hlen
        split at hs
        · rename_i out hout
          rw [ha] at r1
          rw [hb2] at r2
          rw [hlen] at r3
          rw [hout] at r4
          simp only [E.eval] at r1 r2 r3 r4
          split at hs
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
          · rename_i hz
            split at hs
            · rename_i s1 o1 hrd1
              split at hs
              · rename_i s2 o2 hrd2
                split at hs
                · rename_i dr dO hwr
                  split at hs
                  · rename_i hpl
                    cases hla : symBytes cx σ s1 o1 len.toNat with
                    | error _ => rw [hla] at hs; cases hs
                    | ok la =>
                    rw [hla] at hs
                    simp only [bind, Except.bind] at hs
                    cases hlb : symBytes cx σ s2 o2 len.toNat with
                    | error _ => rw [hlb] at hs; cases hs
                    | ok lb =>
                    rw [hlb] at hs
                    simp only [bind, Except.bind] at hs
                    split at hs
                    · cases hs
                    rename_i q _
                    obtain ⟨k, gs, gd⟩ := q
                    dsimp only at hs
                    split at hs
                    · rename_i hk
                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      obtain ⟨hres1, hfit1⟩ := resolve_dispatch hR hrd1 hz
                      obtain ⟨hres2, hfit2⟩ := resolve_dispatch hR hrd2 hz
                      obtain ⟨hdr, hloc, hwrt, hfitD⟩ := locate_dispatch hR hwr
                      rw [h4] at hfitD
                      have hfl := writeRegion_flat hwr
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpl
                      obtain ⟨hsh, hal⟩ := hpl
                      obtain ⟨hla1, hla2⟩ := symBytes_spec cx σ s1 o1 _ la hla
                      obtain ⟨hlb1, hlb2⟩ := symBytes_spec cx σ s2 o2 _ lb hlb
                      have hb' : σ.used + 1 + (memOpCuCost len).toNat ≤ c0 := by
                        simpa [St.put, St.write_used] using hb
                      obtain ⟨hpos, -⟩ := hR.tick (by omega)
                      have hcost : ((Contract.memCost (Contract.args s)).toNat : Int) ≤
                          (Contract.args s).cu.toInt := by
                        simp only [Contract.memCost, r3]
                        show _ ≤ (s.cu - 1).toInt
                        rw [cu_pred hpos, hR.cu]
                        omega
                      have hrid : dr.id ≠ .input := by
                        rcases hsh with rfl | rfl <;> decide
                      obtain ⟨t', hcall, ⟨heq, hcu, b1, o1', b2, o2', rid, off, hr1', hr2', hl', hbytes⟩,
                          hwith⟩ :=
                        hsysk _ (Contract.args_cu hpos) hcost (by rw [r3]; exact hz)
                          ⟨_, _, by rw [r1, r3]; exact hres1⟩ ⟨_, _, by rw [r2, r3]; exact hres2⟩
                          ⟨_, _, by rw [r4]; exact hloc, hwrt, hrid, hal⟩
                      refine ⟨hpos, t', hcall, ?_⟩
                      rw [r1, r3, show (Contract.args s).mem = s.mem from rfl, hres1] at hr1'
                      rw [r2, r3, show (Contract.args s).mem = s.mem from rfl, hres2] at hr2'
                      rw [r4, show (Contract.args s).mem = s.mem from rfl, hloc] at hl'
                      cases hr1'
                      cases hr2'
                      cases hl'
                      rw [r3] at hbytes
                      have hA : ∀ i, i < len.toNat → (rgnData s.mem s1).get! (o1 + i) =
                          ((la.getD i (.k 0)).eval ρ).toUInt8 :=
                        fun i hi => byte_agree hR (hla2 i hi) (by omega)
                      have hB : ∀ i, i < len.toNat → (rgnData s.mem s2).get! (o2 + i) =
                          ((lb.getD i (.k 0)).eval ρ).toUInt8 :=
                        fun i hi => byte_agree hR (hlb2 i hi) (by omega)
                      have heqs : ∀ i, i < k.toNat →
                          (rgnData s.mem s1).get! (o1 + i) = (rgnData s.mem s2).get! (o2 + i) := by
                        intro i hi
                        have := hc _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
                        simp only [Cond.holds, evalJcc, evalJcc64, Bool.false_eq_true, ↓reduceIte,
                          beq_iff_eq, bsel0_eval] at this
                        rw [hA i (by omega), hB i (by omega)]
                        exact toUInt64_inj8 (by simpa using this)
                      have hne : k.toNat < len.toNat →
                          (rgnData s.mem s1).get! (o1 + k.toNat) ≠ (rgnData s.mem s2).get! (o2 + k.toNat) := by
                        intro hkn heq'
                        have := hc (Cond.jcc false .eq (mkBsel 0 (la.getD k.toNat (.k 0)))
                          (mkBsel 0 (lb.getD k.toNat (.k 0))) false)
                          (List.mem_append_right _ (by rw [ite_eq_left hkn]; exact List.mem_singleton_self _))
                        simp only [Cond.holds, evalJcc, evalJcc64, Bool.false_eq_true, ↓reduceIte,
                          beq_iff_eq, bsel0_eval] at this
                        rw [hA _ hkn, hB _ hkn] at heq'
                        rw [heq'] at this
                        simp at this
                      have hcmp := cmp_go (rgnData s.mem s1) (rgnData s.mem s2) k.toNat o1 o2 len.toNat
                        hk heqs hne
                      have hmid := Rel.afterWrite
                        (σ' := { ({ σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1, guesses := gs, guessed := gd } : St).write dr dO .b4 (cmpDiff la lb k.toNat len.toNat) with pc := σ.pc + 1 })
                        (dr := dr) (dO := dO) hR hfl hwith
                        (fun _ => by rw [r4]; exact hloc) (St.write_regs _ _ _ _ _)
                        (St.write_frames _ _ _ _ _) rfl
                        (by
                          show t'.cu.toInt = _
                          rw [St.write_used, hcu]
                          simp only [Contract.memCost, r3]
                          show (s.cu - 1).toInt - _ = _
                          rw [cu_pred hpos, hR.cu]
                          push_cast
                          omega)
                        (fun r hr j => cell_write_other cx _ hr _ _ _ j)
                        (fun j hj => by
                          rw [h4] at hj
                          show St.cell cx (St.write _ dr dO .b4 _) dr j = _
                          rw [cell_write_same _ _ _ (fun h => by rw [h] at hfl; cases hfl),
                            ite_eq_right (by change ¬(dO ≤ j ∧ j < dO + 4); exact hj)]
                          rfl)
                        (fun _ j h1 h2 => by
                          rw [h4] at h2
                          have hj' := hbytes (j - dO) (by omega)
                          rw [getRegion_id _ _ hfl, show dO + (j - dO) = j by omega] at hj'
                          show _ = ((St.cell cx (St.write _ dr dO .b4 _) dr j).eval ρ).toUInt8
                          rw [cell_write_same _ _ _ (fun h => by rw [h] at hfl; cases hfl),
                            ite_eq_left (by change dO ≤ j ∧ j < dO + 4; omega), hj', mkBsel_eval]
                          show _ = selByte ((cmpDiff la lb k.toNat len.toNat).eval ρ) (j - dO)
                          unfold compareBytesDiffAt
                          rw [hcmp]
                          unfold cmpDiff
                          by_cases hkn : k.toNat < len.toNat
                          · rw [ite_eq_left hkn, ite_eq_left hkn, hA _ hkn, hB _ hkn]
                            simp only [E.eval, evalAlu, evalAlu64, Bool.false_eq_true, ↓reduceIte,
                              bsel0_eval, Option.getD_some]
                            exact (le32_sel _ _ _ (by omega)).symm
                          · rw [ite_eq_right hkn, ite_eq_right hkn]
                            exact le32_zero _ (by omega))
                      rw [heq]
                      exact hmid.put (d := 0) (by decide) (.k 0)
                    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs

theorem step_callSyscall (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    (hsys : SysOkOn cx.keys cx.cfg sys) (hcs : ∀ x ∈ conds, x.holds ρ)
    {h : UInt32} (hf : cx.code.fetch σ.pc = some (.callSyscall h)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  cases hss : sysStep cx oracle σ { σ with used := σ.used + 1, steps := σ.steps + 1 } h with
  | error _ => rw [hss] at hs; cases hs
  | ok q =>
    obtain ⟨σ2, cs⟩ := q
    rw [hss] at hs
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    have hb' : σ2.used ≤ c0 := by simpa [Out.st] using hb
    suffices H : ¬s.cu ≤ 0 ∧ ∃ t', sys h (Contract.args s) = .cont t' ∧
        Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' by
      obtain ⟨hpos, t', hcall, hrel⟩ := H
      rw [Contract.step_syscall hF hpos, invoke_cont hcall]
      exact hrel
    unfold sysStep at hss
    split at hss
    · cases hss
    rename_i hk
    have hk' : h ∈ cx.keys := by simpa using hk
    have unit : ∀ {x : Except String St} {y : St × List Cond},
        x.map (·, ([] : List Cond)) = .ok y → ∃ z, x = .ok z ∧ y = (z, []) := by
      intro x y hx
      cases x with
      | error _ => cases hx
      | ok z => exact ⟨z, rfl, by simp [Except.map] at hx; exact hx.symm⟩
    split at hss
    · rename_i hh
      subst hh
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysCopy_sound hR hz hb' fun t hc hcost hpre =>
        let ⟨t', h1, h2, h3⟩ := hsys.memcpy hk' t hc hcost
          (fun hn => let ⟨x, y, w⟩ := hpre hn; ⟨x rfl, y, w⟩)
        ⟨t', h1, copyOk_move h2, h3⟩
    split at hss
    · rename_i hh
      subst hh
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysCopy_sound hR hz hb' fun t hc hcost hpre =>
        hsys.memmove hk' t hc hcost (fun hn => let ⟨_, y, w⟩ := hpre hn; ⟨y, w⟩)
    split at hss
    · rename_i hh
      subst hh
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysSet_sound hR hz hb' (hsys.memset hk')
    split at hss
    · rename_i hh
      subst hh
      exact sysCmp_sound hR hss hb' hcs (hsys.memcmp hk')
    split at hss
    · rename_i hh
      subst hh
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysLog_sound hR hz hb' (hsys.log hk')
    cases hss

/-- One symbolic step is sound: if it succeeds from a related state, its
recorded conditions hold and its charge fits the budget, then the reference
step lands in a related state (and halts successfully exactly at the
outermost exit). -/
theorem step_sound (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hsys : SysOkOn cx.keys cx.cfg sys)
    (hR : Rel cx ρ c0 σ s) (hs : step cx oracle σ hints = .ok (o, h', conds))
    (hc : ∀ x ∈ conds, x.holds ρ) (hb : o.st.used ≤ c0) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  cases hf : cx.code.fetch σ.pc with
  | none =>
    unfold step at hs
    rw [hf] at hs
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hs
  | some i =>
    cases i with
    | alu64Imm => exact step_alu64Imm ha hv hR hs hb hf
    | alu64Reg => exact step_alu64Reg ha hv hR hs hb hc hf
    | alu32Imm => exact step_alu32Imm ha hv hR hs hb hf
    | alu32Reg => exact step_alu32Reg ha hv hR hs hb hc hf
    | endian => exact step_endian ha hv hR hs hb hf
    | lddw => exact step_lddw ha hv hR hs hb hf
    | ldx => exact step_ldx ha hv hR hs hb hc hf
    | stx => exact step_stx ha hv hR hs hb hc hf
    | stImm => exact step_stImm ha hv hR hs hb hc hf
    | ja => exact step_ja ha hv hR hs hb hf
    | jcc64Imm => exact step_jcc64Imm ha hv hR hs hb hc hf
    | jcc64Reg => exact step_jcc64Reg ha hv hR hs hb hc hf
    | jcc32Imm => exact step_jcc32Imm ha hv hR hs hb hc hf
    | jcc32Reg => exact step_jcc32Reg ha hv hR hs hb hc hf
    | callImm => exact step_callImm ha hv hR hs hb hf
    | callSyscall => exact step_callSyscall ha hv hR hs hb hsys hc hf
    | callReg => exact step_callReg ha hv hR hs hb hc hf
    | exit => exact step_exit ha hv hR hs hb hf

end cases

theorem run_acc {cx : Ctx} {oracle : Option Env} {stop : Nat → Bool} {budget : Nat} :
    ∀ (n : Nat) (σ : St) (hints : List Bool) (acc : List Cond) (o : Out) (h' : List Bool)
      (conds : List Cond), run cx oracle stop budget n σ hints acc = .ok (o, h', conds) →
      ∀ x ∈ acc, x ∈ conds := by
  intro n
  induction n with
  | zero => intro σ hints acc o h' conds h; cases h
  | succ n ih =>
    intro σ hints acc o h' conds h x hx
    simp only [run] at h
    split at h
    · cases h; exact hx
    · split at h
      · cases h
      · split at h
        · cases h; exact List.mem_append_right _ hx
        · cases h
      · split at h
        · exact ih _ _ _ _ _ _ h x (List.mem_append_right _ hx)
        · cases h

/-- A successful symbolic run is sound: from a related state, the reference
machine reaches a state related to the run's result, at the stopping PC or
by halting successfully at the outermost exit. -/
theorem run_sound {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env} {c0 : Int}
    {oracle : Option Env} {stop : Nat → Bool} {budget : Nat}
    (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hsys : SysOkOn cx.keys cx.cfg sys) (hbud : (budget : Int) ≤ c0) :
    ∀ (n : Nat) (σ : St) (s : VmState) (hints : List Bool) (acc : List Cond) (o : Out)
      (h' : List Bool) (conds : List Cond),
      Rel cx ρ c0 σ s → run cx oracle stop budget n σ hints acc = .ok (o, h', conds) →
      (∀ x ∈ conds, x.holds ρ) →
      ∃ s', Rel cx ρ c0 o.st s' ∧ ∃ k, ∀ fuel, runFuel p sys (k + fuel) s =
        (match o with
          | .next _ => runFuel p sys fuel s'
          | .exit _ => .halt .ok s') := by
  intro n
  induction n with
  | zero => intro σ s hints acc o h' conds _ h; cases h
  | succ n ih =>
    intro σ s hints acc o h' conds hR h hc
    simp only [run] at h
    split at h
    · cases h
      exact ⟨s, hR, 0, fun fuel => by simp⟩
    · cases hst : step cx oracle σ hints with
      | error e => rw [hst] at h; cases h
      | ok r =>
        obtain ⟨o1, h1, c1⟩ := r
        rw [hst] at h
        cases o1 with
        | exit t =>
          dsimp only at h
          split at h
          · rename_i hu
            cases h
            have hres := step_sound ha hv hsys hR hst
              (fun x hx => hc x (List.mem_append_left _ hx)) (by simp only [Out.st]; omega)
            cases hstep : stepInsn p sys s with
            | cont s1 => rw [hstep] at hres; exact hres.elim
            | halt code s1 =>
              rw [hstep] at hres
              cases code <;> first
                | exact hres.elim
                | exact ⟨s1, hres, 1, fun fuel => by rw [Nat.add_comm, runFuel, hstep]⟩
          · cases h
        | next t =>
          dsimp only at h
          split at h
          · rename_i hu
            have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx =>
              hc x (run_acc _ _ _ _ _ _ _ h x (List.mem_append_left _ hx))
            have hres := step_sound ha hv hsys hR hst hc1 (by simp only [Out.st]; omega)
            cases hstep : stepInsn p sys s with
            | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
            | cont s1 =>
              rw [hstep] at hres
              obtain ⟨s', hR', k, hk⟩ := ih t s1 h1 (c1 ++ acc) o h' conds hres h hc
              refine ⟨s', hR', k + 1, fun fuel => ?_⟩
              rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
              exact hk fuel
          · cases h


/-! ## The built-in syscall handler -/

theorem consume_isSome {s : VmState} {c : UInt64} (hc : Contract.Clean s)
    (hle : (c.toNat : Int) ≤ s.cu.toInt) : ∃ s1, consumeCu s c = some s1 := by
  unfold consumeCu
  have hge0 : 0 ≤ s.cu.toInt := by
    have := Int64.le_iff_toInt_le.mp hc
    exact this
  have hbv : s.cu.toBitVec.toNat = s.cu.toUInt64.toNat := rfl
  have hcuInt : s.cu.toInt = s.cu.toBitVec.toInt := rfl
  have hcond := BitVec.toInt_eq_toNat_cond s.cu.toBitVec
  have hltHalf : 2 * s.cu.toBitVec.toNat < 2 ^ 64 := by
    by_cases hlt : 2 * s.cu.toBitVec.toNat < 2 ^ 64
    · exact hlt
    · simp only [hlt, ↓reduceIte] at hcond
      have hbound : s.cu.toBitVec.toNat < 2 ^ 64 := s.cu.toBitVec.isLt
      omega
  have hstEq : s.cu.toInt = (s.cu.toUInt64.toNat : Int) := by
    rw [hcuInt, hcond]
    simp only [hltHalf, ↓reduceIte]
    rw [hbv]
  have h1 : ¬ s.cu < 0 := by
    rw [Int64.lt_iff_toInt_lt]
    change ¬ s.cu.toInt < 0
    omega
  have h2 : ¬ c > s.cu.toUInt64 := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt]
    omega
  simp [h1, h2]

theorem blit_some {cfg : AgaveConfig} {m : GuestMem} {a len : UInt64} {rid : MemRegionId} {off : Nat}
    (hl : Contract.locate cfg m a len = some (rid, off)) (hw : Contract.writable m rid = true)
    (buf : ByteArray) (o : Nat) : ∃ m', blitGuestSliceFrom cfg m a buf o len = some m' := by
  unfold blitGuestSliceFrom
  split
  · exact ⟨_, rfl⟩
  · unfold Contract.locate at hl
    cases h1 : m.stack.sliceOffset cfg a len with
    | some o1 =>
      rw [h1] at hl; cases hl
      simp [h1, show m.stack.writable = true from hw]
    | none =>
      rw [h1] at hl
      cases h2 : m.input.offsetOf a len with
      | some o2 =>
        rw [h2] at hl; cases hl
        simp [h1, h2, show m.input.writable = true from hw]
      | none =>
        rw [h2] at hl
        cases h3 : m.heap.offsetOf a len with
        | some o3 =>
          rw [h3] at hl; cases hl
          simp [h1, h2, h3, show m.heap.writable = true from hw]
        | none => rw [h3] at hl; cases hl

theorem fill_some {cfg : AgaveConfig} {m : GuestMem} {a len : UInt64} {rid : MemRegionId} {off : Nat}
    (hl : Contract.locate cfg m a len = some (rid, off)) (hw : Contract.writable m rid = true)
    (v : UInt8) : ∃ m', fillGuestSlice cfg m a len v = some m' := by
  unfold fillGuestSlice
  split
  · exact ⟨_, rfl⟩
  · unfold Contract.locate at hl
    cases h1 : m.stack.sliceOffset cfg a len with
    | some o1 =>
      rw [h1] at hl; cases hl
      simp [h1, show m.stack.writable = true from hw]
    | none =>
      rw [h1] at hl
      cases h2 : m.input.offsetOf a len with
      | some o2 =>
        rw [h2] at hl; cases hl
        simp [h1, h2, show m.input.writable = true from hw]
      | none =>
        rw [h2] at hl
        cases h3 : m.heap.offsetOf a len with
        | some o3 =>
          rw [h3] at hl; cases hl
          simp [h1, h2, h3, show m.heap.writable = true from hw]
        | none => rw [h3] at hl; cases hl

/-- A result slot on the stack or heap at an offset that is a multiple of four passes the
runtime's alignment check, whatever the input buffer's host address. -/
theorem hostAligned_of_locate {c : SyscallCfg} {m : GuestMem} {a : UInt64} {rid : MemRegionId}
    {off : Nat} (hl : Contract.locate c.vm m a 4 = some (rid, off)) (hr : rid ≠ .input)
    (ha : off % 4 = 0) : hostAligned c m a 4 4 = true := by
  unfold hostAligned hostOffset
  unfold Contract.locate at hl
  cases h1 : m.stack.sliceOffset c.vm a 4 with
  | some o =>
    rw [h1] at hl; cases hl
    simp [ha]
  | none =>
    rw [h1] at hl
    cases h2 : m.input.offsetOf a 4 with
    | some o => rw [h2] at hl; cases hl; exact absurd rfl hr
    | none =>
      rw [h2] at hl
      cases h3 : m.heap.offsetOf a 4 with
      | some o =>
        rw [h3] at hl; cases hl
        simp [ha]
      | none => rw [h3] at hl; cases hl

/-- trjitt's built-in handler continues on every copy, fill, comparison and log the executor
accepts, for every set of keys. -/
theorem sys_ok_builtin_on (keys : List UInt32) (c : SyscallCfg) :
    SysOkOn keys c.vm (solanaBuiltinSyscallHandler c) := by
  refine ⟨fun _ t hc hcost hpre => ?_, fun _ t hc hcost hpre => ?_, fun _ t hc hcost hpre => ?_,
    fun _ t hc hcost hz h1 h2 h4 => ?_, fun _ t hc hcost hpre => ?_⟩
  · obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    have hcont : ∃ t', solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY t = .cont t' := by
      have e : solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY t =
          match consumeCu t (Contract.memCost t) with
          | none => .halt .outOfCompute { t with cu := -1 }
          | some s1 =>
            if t.getReg 3 > 0 && absDiffU64 (t.getReg 1) (t.getReg 2) < t.getReg 3 then
              .halt .syscallAbort s1
            else
              match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
              | none => .halt .accessViolation s1
              | some (srcBuf, srcOff) =>
                match blitGuestSliceFrom c.vm s1.mem (t.getReg 1) srcBuf srcOff (t.getReg 3) with
                | none => .halt .accessViolation s1
                | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl
      rw [e, hs1]
      dsimp only
      rw [hm]
      by_cases hz : t.getReg 3 = 0
      · simp [hz, resolveReadSlice, blitGuestSliceFrom]
      · obtain ⟨hle, ⟨buf, o, hres⟩, rid, off, hloc, hwr⟩ := hpre hz
        obtain ⟨m', hb⟩ := blit_some hloc hwr buf o
        have hnov : ¬ absDiffU64 (t.getReg 1) (t.getReg 2) < t.getReg 3 := UInt64.not_lt.mpr hle
        simp [hnov, hres, hb]
    obtain ⟨t', ht'⟩ := hcont
    refine ⟨t', ht', (Contract.memcpy_meets c).result t t' hc ht', ?_⟩
    have := (Contract.memcpy_meets c).within t hc
    rw [ht'] at this
    exact this
  · obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    have hcont : ∃ t', solanaBuiltinSyscallHandler c SYS_SOL_MEMMOVE t = .cont t' := by
      have e : solanaBuiltinSyscallHandler c SYS_SOL_MEMMOVE t =
          match consumeCu t (Contract.memCost t) with
          | none => .halt .outOfCompute { t with cu := -1 }
          | some s1 =>
            match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
            | none => .halt .accessViolation s1
            | some (srcBuf, srcOff) =>
              match blitGuestSliceFrom c.vm s1.mem (t.getReg 1) srcBuf srcOff (t.getReg 3) with
              | none => .halt .accessViolation s1
              | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl
      rw [e, hs1]
      dsimp only
      rw [hm]
      by_cases hz : t.getReg 3 = 0
      · simp [hz, resolveReadSlice, blitGuestSliceFrom]
      · obtain ⟨⟨buf, o, hres⟩, rid, off, hloc, hwr⟩ := hpre hz
        obtain ⟨m', hb⟩ := blit_some hloc hwr buf o
        simp [hres, hb]
    obtain ⟨t', ht'⟩ := hcont
    refine ⟨t', ht', (Contract.memmove_meets c).result t t' hc ht', ?_⟩
    have := (Contract.memmove_meets c).within t hc
    rw [ht'] at this
    exact this
  · obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    have hcont : ∃ t', solanaBuiltinSyscallHandler c SYS_SOL_MEMSET t = .cont t' := by
      have e : solanaBuiltinSyscallHandler c SYS_SOL_MEMSET t =
          match consumeCu t (Contract.memCost t) with
          | none => .halt .outOfCompute { t with cu := -1 }
          | some s1 =>
            match fillGuestSlice c.vm s1.mem (t.getReg 1) (t.getReg 3) (t.getReg 2).toUInt8 with
            | none => .halt .accessViolation s1
            | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl
      rw [e, hs1]
      dsimp only
      rw [hm]
      by_cases hz : t.getReg 3 = 0
      · simp [hz, fillGuestSlice]
      · obtain ⟨rid, off, hloc, hwr⟩ := hpre hz
        obtain ⟨m', hb⟩ := fill_some hloc hwr (t.getReg 2).toUInt8
        simp [hb]
    obtain ⟨t', ht'⟩ := hcont
    refine ⟨t', ht', (Contract.memset_meets c).result t t' hc ht', ?_⟩
    have := (Contract.memset_meets c).within t hc
    rw [ht'] at this
    exact this
  · obtain ⟨b1, o1, hr1⟩ := h1
    obtain ⟨b2, o2, hr2⟩ := h2
    obtain ⟨rid, off, hl, hw, hr, hal⟩ := h4
    obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    have e : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP t =
        match consumeCu t (Contract.memCost t) with
        | none => .halt .outOfCompute { t with cu := -1 }
        | some s1 =>
          match resolveReadSlice c.vm s1.mem (t.getReg 1) (t.getReg 3) with
          | none => .halt .accessViolation s1
          | some (b1, off1) =>
            match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
            | none => .halt .accessViolation s1
            | some (b2, off2) =>
              match writeGuestSlice c.vm s1.mem (t.getReg 4)
                  (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (t.getReg 3).toNat).toUInt32) with
              | none => .halt .accessViolation s1
              | some mem' =>
                if !hostAligned c s1.mem (t.getReg 4) 4 4 then .halt .syscallAbort s1
                else .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl
    obtain ⟨m', hb⟩ := blit_some hl hw
      (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (t.getReg 3).toNat).toUInt32) 0
    have hcont : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP t =
        .cont ({ s1 with mem := m' }.setReg 0 0) := by
      rw [e, hs1]
      dsimp only
      rw [hm, hr1, hr2]
      dsimp only
      rw [Contract.writeGuestSlice_le32, hb]
      dsimp only
      rw [hostAligned_of_locate hl hr hal]
      rfl
    refine ⟨_, hcont, ?_, ?_⟩
    · obtain ⟨x, y, -, rest⟩ := (Contract.memcmp_meets c).result t _ hc hcont
      exact ⟨x, y, rest⟩
    · have := (Contract.memcmp_meets c).within t hc
      rw [hcont] at this
      exact this
  · obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    obtain ⟨buf, off, hres, hval⟩ := hpre
    have e : solanaBuiltinSyscallHandler c SYS_SOL_LOG t =
        match consumeCu t (Contract.logCost t) with
        | none => .halt .outOfCompute { t with cu := -1 }
        | some s1 =>
          match resolveReadSlice c.vm s1.mem (t.getReg 1) (t.getReg 2) with
          | none => .halt .accessViolation s1
          | some (buf, off) =>
            if !isValidUtf8Slice buf off (t.getReg 2).toNat then .halt .syscallAbort s1
            else .cont (s1.setReg 0 0) := rfl
    have hcont : solanaBuiltinSyscallHandler c SYS_SOL_LOG t = .cont (s1.setReg 0 0) := by
      rw [e, hs1]
      dsimp only
      rw [hm, hres]
      simp [hval]
    exact ⟨_, hcont, (Contract.log_meets c).result t _ hc hcont⟩

/-- trjitt's built-in handler meets every rule the executor has. -/
theorem sys_ok_builtin (c : SyscallCfg) : SysOk c.vm (solanaBuiltinSyscallHandler c) :=
  sys_ok_builtin_on allKeys c

#trjitt_verify_axioms step_sound
#trjitt_verify_axioms run_sound
#trjitt_verify_axioms sys_ok_builtin

end Trjitt.Decompile.Sym
