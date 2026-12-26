import Trjitt.Decompile.SymSound
import Trjitt.Decompile.Contract
import Std.Data.HashMap.Lemmas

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

/-! ### Repeated reads of a fixed symbolic state

Build the indexes once, outside the region/byte loops. First match wins in
both association lists and logs, including partially overwritten words. -/

def byteIndex (xs : List (Nat × UInt8)) : Std.HashMap Nat UInt8 :=
  xs.foldr (fun p m => m.insert p.1 p.2) ∅

theorem byteIndex_get (xs : List (Nat × UInt8)) (j : Nat) :
    (byteIndex xs)[j]? = lookup xs j := by
  induction xs with
  | nil => simp [byteIndex, lookup]
  | cons p xs ih =>
    obtain ⟨i, v⟩ := p
    change ((byteIndex xs).insert i v)[j]? = _
    simp only [Std.HashMap.getElem?_insert, ih, lookup, beq_iff_eq]

abbrev ByteWrites := Std.HashMap Nat E

private def putWord (o : Nat) (v : E) : Nat → ByteWrites → ByteWrites
  | 0, m => m
  | n + 1, m => putWord o v n (m.insert (o + n) (mkBsel n v))

private theorem putWord_get (o : Nat) (v : E) (n : Nat) (m : ByteWrites) (j : Nat) :
    (putWord o v n m)[j]? =
      if o ≤ j ∧ j < o + n then some (mkBsel (j - o) v) else m[j]? := by
  induction n generalizing m with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [putWord, ih, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq]
    by_cases h : o + n = j
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right h]
      split <;> split <;> first | rfl | omega

def Log.index (l : Log) : ByteWrites :=
  l.foldr (fun (o, w, v) m => putWord o v w.bytes.toNat m) ∅

theorem Log.index_get (l : Log) (j : Nat) : (Log.index l)[j]? = Log.byteAt l j := by
  induction l with
  | nil => simp [Log.index, Log.byteAt]
  | cons x l ih =>
    obtain ⟨o, w, v⟩ := x
    change (putWord o v w.bytes.toNat (Log.index l))[j]? = _
    rw [putWord_get, ih, Log.byteAt]

abbrev ExtWrites := Std.HashMap Nat ByteWrites

def extIndex (xs : List (Nat × Nat × MemWidth × E)) : ExtWrites :=
  xs.foldr (fun (i, o, w, v) m =>
    m.alter i fun old => some (putWord o v w.bytes.toNat (old.getD ∅))) ∅

theorem extIndex_get (xs : List (Nat × Nat × MemWidth × E)) (i j : Nat) :
    ((extIndex xs)[i]?.getD ∅)[j]? = extByteAt xs i j := by
  induction xs with
  | nil => simp [extIndex, extByteAt]
  | cons x xs ih =>
    obtain ⟨r, o, w, v⟩ := x
    change (((extIndex xs).alter r (fun old =>
      some (putWord o v w.bytes.toNat (old.getD ∅))))[i]?.getD ∅)[j]? = _
    rw [Std.HashMap.getElem?_alter, extByteAt]
    by_cases h : r = i
    · subst r
      simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, putWord_get, ih, true_and]
    · simp [h, ih]

structure CellIndex where
  stack : ByteWrites
  heap : ByteWrites
  input : ByteWrites
  ext : ExtWrites
  known : Std.HashMap Nat UInt8

def St.index (σ : St) (known : List (Nat × UInt8)) : CellIndex :=
  ⟨Log.index σ.stack, Log.index σ.heap, Log.index σ.input, extIndex σ.ext, byteIndex known⟩

/-- Read one byte after selecting the region's log. `base = none` means
    zero-initialized memory, otherwise the offset in the input space. -/
def CellIndex.read (idx : CellIndex) (writes : ByteWrites) (base : Option Nat) (j : Nat) : E :=
  match writes[j]? with
  | some e => e
  | none =>
    match base with
    | none => .k 0
    | some b =>
      match idx.known[b + j]? with
      | some v => .k v.toUInt64
      | none => .byte (b + j)

def CellIndex.cell (idx : CellIndex) (extBase : Nat → Nat) (ro : Nat → Option UInt8) : Rgn → Nat → E
  | .stack => idx.read idx.stack none
  | .heap => idx.read idx.heap none
  | .input => idx.read idx.input (some 0)
  | .ext i => idx.read (idx.ext[i]?.getD ∅) (some (extBase i))
  | .rodata => fun j => .k ((ro j).getD 0).toUInt64

theorem St.index_cell (cx : Ctx) (σ : St) :
    (σ.index cx.known).cell cx.extBase (fun j => (byteIndex cx.ro)[j]?) = σ.cell cx := by
  funext r j
  cases r <;> simp only [CellIndex.cell, CellIndex.read, St.index, Log.index_get, extIndex_get,
    byteIndex_get, Nat.zero_add, St.cell, inputByte]
  all_goals try rfl
  case stack => cases Log.byteAt σ.stack j <;> rfl
  case heap => cases Log.byteAt σ.heap j <;> rfl
  case rodata => cases lookup cx.ro j <;> rfl
  case ext i => cases extByteAt σ.ext i j <;> rfl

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

/-- A register may be set to the constant the machine holds in it: after a guessed address the
path assumes the register's value (`addrOf_sound`), and the executor keeps it as a constant. -/
theorem Rel.pin {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {r : Reg} (hr : regOk r = true) {v : UInt64} (h : s.getReg r = v) :
    Rel cx ρ c0 (σ.put r (.k v)) s := by
  have hp := hR.put hr (.k v)
  have hlt : r.toNat < s.regs.size := by rw [hR.nregs]; simpa [regOk] using hr
  have hs : s.setReg r ((E.k v).eval ρ) = s := by
    have hreg : s.regs.set! r.toNat s.regs[r.toNat]! = s.regs := by
      apply Array.ext
      · exact array_set_bang_size _ _ _
      · intro i h1 h2
        by_cases he : r.toNat = i
        · subst he; simp [Array.set!_eq_setIfInBounds, getElem!_pos, hlt]
        · simp only [Array.set!_eq_setIfInBounds]
          exact Array.getElem_setIfInBounds_ne h2 he
    simp only [E.eval, ← h, VmState.setReg, VmState.getReg, hreg]
  rwa [hs] at hp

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

/-- The write destination a region names (`.rodata`, which no write reaches, names the stack). -/
def Rgn.dst : Rgn → SliceDst
  | .stack => .stack
  | .heap => .heap
  | .input => .input
  | .rodata => .stack
  | .ext i => .ext i

/-- The regions `Rel` holds as `Region`s: the stack, the heap and the first input region. -/
def Rgn.flat : Rgn → Bool
  | .stack | .heap | .input => true
  | _ => false

theorem region_dst (m : GuestMem) {r : Rgn} (hr : r ≠ .rodata) :
    (r.dst.region m).data = rgnData m r := by
  cases r <;> first | rfl | exact absurd rfl hr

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

/-- A symbolic syscall destination slice is located as `locateWrite` does, in a writable region. -/
theorem locate_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : writeRegion cx a len = some (r, o)) :
    r ≠ .rodata ∧ locateWrite cx.cfg s.mem a len = some (r.dst, o) ∧
      (r.dst.region s.mem).writable = true ∧ o + len.toNat ≤ (cx.shape r).size := by
  have hs := sliceOffset_shape hR.stack.vaddr hR.stack.size cx.cfg
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  have hro := hR.rodata.offsetOf
  unfold writeRegion at h
  unfold locateWrite
  simp only [hs, hi, hh, hro]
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
      | none =>
        rw [h3] at h
        unfold extStore at h
        cases h4 : cx.rodata.offsetOf a len with
        | some _ => rw [h4] at h; cases h
        | none =>
          rw [h4] at h
          dsimp only at h ⊢
          rw [hR.extFind]
          cases hf : cx.extFind a len with
          | none => rw [hf] at h; cases h
          | some p =>
            obtain ⟨i, o'⟩ := p
            rw [hf] at h
            dsimp only at h
            obtain ⟨hi', _, hsh, hfit⟩ := hR.extFound hf
            have hw : (cx.ext[i]?.map (·.writable)).getD false = cx.ext[i].writable := by
              simp [hi']
            rw [hw] at h
            split at h
            · rename_i hwr
              cases h
              refine ⟨fun h => Rgn.noConfusion h, rfl, ?_, by rw [hsh]; exact hfit⟩
              show (s.mem.extRegions[i]!).writable = true
              rw [(hR.ext i hi').writable, getElem!_pos cx.ext i hi']
              exact hwr
            · cases h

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
      locateWrite cfg s.mem (s.getReg 4) 4 = some (rid, off) ∧
      ∀ j < 4, (rid.region t.mem).data.get! (off + j) =
        (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (s.getReg 3).toNat).toUInt32).get! j

/-! ## Sysvars -/

/-- The context's sysvars are the table's under `ρ`: each has data of its size whose byte `j` is
the value of its cell `SvShape.byte j`. The slot's table is bound once for a block; a run's
`ρ.vars` at a sysvar's words are that table's data. -/
def SvRel (cx : Ctx) (ρ : Env) (sv : SysvarTable) : Prop :=
  ∀ sh ∈ cx.sysvars, ∃ d, sv.find sh.id = some d ∧ d.size = sh.size ∧
    ∀ j, j < sh.size → d.get! j = ((sh.byte j).eval ρ).toUInt8

/-- A context without sysvars asks nothing of the table. -/
theorem SvRel.nil {cx : Ctx} (h : cx.sysvars = []) (ρ : Env) (sv : SysvarTable) : SvRel cx ρ sv := by
  intro sh hs
  rw [h] at hs
  cases hs

theorem Ctx.sysvar_spec {cx : Ctx} {id : ByteArray} {sh : SvShape} (h : cx.sysvar id = some sh) :
    sh ∈ cx.sysvars ∧ sh.id = id := by
  unfold Ctx.sysvar at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The sysvar's data under `SvRel`, found by the id the context gives it. -/
theorem SvRel.get {cx : Ctx} {ρ : Env} {sv : SysvarTable} (h : SvRel cx ρ sv) {id : ByteArray}
    {sh : SvShape} (hs : cx.sysvar id = some sh) :
    ∃ d, sv.find id = some d ∧ d.size = sh.size ∧
      ∀ j, j < sh.size → d.get! j = ((sh.byte j).eval ρ).toUInt8 := by
  obtain ⟨hm, rfl⟩ := Ctx.sysvar_spec hs
  exact h sh hm

/-- A sysvar getter's result: register 0 set to `r0`, `cost` units charged, and `bytes` written at
`dst` (nothing when `bytes` is empty). -/
def SvRes (cfg : AgaveConfig) (s t : VmState) (cost : Nat) (dst : UInt64) (bytes : ByteArray)
    (r0 : UInt64) : Prop :=
  t = { s with regs := s.regs.set! 0 r0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - cost ∧
    (bytes.size ≠ 0 → ∃ d off, locateWrite cfg s.mem dst bytes.size.toUInt64 = some (d, off) ∧
      ∀ j < bytes.size, (d.region t.mem).data.get! (off + j) = bytes.get! j)

/-- The typed sysvar getters: key, sysvar id, the sysvar's size, the bytes the getter writes and
its units. -/
def TypedSysvar (key : UInt32) (id : ByteArray) (size n : Nat) (cost : UInt64) : Prop :=
  (key = SYS_SOL_GET_CLOCK_SYSVAR ∧ id = SYSVAR_CLOCK_ID ∧ size = 40 ∧ n = 40 ∧ cost = 140) ∨
  (key = SYS_SOL_GET_RENT_SYSVAR ∧ id = SYSVAR_RENT_ID ∧ size = 17 ∧ n = 24 ∧ cost = 124)

theorem append_get! (a b : ByteArray) (i : Nat) :
    (a ++ b).get! i = if i < a.size then a.get! i else b.get! (i - a.size) := by
  have ha : a.data.size = a.size := rfl
  rw [Contract.get!_eq, Contract.get!_eq, Contract.get!_eq, ByteArray.data_append]
  split
  · rw [Array.getElem?_append_left (by omega)]
  · rw [Array.getElem?_append_right (by omega), ha]

theorem zeroBytes_get! (n i : Nat) : (zeroBytes n).get! i = 0 := by
  rw [Contract.get!_eq]
  show (Array.replicate n (0 : UInt8))[i]?.getD 0 = 0
  rw [Array.getElem?_replicate]
  split <;> rfl

theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  show (Array.replicate n (0 : UInt8)).size = n
  simp

/-- A slice write of `b` rewrites only the bytes it lands on, and those hold `b`. -/
theorem write_rewrites {cfg : AgaveConfig} {m m' : GuestMem} {vaddr : UInt64} {b : ByteArray}
    (h : writeGuestSlice cfg m vaddr b = some m') :
    Contract.Rewrites m m' (Contract.image cfg m vaddr b.size.toUInt64) ∧
      (b.size ≠ 0 → ∃ d off, locateWrite cfg m vaddr b.size.toUInt64 = some (d, off) ∧
        ∀ j < b.size, (d.region m').data.get! (off + j) = b.get! j) := by
  unfold writeGuestSlice at h
  split at h
  · rename_i hz
    cases h
    have hz' : b.size = 0 := by simpa using hz
    refine ⟨?_, fun hn => absurd hz' hn⟩
    rw [hz']
    exact Contract.Rewrites.refl _ _
  · split at h
    · cases h
    · rename_i hz hbig
      have hlt : b.size < 2 ^ 64 := by
        have : ¬ b.size ≥ UInt64.size := by simpa using hbig
        simp [UInt64.size] at this; omega
      have hn : (UInt64.ofNat b.size).toNat = b.size := by
        rw [UInt64.toNat_ofNat_of_lt' hlt]
      have hz' : b.size ≠ 0 := by simpa using hz
      have hb := Contract.blit_rewrites (src := b) (srcOff := 0)
        (fun _ => by rw [hn]; omega) h
      refine ⟨hb.1, fun _ => ?_⟩
      obtain ⟨d, off, hl, hd⟩ := hb.2 (fun h0 => hz' (by
        have := congrArg UInt64.toNat h0; rw [hn] at this; simpa using this))
      exact ⟨d, off, hl, fun j hj => by rw [hd j (by rw [hn]; exact hj), Nat.zero_add]⟩

/-- A continuing `sol_get_stack_height` changes nothing but `r0`, which becomes the invocation
depth `height`, and charges 100 units. -/
def HeightOk (height : Nat) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 height.toUInt64, cu := t.cu } ∧ t.cu.toInt = s.cu.toInt - 100

/-- A continuing syscall that changes only the meter and `r0 = 0`, charging `cost` units
(`sol_log_pubkey`, `sol_log_data`). -/
def ChargeOk (cost : Nat) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu } ∧ t.cu.toInt = s.cu.toInt - cost

/-- The address word of slice descriptor `i` of the array `D` at `dOff`. -/
def descPtr (D : ByteArray) (dOff i : Nat) : UInt64 := Sbpf.readU64LE D (dOff + i * 16)

/-- The length word of slice descriptor `i` of the array `D` at `dOff`. -/
def descLen (D : ByteArray) (dOff i : Nat) : UInt64 := Sbpf.readU64LE D (dOff + i * 16 + 8)

/-- The lengths of descriptors `i ..< i + k`, summed. -/
def descLenSum (D : ByteArray) (dOff : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => (descLen D dOff i).toNat + descLenSum D dOff k (i + 1)

/-- A continuing `sol_try_find_program_address`: `r0 = 0`, `cost` units charged, and two writes,
the 32 bytes `h` at `r4` (giving `tm`), then the bump byte `b` at `r5`. -/
def FindRes (cfg : AgaveConfig) (s t : VmState) (cost : Nat) (h : ByteArray) (b : UInt8) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - cost ∧
    ∃ tm : VmState, tm = { s with cu := t.cu, mem := tm.mem } ∧
      Contract.Within (Contract.writes cfg s (s.getReg 4) 32) s tm ∧
      (∃ d off, locateWrite cfg s.mem (s.getReg 4) 32 = some (d, off) ∧
        ∀ j < 32, (d.region tm.mem).data.get! (off + j) = h.get! j) ∧
      Contract.Within (Contract.writes cfg tm (s.getReg 5) 1) tm t ∧
      (∃ d off, locateWrite cfg tm.mem (s.getReg 5) 1 = some (d, off) ∧
        (d.region t.mem).data.get! off = b)

/-- The descriptor array at `r1` of `r2` 16-byte slice descriptors (a derivation's seeds,
`sol_log_data`'s slices) lies on the stack, the heap or the read-only image, at a host offset that
is a multiple of 8 (`fixedHostOffset`). -/
def DescsOk (cfg : AgaveConfig) (t : VmState) : Prop :=
  t.getReg 2 ≠ 0 → ∃ off, fixedHostOffset cfg t.mem (t.getReg 1) (t.getReg 2 * 16) = some off ∧
    off % 8 = 0

/-- What the symbolic executor assumes of the handler on each syscall key in `keys` it has a
rule for: whenever the reference preconditions hold (enough compute units, readable sources,
a writable destination, nonoverlapping for `sol_memcpy_`, a stack or heap result at an aligned
offset for `sol_memcmp_`, valid UTF-8 for `sol_log_`), the callee continues and meets its
contract; `sol_get_stack_height` returns the invocation depth `height`. A key outside `keys` asks nothing. The derivations compute
the hash and the curve decision with `cr`; the search, given the candidate `k` it takes, charges
`pdaUnits` for each of the `k + 1` candidates and writes the address at `r4` and the bump at `r5`.
`sol_log_pubkey` and `sol_log_data` only charge, once their slices are readable and
`sol_log_data`'s descriptor array is placed as `DescsOk` says. `sys_ok_builtin_on` shows this for
`solanaBuiltinSyscallHandler` and every `keys`. -/
structure SysOkOn (keys : List UInt32) (cfg : AgaveConfig) (sv : SysvarTable) (height : Nat)
    (cr : Crypto) (sys : SyscallHandler) : Prop where
  memcpy : SYS_SOL_MEMCPY ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 → t.getReg 3 ≤ absDiffU64 (t.getReg 1) (t.getReg 2) ∧
      (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
      ∃ rid off, locateWrite cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        (rid.region t.mem).writable = true) →
    ∃ t', sys SYS_SOL_MEMCPY t = .cont t' ∧ Contract.CopyOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memmove : SYS_SOL_MEMMOVE ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 →
      (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
      ∃ rid off, locateWrite cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        (rid.region t.mem).writable = true) →
    ∃ t', sys SYS_SOL_MEMMOVE t = .cont t' ∧ Contract.MoveOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memset : SYS_SOL_MEMSET ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
    (t.getReg 3 ≠ 0 →
      ∃ rid off, locateWrite cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
        (rid.region t.mem).writable = true) →
    ∃ t', sys SYS_SOL_MEMSET t = .cont t' ∧ Contract.SetOk cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) (t.getReg 3)) t t'
  memcmp : SYS_SOL_MEMCMP ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt → t.getReg 3 ≠ 0 →
    (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 3) = some (buf, o)) →
    (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) →
    (∃ rid off, locateWrite cfg t.mem (t.getReg 4) 4 = some (rid, off) ∧
      (rid.region t.mem).writable = true ∧ (rid = .stack ∨ rid = .heap) ∧ off % 4 = 0) →
    ∃ t', sys SYS_SOL_MEMCMP t = .cont t' ∧ CmpRes cfg t t' ∧
      Contract.Within (Contract.writes cfg t (t.getReg 4) 4) t t'
  log : SYS_SOL_LOG ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((Contract.logCost t).toNat : Int) ≤ t.cu.toInt →
    (∃ buf off, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 2) = some (buf, off) ∧
      isValidUtf8Slice buf off (t.getReg 2).toNat = true) →
    ∃ t', sys SYS_SOL_LOG t = .cont t' ∧ Contract.LogOk cfg t t'
  typed : ∀ key id size n cost, TypedSysvar key id size n cost → key ∈ keys →
    ∀ t : VmState, Contract.Clean t → (cost.toNat : Int) ≤ t.cu.toInt →
    t.getReg 1 < 0x400000000 →
    (∃ d off, locateWrite cfg t.mem (t.getReg 1) n.toUInt64 = some (d, off) ∧
      (d.region t.mem).writable = true ∧ (d = .stack ∨ d = .heap) ∧ off % 8 = 0) →
    ∀ b, sv.find id = some b → b.size = size →
    ∃ t', sys key t = .cont t' ∧
      SvRes cfg t t' cost.toNat (t.getReg 1) (b ++ zeroBytes (n - size)) 0 ∧
      Contract.Within (Contract.writes cfg t (t.getReg 1) n.toUInt64) t t'
  getSysvar : SYS_SOL_GET_SYSVAR ∈ keys → ∀ t : VmState, Contract.Clean t →
    ((100 + memOpCuCost (t.getReg 4)).toNat : Int) ≤ t.cu.toInt → t.getReg 2 < 0x400000000 →
    (t.getReg 4 ≠ 0 → ∃ d off, locateWrite cfg t.mem (t.getReg 2) (t.getReg 4) = some (d, off) ∧
      (d.region t.mem).writable = true) →
    ∀ buf o, resolveReadSlice cfg t.mem (t.getReg 1) 32 = some (buf, o) →
    (t.getReg 3).toNat + (t.getReg 4).toNat < 2 ^ 64 →
    ∀ b, sv.find (buf.extract o (o + 32)) = some b →
    ∃ t', sys SYS_SOL_GET_SYSVAR t = .cont t' ∧
      (b.size < (t.getReg 3).toNat + (t.getReg 4).toNat →
        SvRes cfg t t' (100 + memOpCuCost (t.getReg 4)).toNat (t.getReg 2) ByteArray.empty 1 ∧
        Contract.Within (Contract.writes cfg t (t.getReg 2) 0) t t') ∧
      (¬b.size < (t.getReg 3).toNat + (t.getReg 4).toNat →
        SvRes cfg t t' (100 + memOpCuCost (t.getReg 4)).toNat (t.getReg 2)
          (b.extract (t.getReg 3).toNat ((t.getReg 3).toNat + (t.getReg 4).toNat)) 0 ∧
        Contract.Within (Contract.writes cfg t (t.getReg 2) (t.getReg 4)) t t')
  stackHeight : SYS_SOL_GET_STACK_HEIGHT ∈ keys → ∀ t : VmState, Contract.Clean t →
    (100 : Int) ≤ t.cu.toInt → ∃ t', sys SYS_SOL_GET_STACK_HEIGHT t = .cont t' ∧ HeightOk height t t'
  create : SYS_SOL_CREATE_PROGRAM_ADDRESS ∈ keys → ∀ t : VmState, Contract.Clean t →
    (pdaUnits.toNat : Int) ≤ t.cu.toInt → DescsOk cfg t →
    ∀ seeds pid, pdaRead cfg t 16 = some (seeds, pid) →
    (cr.sha256 (seeds ++ pid ++ pdaMarker)).size = 32 →
    (cr.onCurve (cr.sha256 (seeds ++ pid ++ pdaMarker)) = true →
      ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧
        SvRes cfg t t' pdaUnits.toNat (t.getReg 4) ByteArray.empty 1 ∧
        Contract.Within (Contract.writes cfg t (t.getReg 4) 0) t t') ∧
    (cr.onCurve (cr.sha256 (seeds ++ pid ++ pdaMarker)) = false →
      (∃ d off, locateWrite cfg t.mem (t.getReg 4) 32 = some (d, off) ∧
        (d.region t.mem).writable = true) →
      ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧
        SvRes cfg t t' pdaUnits.toNat (t.getReg 4) (cr.sha256 (seeds ++ pid ++ pdaMarker)) 0 ∧
        Contract.Within (Contract.writes cfg t (t.getReg 4) 32) t t')
  find : SYS_SOL_TRY_FIND_PROGRAM_ADDRESS ∈ keys → ∀ t : VmState, Contract.Clean t →
    DescsOk cfg t → ∀ seeds pid, pdaRead cfg t 15 = some (seeds, pid) →
    ∀ k h, pdaFind cr seeds pid 0 255 = some (k, h) → h.size = 32 →
    ((pdaUnits.toNat * (k + 1) : Nat) : Int) ≤ t.cu.toInt →
    (∃ d off, locateWrite cfg t.mem (t.getReg 4) 32 = some (d, off) ∧
      (d.region t.mem).writable = true) →
    (∃ d off, locateWrite cfg t.mem (t.getReg 5) 1 = some (d, off) ∧
      (d.region t.mem).writable = true) →
    pdaOutsApart cfg t.mem (t.getReg 4) (t.getReg 5) = true →
    ∃ t', sys SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t = .cont t' ∧
      FindRes cfg t t' (pdaUnits.toNat * (k + 1)) h (255 - k).toUInt8
  logPubkey : SYS_SOL_LOG_PUBKEY ∈ keys → ∀ t : VmState, Contract.Clean t →
    (100 : Int) ≤ t.cu.toInt →
    (∃ buf o, resolveReadSlice cfg t.mem (t.getReg 1) 32 = some (buf, o)) →
    ∃ t', sys SYS_SOL_LOG_PUBKEY t = .cont t' ∧ ChargeOk 100 t t'
  logData : SYS_SOL_LOG_DATA ∈ keys → ∀ t : VmState, Contract.Clean t →
    t.getReg 2 ≤ MAX_LOG_DATA_SLICES → DescsOk cfg t →
    ∀ D dOff, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 2 * 16) = some (D, dOff) →
    100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0 < 2 ^ 64 →
    ((100 + (100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0) : Nat) : Int) ≤
      t.cu.toInt →
    (∀ i, i < (t.getReg 2).toNat → descLen D dOff i ≠ 0 →
      ∃ buf o, resolveReadSlice cfg t.mem (descPtr D dOff i) (descLen D dOff i) = some (buf, o)) →
    ∃ t', sys SYS_SOL_LOG_DATA t = .cont t' ∧
      ChargeOk (100 + (100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0)) t t'

/-- The handler meets every rule the executor has (`allKeys`), serving the sysvar table `sv`. -/
abbrev SysOk (cfg : AgaveConfig) (sv : SysvarTable) (height : Nat) (cr : Crypto)
    (sys : SyscallHandler) : Prop :=
  SysOkOn allKeys cfg sv height cr sys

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

/-- Outside the located span, a callee within `writes` keeps every byte, in every region. -/
theorem within_frame {cfg : AgaveConfig} {t t' : VmState} {dst len : UInt64} {dr : Rgn} {dO : Nat}
    (hw : Contract.Within (Contract.writes cfg t dst len) t t')
    (hl : len ≠ 0 → locateWrite cfg t.mem dst len = some (dr.dst, dO)) (hdr : dr ≠ .rodata)
    {r : Rgn} (hr : r ≠ .rodata) (j : Nat)
    (hout : len = 0 ∨ ¬(r = dr ∧ dO ≤ j ∧ j < dO + len.toNat)) :
    (rgnData t'.mem r).get! j = (rgnData t.mem r).get! j := by
  have hfp : ∀ (fp : Contract.Footprint), (fp = Contract.image cfg t.mem dst len) →
      (match r with
        | .stack => fp.stack j
        | .heap => fp.heap j
        | .input => fp.input j
        | .rodata => False
        | .ext i => fp.ext i j) → False := by
    intro fp hfp hin
    subst hfp
    by_cases hz : len = 0
    · unfold Contract.image at hin
      rw [ite_eq_left hz] at hin
      cases r <;> exact hin
    · rw [Contract.image_eq (hl hz) hz] at hin
      rcases hout with hout | hout
      · exact hz hout
      · cases r <;> cases dr <;> simp only [Contract.place, Rgn.dst, Contract.span] at hin <;>
          first
            | exact hin.elim
            | exact hout ⟨rfl, hin⟩
            | (obtain ⟨rfl, h⟩ := hin; exact hout ⟨rfl, h⟩)
            | exact absurd rfl hdr
            | exact absurd rfl hr
  cases r
  · exact hw.stack j (fun h => hfp _ rfl h)
  · exact hw.input j (fun h => hfp _ rfl h)
  · exact hw.heap j (fun h => hfp _ rfl h)
  · exact absurd rfl hr
  · rename_i i
    exact hw.ext.bytes i j (fun h => hfp _ rfl h)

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

/-- `writeList` writes `f (j - dO)` at each `j` of its span and leaves every other cell. -/
theorem writeList_spec (cx : Ctx) {dr : Rgn} (hdr : dr ≠ .rodata) (dO : Nat) (f : Nat → E) :
    ∀ n σ, (writeList dr dO f n σ).regs = σ.regs ∧ (writeList dr dO f n σ).pc = σ.pc ∧
      (writeList dr dO f n σ).frames = σ.frames ∧ (writeList dr dO f n σ).used = σ.used ∧
      (∀ r, r ≠ dr → ∀ j, (writeList dr dO f n σ).cell cx r j = σ.cell cx r j) ∧
      (∀ j, ¬(dO ≤ j ∧ j < dO + n) → (writeList dr dO f n σ).cell cx dr j = σ.cell cx dr j) ∧
      (∀ j, dO ≤ j → j < dO + n → (writeList dr dO f n σ).cell cx dr j = mkBsel 0 (f (j - dO))) := by
  intro n
  induction n with
  | zero =>
    intro σ
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro σ
    obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := ih σ
    simp only [writeList]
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
        rw [ite_eq_left (by change dO + n ≤ dO + n ∧ dO + n < dO + n + 1; omega), Nat.sub_self,
          show dO + n - dO = n by omega]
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
region `dr` (`Within`; a flat region or a further input region), when the new symbolic state
changes no other cell and the span's bytes are its cells. -/
theorem Rel.afterWrite {cx : Ctx} {ρ : Env} {c0 : Int} {σ σ' : St} {s t' : VmState}
    (hR : Rel cx ρ c0 σ s) {dst len : UInt64} {dr : Rgn} {dO : Nat} (hdr : dr ≠ .rodata)
    (hwith : Contract.Within (Contract.writes cx.cfg (Contract.args s) dst len) (Contract.args s) t')
    (hloc : len ≠ 0 → locateWrite cx.cfg s.mem dst len = some (dr.dst, dO))
    (hregs : σ'.regs = σ.regs) (hframes : σ'.frames = σ.frames) (hpc : σ'.pc = σ.pc + 1)
    (hcu : t'.cu.toInt = c0 - σ'.used)
    (hother : ∀ r, r ≠ dr → ∀ j, σ'.cell cx r j = σ.cell cx r j)
    (hout : ∀ j, ¬(dO ≤ j ∧ j < dO + len.toNat) → σ'.cell cx dr j = σ.cell cx dr j)
    (hin : len ≠ 0 → ∀ j, dO ≤ j → j < dO + len.toNat →
      (rgnData t'.mem dr).get! j = ((σ'.cell cx dr j).eval ρ).toUInt8) :
    Rel cx ρ c0 σ' { Contract.args s with cu := t'.cu, mem := t'.mem } := by
  have hbytes : ∀ r, r ≠ .rodata → ∀ j, j < (cx.shape r).size →
      (rgnData t'.mem r).get! j = ((σ'.cell cx r j).eval ρ).toUInt8 := by
    intro r hr j hj
    by_cases hspan : len ≠ 0 ∧ r = dr ∧ dO ≤ j ∧ j < dO + len.toNat
    · obtain ⟨hz, rfl, h1, h2⟩ := hspan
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
      rw [within_frame hwith hloc hdr hr j hw, hcell]
      exact byte_agree hR (St.byte_rw cx σ r hr j) hj
  refine Rel.ofRegions ?_ hR.nregs (by rw [hregs]; exact hR.nsym)
    (by rw [hregs]; exact hR.regs) (by rw [hframes]; exact hR.nframes)
    (by rw [hframes]; exact hR.frames) hcu (fun r hr => ?_) ?_
    (by show t'.mem.extRegions.size = _; rw [hwith.ext.size]; exact hR.next)
    (fun i hi => ?_)
  · show s.pc + 1 = σ'.pc
    rw [hpc, hR.pc]
  · have hl := layout_rgn hwith.layout hr
    have hro : r ≠ .rodata := fun h => by rw [h] at hr; cases hr
    refine (hR.region hr).carry hl.1 hl.2.1 hl.2.2 (fun j hj => ?_)
    rw [rgnOf_data]
    exact hbytes r hro j hj
  · rw [hwith.rodata]
    exact hR.rodata
  · have hx := hR.ext i hi
    have hsz : (cx.shape (.ext i)).size = (cx.ext[i]!).size := by
      simp [Ctx.shape, hi, getElem!_pos cx.ext i hi, ExtShape.toShape]
    refine ⟨(hwith.ext.vaddr i).trans hx.vaddr, (hwith.ext.dsize i).trans hx.size,
      (hwith.ext.writable i).trans hx.writable, fun j hj => ?_⟩
    exact hbytes (.ext i) (fun h => Rgn.noConfusion h) j (hsz ▸ hj)

/-- `Rel.afterWrite` for a write that follows another in the same callee: the span is located in the
related state itself. The relation after a callee that writes at most the located span `[dO, dO + len)` of the
region `dr` (`Within`; a flat region or a further input region), when the new symbolic state
changes no other cell and the span's bytes are its cells. -/
theorem Rel.afterWrite' {cx : Ctx} {ρ : Env} {c0 : Int} {σ σ' : St} {s t' : VmState}
    (hR : Rel cx ρ c0 σ s) {dst len : UInt64} {dr : Rgn} {dO : Nat} (hdr : dr ≠ .rodata)
    (hwith : Contract.Within (Contract.writes cx.cfg s dst len) s t')
    (hloc : len ≠ 0 → locateWrite cx.cfg s.mem dst len = some (dr.dst, dO))
    (hregs : σ'.regs = σ.regs) (hframes : σ'.frames = σ.frames) (hpc : σ'.pc = σ.pc)
    (hcu : t'.cu.toInt = c0 - σ'.used)
    (hother : ∀ r, r ≠ dr → ∀ j, σ'.cell cx r j = σ.cell cx r j)
    (hout : ∀ j, ¬(dO ≤ j ∧ j < dO + len.toNat) → σ'.cell cx dr j = σ.cell cx dr j)
    (hin : len ≠ 0 → ∀ j, dO ≤ j → j < dO + len.toNat →
      (rgnData t'.mem dr).get! j = ((σ'.cell cx dr j).eval ρ).toUInt8) :
    Rel cx ρ c0 σ' { s with cu := t'.cu, mem := t'.mem } := by
  have hbytes : ∀ r, r ≠ .rodata → ∀ j, j < (cx.shape r).size →
      (rgnData t'.mem r).get! j = ((σ'.cell cx r j).eval ρ).toUInt8 := by
    intro r hr j hj
    by_cases hspan : len ≠ 0 ∧ r = dr ∧ dO ≤ j ∧ j < dO + len.toNat
    · obtain ⟨hz, rfl, h1, h2⟩ := hspan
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
      rw [within_frame hwith hloc hdr hr j hw, hcell]
      exact byte_agree hR (St.byte_rw cx σ r hr j) hj
  refine Rel.ofRegions ?_ hR.nregs (by rw [hregs]; exact hR.nsym)
    (by rw [hregs]; exact hR.regs) (by rw [hframes]; exact hR.nframes)
    (by rw [hframes]; exact hR.frames) hcu (fun r hr => ?_) ?_
    (by show t'.mem.extRegions.size = _; rw [hwith.ext.size]; exact hR.next)
    (fun i hi => ?_)
  · show s.pc = σ'.pc
    rw [hpc, hR.pc]
  · have hl := layout_rgn hwith.layout hr
    have hro : r ≠ .rodata := fun h => by rw [h] at hr; cases hr
    refine (hR.region hr).carry hl.1 hl.2.1 hl.2.2 (fun j hj => ?_)
    rw [rgnOf_data]
    exact hbytes r hro j hj
  · rw [hwith.rodata]
    exact hR.rodata
  · have hx := hR.ext i hi
    have hsz : (cx.shape (.ext i)).size = (cx.ext[i]!).size := by
      simp [Ctx.shape, hi, getElem!_pos cx.ext i hi, ExtShape.toShape]
    refine ⟨(hwith.ext.vaddr i).trans hx.vaddr, (hwith.ext.dsize i).trans hx.size,
      (hwith.ext.writable i).trans hx.writable, fun j hj => ?_⟩
    exact hbytes (.ext i) (fun h => Rgn.noConfusion h) j (hsz ▸ hj)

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
          exact (Rel.jump ((hT.pin hsr haddr).put hd e) (by simp [VmState.setReg, hR.pc])).guess gs.1 gs.2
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
        obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.write_used, St.put] using hb)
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
        exact (Rel.jump ((hT.write hr (σ.reg src) hfit).pin hd haddr) (by simp [hR.pc])).guess gs.1 gs.2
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
        obtain ⟨hpos, hT⟩ := hR.tick (by simpa [Out.st, St.write_used, St.put] using hb)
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
        exact (Rel.jump ((hT.write hr (.k (sext32To64 imm)) hfit).pin hd haddr) (by simp [hR.pc])).guess gs.1 gs.2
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
        ∃ rid off, locateWrite cx.cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
          (rid.region t.mem).writable = true) →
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
          have hmid := Rel.afterWrite (σ' := { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1, pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR (by decide) hwith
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
                      ∃ rid off, locateWrite cx.cfg (Contract.args s).mem
                        ((Contract.args s).getReg 1) ((Contract.args s).getReg 3) = some (rid, off) ∧
                        (rid.region (Contract.args s).mem).writable = true := by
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
                  have hmid := Rel.afterWrite (σ' := { σ3 with pc := σ.pc + 1 }) hR hdr hwith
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
                      rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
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
        ∃ rid off, locateWrite cx.cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧
          (rid.region t.mem).writable = true) →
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
        have hmid := Rel.afterWrite (σ' := { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1, pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR (by decide) hwith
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
          generalize setBytes dr dO (σ.reg 2) len.toNat { σ with used := σ.used + 1 + (memOpCuCost len).toNat, steps := σ.steps + 1 } = τ at e1 e2 e3 e4 e6 e7 e8 ⊢
          have hmid := Rel.afterWrite (σ' := { τ with pc := σ.pc + 1 })
            hR hdr hwith (fun _ => by rw [r1, r3]; exact hloc) e1 e3 rfl
            (by show t'.cu.toInt = _; rw [e4]; exact hcu' t' hcu)
            (fun r hr j => e6 r hr j) (fun j hj => by rw [r3] at hj; exact e7 j hj)
            (fun _ j h1 h2 => by
              rw [r3] at h2
              have hj' := hbytes (j - dO) (by omega)
              rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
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
      (∃ rid off, locateWrite cx.cfg t.mem (t.getReg 4) 4 = some (rid, off) ∧
        (rid.region t.mem).writable = true ∧ (rid = .stack ∨ rid = .heap) ∧ off % 4 = 0) →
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
                      have hrid : dr.dst = .stack ∨ dr.dst = .heap := by
                        rcases hsh with rfl | rfl <;> simp [Rgn.dst]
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
                        (dr := dr) (dO := dO) hR hdr hwith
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
                          rw [cell_write_same _ _ _ hdr,
                            ite_eq_right (by change ¬(dO ≤ j ∧ j < dO + 4); exact hj)]
                          rfl)
                        (fun _ j h1 h2 => by
                          rw [h4] at h2
                          have hj' := hbytes (j - dO) (by omega)
                          rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
                          show _ = ((St.cell cx (St.write _ dr dO .b4 _) dr j).eval ρ).toUInt8
                          rw [cell_write_same _ _ _ hdr,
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

theorem sysTyped_ok {cx : Ctx} {σ σ1 σ2 : St} {id : ByteArray} {size n : Nat} {cost : UInt64}
    (h : sysTyped cx σ σ1 id size n cost = .ok σ2) :
    ∃ out sh dr dO, σ.reg 1 = .k out ∧ cx.sysvar id = some sh ∧ sh.size = size ∧ size ≤ n ∧
      0 < n ∧ n < 2 ^ 64 ∧ out < 0x400000000 ∧ writeRegion cx out n.toUInt64 = some (dr, dO) ∧
      (dr = .stack ∨ dr = .heap) ∧ dO % 8 = 0 ∧
      σ2 = (writeList dr dO (fun j => if j < size then sh.byte j else .k 0) n
        { σ1 with used := σ1.used + cost.toNat }).put 0 (.k 0) := by
  unfold sysTyped at h
  split at h
  · rename_i out sh hr hsh
    split at h
    · rename_i hok
      split at h
      · rename_i dr dO hw
        split at h
        · rename_i hpl
          cases h
          exact ⟨out, sh, dr, dO, hr, hsh, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2, hw,
            hpl.1, hpl.2, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h
  · cases h

theorem sysGet_ok {cx : Ctx} {σ σ1 σ2 : St} (h : sysGet cx σ σ1 = .ok σ2) :
    ∃ idp out off len ir io idl sh, σ.reg 1 = .k idp ∧ σ.reg 2 = .k out ∧ σ.reg 3 = .k off ∧
      σ.reg 4 = .k len ∧ readRegion cx idp 32 = some (ir, io) ∧ knownBytes cx σ ir io 32 = .ok idl ∧
      cx.sysvar ⟨idl.toArray⟩ = some sh ∧ out < 0x400000000 ∧ off.toNat + len.toNat < 2 ^ 64 ∧
      ((len = 0 ∧ σ2 = ({ σ1 with used := σ1.used + (100 + memOpCuCost len).toNat } : St).put 0
          (.k (if sh.size < off.toNat then 1 else 0))) ∨
       (len ≠ 0 ∧ ∃ dr dO, writeRegion cx out len = some (dr, dO) ∧
         ((sh.size < off.toNat + len.toNat ∧
            σ2 = ({ σ1 with used := σ1.used + (100 + memOpCuCost len).toNat } : St).put 0 (.k 1)) ∨
          (¬sh.size < off.toNat + len.toNat ∧
            σ2 = (writeList dr dO (fun j => sh.byte (off.toNat + j)) len.toNat
              { σ1 with used := σ1.used + (100 + memOpCuCost len).toNat }).put 0 (.k 0))))) := by
  unfold sysGet at h
  split at h
  · rename_i idp out off len h1 h2 h3 h4
    split at h
    · cases h
    · rename_i ir io hrd
      split at h
      · cases h
      · rename_i idl hk
        split at h
        · cases h
        · rename_i sh hsh
          split at h
          · rename_i hok
            refine ⟨idp, out, off, len, ir, io, idl, sh, h1, h2, h3, h4, hrd, hk, hsh, hok.1, hok.2, ?_⟩
            split at h
            · rename_i hz
              cases h
              exact Or.inl ⟨hz, rfl⟩
            · rename_i hz
              split at h
              · cases h
              · rename_i dr dO hw
                split at h
                · rename_i hlt
                  cases h
                  exact Or.inr ⟨hz, dr, dO, hw, Or.inl ⟨hlt, rfl⟩⟩
                · rename_i hlt
                  cases h
                  exact Or.inr ⟨hz, dr, dO, hw, Or.inr ⟨hlt, rfl⟩⟩
          · cases h
  · cases h

theorem svBytes_ext {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  have h1 : a.data.size = a.size := rfl
  have h2 : b.data.size = b.size := rfl
  by_cases hi : i < a.size
  · have e := h i hi
    rw [Contract.get!_eq, Contract.get!_eq, Array.getElem?_eq_getElem (by omega),
      Array.getElem?_eq_getElem (by omega)] at e
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    exact congrArg some e
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem svExtract_get! {b : ByteArray} {a n i : Nat} (h : a + n ≤ b.size) (hi : i < n) :
    (b.extract a (a + n)).get! i = b.get! (a + i) := by
  have bs : b.data.size = b.size := rfl
  rw [Contract.get!_eq, Contract.get!_eq, ByteArray.data_extract, Array.getElem?_extract,
    ite_eq_left (by omega)]

theorem svExtract_size {b : ByteArray} {a n : Nat} (h : a + n ≤ b.size) :
    (b.extract a (a + n)).size = n := by
  rw [ByteArray.size_extract]; omega


/-- The typed sysvar rule (`sol_get_clock_sysvar`, `sol_get_rent_sysvar`): the handler continues
into a state related to the rule's result when the context's sysvar is the table's (`SvRel`).
`hsysk` is what `SysOkOn` asks of the handler on the key. -/
theorem sysTyped_sound (hR : Rel cx ρ c0 σ s) {sv : SysvarTable} (hsv : SvRel cx ρ sv)
    {key : UInt32} {id : ByteArray} {size n : Nat} {cost : UInt64} {σ2 : St}
    (hs : sysTyped cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } id size n cost = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → (cost.toNat : Int) ≤ t.cu.toInt →
      t.getReg 1 < 0x400000000 →
      (∃ d off, locateWrite cx.cfg t.mem (t.getReg 1) n.toUInt64 = some (d, off) ∧
        (d.region t.mem).writable = true ∧ (d = .stack ∨ d = .heap) ∧ off % 8 = 0) →
      ∀ b, sv.find id = some b → b.size = size →
      ∃ t', sys key t = .cont t' ∧
        SvRes cx.cfg t t' cost.toNat (t.getReg 1) (b ++ zeroBytes (n - size)) 0 ∧
        Contract.Within (Contract.writes cx.cfg t (t.getReg 1) n.toUInt64) t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys key (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  obtain ⟨out, sh, dr, dO, hout, hsh, hsz, hle, hn0, hn64, hlt, hwr, hpl, hal, rfl⟩ := sysTyped_ok hs
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  rw [hout] at r1
  simp only [E.eval] at r1
  have hntn : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' hn64
  obtain ⟨hdr, hloc, hwrt, hfit⟩ := locate_dispatch hR hwr
  obtain ⟨d, hfind, hdsz, hdb⟩ := hsv.get hsh
  obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := writeList_spec cx hdr dO
    (fun j => if j < size then sh.byte j else .k 0) n
    { σ with used := σ.used + 1 + cost.toNat, steps := σ.steps + 1 }
  have hb' : σ.used + 1 + cost.toNat ≤ c0 := by
    have := hb
    simp only [St.put] at this
    rw [e4] at this
    exact this
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : (cost.toNat : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  have hdst : dr.dst = .stack ∨ dr.dst = .heap := by
    rcases hpl with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨t', hcall, ⟨heq, hcu, hbytes⟩, hwith⟩ := hsysk _ (Contract.args_cu hpos) hcost
    (by rw [r1]; exact hlt) ⟨_, _, by rw [r1]; exact hloc, hwrt, hdst, hal⟩ d hfind (by omega)
  refine ⟨hpos, t', hcall, ?_⟩
  have hbsz : (d ++ zeroBytes (n - size)).size = n := by
    rw [ByteArray.size_append, zeroBytes_size]; omega
  obtain ⟨rid, off, hloc', hby⟩ := hbytes (by rw [hbsz]; omega)
  rw [r1, hbsz, show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
  cases hloc'
  rw [r1] at hwith
  generalize writeList dr dO (fun j => if j < size then sh.byte j else .k 0) n
    { σ with used := σ.used + 1 + cost.toNat, steps := σ.steps + 1 } = τ at e1 e2 e3 e4 e6 e7 e8 ⊢
  have hmid := Rel.afterWrite (σ' := { τ with pc := σ.pc + 1 }) hR hdr hwith (fun _ => hloc) e1 e3 rfl
    (by
      show t'.cu.toInt = _
      rw [e4, hcu]
      show (s.cu - 1).toInt - _ = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega)
    (fun r hr j => e6 r hr j) (fun j hj => by rw [hntn] at hj; exact e7 j hj)
    (fun _ j h1 h2 => by
      rw [hntn] at h2
      have hj' := hby (j - dO) (by rw [hbsz]; omega)
      rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
      show _ = ((τ.cell cx dr j).eval ρ).toUInt8
      rw [hj', e8 j h1 h2, mkBsel0_byte, append_get!, hdsz, hsz]
      by_cases hj : j - dO < size
      · rw [if_pos hj, if_pos hj]
        exact hdb _ (by omega)
      · rw [if_neg hj, if_neg hj, zeroBytes_get!]
        rfl)
  rw [heq]
  exact hmid.put (d := 0) (by decide) (.k 0)

/-- The `sol_get_sysvar` rule: the handler continues into a state related to the rule's result
when the context's sysvar is the table's (`SvRel`). `hsysk` is what `SysOkOn` asks of the handler
on the key. -/
theorem sysGet_sound (hR : Rel cx ρ c0 σ s) {sv : SysvarTable} (hsv : SvRel cx ρ sv) {σ2 : St}
    (hs : sysGet cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t →
      ((100 + memOpCuCost (t.getReg 4)).toNat : Int) ≤ t.cu.toInt → t.getReg 2 < 0x400000000 →
      (t.getReg 4 ≠ 0 → ∃ d off, locateWrite cx.cfg t.mem (t.getReg 2) (t.getReg 4) = some (d, off) ∧
        (d.region t.mem).writable = true) →
      ∀ buf o, resolveReadSlice cx.cfg t.mem (t.getReg 1) 32 = some (buf, o) →
      (t.getReg 3).toNat + (t.getReg 4).toNat < 2 ^ 64 →
      ∀ b, sv.find (buf.extract o (o + 32)) = some b →
      ∃ t', sys SYS_SOL_GET_SYSVAR t = .cont t' ∧
        (b.size < (t.getReg 3).toNat + (t.getReg 4).toNat →
          SvRes cx.cfg t t' (100 + memOpCuCost (t.getReg 4)).toNat (t.getReg 2) ByteArray.empty 1 ∧
          Contract.Within (Contract.writes cx.cfg t (t.getReg 2) 0) t t') ∧
        (¬b.size < (t.getReg 3).toNat + (t.getReg 4).toNat →
          SvRes cx.cfg t t' (100 + memOpCuCost (t.getReg 4)).toNat (t.getReg 2)
            (b.extract (t.getReg 3).toNat ((t.getReg 3).toNat + (t.getReg 4).toNat)) 0 ∧
          Contract.Within (Contract.writes cx.cfg t (t.getReg 2) (t.getReg 4)) t t')) :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_GET_SYSVAR (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  obtain ⟨idp, out, off, len, ir, io, idl, sh, h1, h2, h3, h4, hrd, hk, hsh, hlt, hov, hcase⟩ :=
    sysGet_ok hs
  have r1 : (Contract.args s).getReg 1 = (σ.reg 1).eval ρ := hR.reg (by decide)
  have r2 : (Contract.args s).getReg 2 = (σ.reg 2).eval ρ := hR.reg (by decide)
  have r3 : (Contract.args s).getReg 3 = (σ.reg 3).eval ρ := hR.reg (by decide)
  have r4 : (Contract.args s).getReg 4 = (σ.reg 4).eval ρ := hR.reg (by decide)
  rw [h1] at r1
  rw [h2] at r2
  rw [h3] at r3
  rw [h4] at r4
  simp only [E.eval] at r1 r2 r3 r4
  have hb' : σ.used + 1 + (100 + memOpCuCost len).toNat ≤ c0 := by
    rcases hcase with ⟨-, rfl⟩ | ⟨-, dr, dO, hw, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · simpa [St.put] using hb
    · simpa [St.put] using hb
    · have := hb
      simp only [St.put] at this
      rw [(writeList_spec cx (locate_dispatch hR hw).1 dO _ len.toNat _).2.2.2.1] at this
      exact this
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : ((100 + memOpCuCost ((Contract.args s).getReg 4)).toNat : Int) ≤
      (Contract.args s).cu.toInt := by
    rw [r4]
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  have hcu' : ∀ t' : VmState, t'.cu.toInt = (Contract.args s).cu.toInt -
      ((100 + memOpCuCost ((Contract.args s).getReg 4)).toNat : Nat) →
      t'.cu.toInt = c0 - (σ.used + 1 + (100 + memOpCuCost len).toNat : Nat) := by
    intro t' h
    rw [h, r4]
    show (s.cu - 1).toInt - _ = _
    rw [cu_pred hpos, hR.cu]
    push_cast
    omega
  -- the id the path names is the id the handler reads
  obtain ⟨hres, hfitI⟩ := resolve_dispatch hR hrd (by decide)
  have hfitI' : io + 32 ≤ (cx.shape ir).size := hfitI
  obtain ⟨hlen, hkb⟩ := knownBytes_spec cx σ ir io 32 idl hk
  have hbufsz : io + 32 ≤ (rgnData s.mem ir).size := Contract.resolve_fit (by decide) hres
  have hid : (rgnData s.mem ir).extract io (io + 32) = ⟨idl.toArray⟩ := by
    refine svBytes_ext (by rw [svExtract_size hbufsz]; simp [ByteArray.size, hlen]) fun i hi => ?_
    rw [svExtract_size hbufsz] at hi
    rw [svExtract_get! hbufsz hi]
    obtain ⟨v, hv, hvi⟩ := hkb i hi
    rw [byte_agree hR hv (by omega), Contract.get!_eq]
    show v.toUInt8 = (idl.toArray)[i]?.getD 0
    rw [List.getElem?_toArray, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hvi]
    exact getElem!_pos idl i (by omega)
  obtain ⟨d, hfind, hdsz, hdb⟩ := hsv.get hsh
  -- the handler's precondition on the destination
  have hdstpre : (Contract.args s).getReg 4 ≠ 0 → ∃ d off,
      locateWrite cx.cfg (Contract.args s).mem ((Contract.args s).getReg 2)
        ((Contract.args s).getReg 4) = some (d, off) ∧ (d.region (Contract.args s).mem).writable = true := by
    intro hz
    rw [r4] at hz
    rcases hcase with ⟨hz', -⟩ | ⟨-, dr, dO, hw, -⟩
    · exact absurd hz' hz
    · obtain ⟨-, hloc, hwrt, -⟩ := locate_dispatch hR hw
      exact ⟨_, _, by rw [r2, r4]; exact hloc, hwrt⟩
  obtain ⟨t', hcall, hshort, hlong⟩ := hsysk _ (Contract.args_cu hpos) hcost (by rw [r2]; exact hlt)
    hdstpre _ _ (by rw [r1]; exact hres) (by rw [r3, r4]; exact hov) d (by rw [hid]; exact hfind)
  refine ⟨hpos, t', hcall, ?_⟩
  rw [r2, r3, r4] at hshort hlong
  rcases hcase with ⟨hz, rfl⟩ | ⟨hz, dr, dO, hw, ⟨hshortc, rfl⟩ | ⟨hlongc, rfl⟩⟩
  · -- nothing written: `r0` says whether the offset is past the end
    have hz0 : len.toNat = 0 := by simp [hz]
    by_cases hp : sh.size < off.toNat
    · obtain ⟨⟨heq, hcu, -⟩, hwith⟩ := hshort (by rw [hdsz, hz0]; simpa using hp)
      have hmid := Rel.afterWrite (σ' := { ({ σ with used := σ.used + 1 + (100 + memOpCuCost len).toNat, steps := σ.steps + 1 } : St) with pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR
        (by decide) hwith (fun hn => absurd rfl hn) rfl rfl rfl (hcu' t' (by rw [r4]; exact hcu))
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd rfl hn)
      rw [heq, show (if sh.size < off.toNat then (1 : UInt64) else 0) = 1 from if_pos hp]
      exact hmid.put (d := 0) (by decide) (.k 1)
    · obtain ⟨⟨heq, hcu, -⟩, hwith⟩ := hlong (by rw [hdsz, hz0]; simpa using hp)
      have hmid := Rel.afterWrite (σ' := { ({ σ with used := σ.used + 1 + (100 + memOpCuCost len).toNat, steps := σ.steps + 1 } : St) with pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR
        (by decide) hwith (fun hn => absurd hz hn) rfl rfl rfl (hcu' t' (by rw [r4]; exact hcu))
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd hz hn)
      rw [heq, show (if sh.size < off.toNat then (1 : UInt64) else 0) = 0 from if_neg hp]
      exact hmid.put (d := 0) (by decide) (.k 0)
  · -- past the end: `r0 = 1`, nothing written
    obtain ⟨⟨heq, hcu, -⟩, hwith⟩ := hshort (by rw [hdsz]; exact hshortc)
    have hmid := Rel.afterWrite (σ' := { ({ σ with used := σ.used + 1 + (100 + memOpCuCost len).toNat, steps := σ.steps + 1 } : St) with pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR
      (by decide) hwith (fun hn => absurd rfl hn) rfl rfl rfl (hcu' t' (by rw [r4]; exact hcu))
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd rfl hn)
    rw [heq]
    exact hmid.put (d := 0) (by decide) (.k 1)
  · -- the bytes: `r0 = 0`
    obtain ⟨hdr, hloc, hwrt, hfit⟩ := locate_dispatch hR hw
    obtain ⟨⟨heq, hcu, hbytes⟩, hwith⟩ := hlong (by rw [hdsz]; exact hlongc)
    have hrange : off.toNat + len.toNat ≤ d.size := by rw [hdsz]; omega
    have hbsz : (d.extract off.toNat (off.toNat + len.toNat)).size = len.toNat :=
      svExtract_size hrange
    have hlen0 : len.toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
    obtain ⟨rid, o', hloc', hby⟩ := hbytes (by rw [hbsz]; exact hlen0)
    have hlenT : len.toNat.toUInt64 = len := UInt64.ofNat_toNat
    rw [hbsz, hlenT, show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
    cases hloc'
    obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := writeList_spec cx hdr dO
      (fun j => sh.byte (off.toNat + j)) len.toNat ({ σ with used := σ.used + 1 + (100 + memOpCuCost len).toNat, steps := σ.steps + 1 } : St)
    generalize writeList dr dO (fun j => sh.byte (off.toNat + j)) len.toNat ({ σ with used := σ.used + 1 + (100 + memOpCuCost len).toNat, steps := σ.steps + 1 } : St) = τ
      at e1 e2 e3 e4 e6 e7 e8 ⊢
    have hmid := Rel.afterWrite (σ' := { τ with pc := σ.pc + 1 }) hR hdr hwith (fun _ => hloc) e1 e3 rfl
      (by show t'.cu.toInt = _; rw [e4]; exact hcu' t' (by rw [r4]; exact hcu))
      (fun r hr j => e6 r hr j) (fun j hj => e7 j hj)
      (fun _ j hj1 hj2 => by
        have hj' := hby (j - dO) (by rw [hbsz]; omega)
        rw [region_dst _ hdr, show dO + (j - dO) = j by omega, svExtract_get! hrange (by omega)] at hj'
        show _ = ((τ.cell cx dr j).eval ρ).toUInt8
        rw [hj', e8 j hj1 hj2, mkBsel0_byte]
        exact hdb _ (by omega))
    rw [heq]
    exact hmid.put (d := 0) (by decide) (.k 0)


/-- The stack height rule: the handler continues into a state related to the rule's result.
`hsysk` is what `SysOkOn` asks of the handler on the key. -/
theorem sysHeight_sound (hR : Rel cx ρ c0 σ s)
    (hb : (sysHeight cx { σ with used := σ.used + 1, steps := σ.steps + 1 }).used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → (100 : Int) ≤ t.cu.toInt →
      ∃ t', sys SYS_SOL_GET_STACK_HEIGHT t = .cont t' ∧ HeightOk cx.height t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_GET_STACK_HEIGHT (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { sysHeight cx { σ with used := σ.used + 1, steps := σ.steps + 1 } with
        pc := σ.pc + 1 } t' := by
  have hb' : σ.used + 1 + 100 ≤ c0 := by simpa [sysHeight, St.put] using hb
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : (100 : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  obtain ⟨t', hcall, heq, hcu⟩ := hsysk _ (Contract.args_cu hpos) hcost
  refine ⟨hpos, t', hcall, ?_⟩
  have hmid : Rel cx ρ c0
      { σ with used := σ.used + 1 + 100, steps := σ.steps + 1, pc := σ.pc + 1 }
      { Contract.args s with cu := t'.cu } := by
    refine Rel.ofRegions ?_ hR.nregs hR.nsym hR.regs hR.nframes hR.frames ?_
      (fun r hr => hR.region hr) hR.rodata hR.next (fun i hi => hR.ext i hi)
    · show s.pc + 1 = σ.pc + 1
      rw [hR.pc]
    · show t'.cu.toInt = _
      rw [hcu]
      show (s.cu - 1).toInt - 100 = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega
  rw [heq]
  exact hmid.put (d := 0) (by decide) (.k cx.height.toUInt64)

/-! ## Derivations -/

/-- `B` holds the low bytes of `l`'s values under `ρ`. -/
def BytesOf (ρ : Env) (l : List E) (B : ByteArray) : Prop :=
  B.size = l.length ∧ ∀ i, i < l.length → B.get! i = ((l.getD i (.k 0)).eval ρ).toUInt8

theorem BytesOf.append {ρ : Env} {l1 l2 : List E} {B1 B2 : ByteArray} (h1 : BytesOf ρ l1 B1)
    (h2 : BytesOf ρ l2 B2) : BytesOf ρ (l1 ++ l2) (B1 ++ B2) := by
  refine ⟨by rw [ByteArray.size_append, h1.1, h2.1, List.length_append], fun i hi => ?_⟩
  rw [append_get!, h1.1]
  rw [List.length_append] at hi
  by_cases h : i < l1.length
  · rw [if_pos h, h1.2 i h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [if_neg h, h2.2 (i - l1.length) (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]

theorem BytesOf.eq {ρ : Env} {l : List E} {A B : ByteArray} (hA : BytesOf ρ l A)
    (hB : BytesOf ρ l B) : A = B :=
  svBytes_ext (by rw [hA.1, hB.1]) fun i hi => by
    rw [hA.1] at hi
    rw [hA.2 i hi, hB.2 i hi]

theorem BytesOf.nil (ρ : Env) : BytesOf ρ [] ByteArray.empty :=
  ⟨rfl, fun _ hi => absurd hi (by simp)⟩

theorem bytesOf_msg (ρ : Env) (c : Call) : BytesOf ρ c.msg (c.msgBytes ρ) := by
  refine ⟨by simp [Call.msgBytes, ByteArray.size], fun i hi => ?_⟩
  rw [Contract.get!_eq]
  simp [Call.msgBytes, List.getD_eq_getElem?_getD, hi]

theorem bytesOf_marker (ρ : Env) : BytesOf ρ markerE pdaMarker := by
  refine ⟨by simp only [markerE, List.length_map, Array.length_toList]; rfl, fun i _ => ?_⟩
  simp only [markerE, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  rw [Contract.get!_eq]
  cases pdaMarker.data[i]? <;> simp [E.eval]

theorem bytesOf_bump (ρ : Env) (i : Nat) :
    BytesOf ρ [.k (255 - i).toUInt64] (ByteArray.mk #[(255 - i).toUInt8]) := by
  refine ⟨rfl, fun j hj => ?_⟩
  have : j = 0 := by simp at hj; omega
  subst this
  rw [Contract.get!_eq]
  simp only [E.eval, List.getD_cons_zero]
  apply UInt8.toNat_inj.mp
  simp

theorem digest_size (ρ : Env) (c : Call) : (c.digest ρ).size = 32 := by
  simp [Call.digest, ByteArray.size]

theorem digest_get! (ρ : Env) (c : Call) {j : Nat} (hj : j < 32) :
    (c.digest ρ).get! j = ((c.digestByte j).eval ρ).toUInt8 := by
  rw [Contract.get!_eq]
  simp [Call.digest, hj]

theorem bump_msg_bytes {ρ : Env} {seeds pid : List E} {SB PB : ByteArray} (hS : BytesOf ρ seeds SB)
    (hP : BytesOf ρ pid PB) (b i : Nat) :
    (pdaCall seeds pid b i).msgBytes ρ = pdaBumpMsg SB PB i :=
  (bytesOf_msg ρ _).eq ((((hS.append (bytesOf_bump ρ i)).append hP)).append (bytesOf_marker ρ))

theorem create_msg_bytes {ρ : Env} {seeds pid : List E} {SB PB : ByteArray} (hS : BytesOf ρ seeds SB)
    (hP : BytesOf ρ pid PB) (b : Nat) :
    (⟨pdaMsg seeds pid none, b⟩ : Call).msgBytes ρ = SB ++ PB ++ pdaMarker := by
  refine (bytesOf_msg ρ _).eq ?_
  show BytesOf ρ (seeds ++ [] ++ pid ++ markerE) _
  rw [List.append_nil]
  exact (hS.append hP).append (bytesOf_marker ρ)

theorem readGuest_zero (cfg : AgaveConfig) (m : GuestMem) (a : UInt64) :
    readGuestSlice cfg m a 0 = some ByteArray.empty := by
  unfold readGuestSlice resolveReadSlice
  simp

/-- A slice `readRegion` locates and whose cells `symBytes` gives is the slice `readGuestSlice`
reads, holding those cells' bytes. -/
theorem readGuest_of {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a len : UInt64} {r : Rgn} {o : Nat} {l : List E}
    (hrd : readRegion cx a len = some (r, o)) (hl : symBytes cx σ r o len.toNat = .ok l)
    (hz : len ≠ 0) : ∃ B, readGuestSlice cx.cfg s.mem a len = some B ∧ BytesOf ρ l B := by
  obtain ⟨hres, hfit⟩ := resolve_dispatch hR hrd hz
  obtain ⟨hlen, hb⟩ := symBytes_spec cx σ r o len.toNat l hl
  have hbuf := Contract.resolve_fit hz hres
  refine ⟨(rgnData s.mem r).extract o (o + len.toNat), ?_, ?_, ?_⟩
  · unfold readGuestSlice
    rw [hres]
    simp [hz]
  · rw [svExtract_size hbuf, hlen]
  · intro i hi
    rw [hlen] at hi
    rw [svExtract_get! hbuf hi, byte_agree hR (hb i hi) (by omega)]

theorem Rel.book {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState} (h : Rel cx ρ c0 σ s)
    (a b : List UInt64) (n : Nat) :
    Rel cx ρ c0 { σ with guesses := a, guessed := b, nvar := n } s :=
  ⟨h.pc, h.nregs, h.nsym, h.regs, h.nframes, h.frames, h.cu, h.stack, h.heap, h.input, h.rodata,
    h.next, h.ext⟩

theorem jcc_eq {ρ : Env} {a : E} {v : UInt64} (h : (Cond.jcc false .eq a (.k v) true).holds ρ) :
    a.eval ρ = v := by
  simpa [Cond.holds, evalJcc, evalJcc64, E.eval] using h

/-- The seeds the executor reads are the seeds `pdaSeedBytes` reads, when the conditions on the
descriptor words it took hold. -/
theorem pdaSeeds_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ0 : St} {s : VmState}
    {oracle : Option Env} (hR0 : Rel cx ρ c0 σ0 s) {r : Rgn} {o : Nat} :
    ∀ k i σ acc cs σ' seeds cs', pdaSeeds cx oracle r o k i σ acc cs = .ok (σ', seeds, cs') →
      (∃ a b, σ = { σ0 with guesses := a, guessed := b }) →
      (∀ x ∈ cs', x.holds ρ) → o + 16 * (i + k) ≤ (cx.shape r).size →
      ∀ A, BytesOf ρ acc A →
      (∃ a b, σ' = { σ0 with guesses := a, guessed := b }) ∧ (∃ more, cs' = cs ++ more) ∧
      ∃ B, pdaSeedBytes cx.cfg s.mem (rgnData s.mem r) o k i A = some B ∧ BytesOf ρ seeds B := by
  intro k
  induction k with
  | zero =>
    intro i σ acc cs σ' seeds cs' h hσ _ _ A hA
    simp only [pdaSeeds, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hσ, ⟨[], by simp⟩, A, rfl, hA⟩
  | succ k ih =>
    intro i σ acc cs σ' seeds cs' h hσ hc hfit A hA
    obtain ⟨ga, gb, rfl⟩ := hσ
    have hR := hR0.guess ga gb
    simp only [pdaSeeds, bind, Except.bind] at h
    split at h
    · cases h
    rename_i pe hpe
    split at h
    · cases h
    rename_i le hle
    split at h
    · cases h
    rename_i q1 hq1
    obtain ⟨p, gs1, c1⟩ := q1
    dsimp only at h
    split at h
    · cases h
    rename_i q2 hq2
    obtain ⟨l, gs2, c2⟩ := q2
    dsimp only at h
    split at h
    · cases h
    rename_i hl32
    split at h
    · cases h
    rename_i bytes hbytes
    have hR' := hR0.guess gs2.1 gs2.2
    have hBi : ∃ Bi, readGuestSlice cx.cfg s.mem p l = some Bi ∧ BytesOf ρ bytes Bi := by
      unfold seedBytes at hbytes
      by_cases hl0 : l = 0
      · subst hl0
        simp only [ite_true, Except.ok.injEq] at hbytes
        subst hbytes
        exact ⟨_, readGuest_zero _ _ _, BytesOf.nil ρ⟩
      · simp only [hl0, ite_false] at hbytes
        split at hbytes
        · cases hbytes
        rename_i sr so hrd
        exact readGuest_of hR' hrd hbytes hl0
    obtain ⟨Bi, hrg, hBi⟩ := hBi
    obtain ⟨hσ', ⟨more, hmore⟩, B, hB, hBB⟩ := ih (i + 1) _ _ _ σ' seeds cs' h
      ⟨gs2.1, gs2.2, rfl⟩ hc (by omega) (A ++ Bi) (hA.append hBi)
    have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx => hc x (by rw [hmore]; simp [hx])
    have hc2 : ∀ x ∈ c2, x.holds ρ := fun x hx => hc x (by rw [hmore]; simp [hx])
    have hp := addrOf_sound hq1 hc1
    have hl := addrOf_sound hq2 hc2
    rw [load_eval hR hpe (by rw [show (MemWidth.b8.bytes).toNat = 8 from rfl]; omega)] at hp
    rw [load_eval (hR0.guess gs1.1 gs1.2) hle (by rw [show (MemWidth.b8.bytes).toNat = 8 from rfl]; omega)] at hl
    refine ⟨hσ', ⟨c1 ++ c2 ++ more, by rw [hmore]; simp⟩, B, ?_, hBB⟩
    simp only [pdaSeedBytes]
    have e1 : Sbpf.readU64LE (rgnData s.mem r) (o + i * 16) = p := by
      rw [← hp, Nat.mul_comm i 16]; rfl
    have e2 : Sbpf.readU64LE (rgnData s.mem r) (o + i * 16 + 8) = l := by
      rw [← hl, Nat.mul_comm i 16]; rfl
    rw [e1, e2, hrg]
    simp only [gt_iff_lt, hl32, ite_false]
    exact hB

theorem u16_toNat {n : UInt64} (hn : n ≤ 16) : (n * 16).toNat = 16 * n.toNat := by
  have : n.toNat ≤ 16 := by simpa [UInt64.le_iff_toNat_le] using hn
  rw [UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A symbolic slice in a region whose host address the context knows (`fixedHost`) has that host
offset in the machine (`fixedHostOffset`). -/
theorem fixed_dispatch {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {a len : UInt64} {r : Rgn} {o x : Nat}
    (h : readRegion cx a len = some (r, o)) (hx : fixedHost a r o = some x) :
    fixedHostOffset cx.cfg s.mem a len = some x := by
  have hs := sliceOffset_shape hR.stack.vaddr hR.stack.size cx.cfg
  have hi := hR.input.offsetOf
  have hh := hR.heap.offsetOf
  have hro := hR.rodata.offsetOf
  unfold readRegion at h
  unfold fixedHostOffset
  simp only [hs, hi, hh, hro]
  cases h1 : cx.stack.sliceOffset cx.cfg a len with
  | some o' => rw [h1] at h; cases h; exact hx
  | none =>
    rw [h1] at h
    cases h2 : cx.input.offsetOf a len with
    | some o' => rw [h2] at h; cases h; cases hx
    | none =>
      rw [h2] at h
      cases h3 : cx.heap.offsetOf a len with
      | some o' => rw [h3] at h; cases h; exact hx
      | none =>
        rw [h3] at h
        cases h4 : cx.rodata.offsetOf a len with
        | some o' => rw [h4] at h; cases h; exact hx
        | none =>
          rw [h4] at h
          unfold extLoad at h
          cases hf : cx.extFind a len with
          | none => rw [hf] at h; cases h
          | some p => rw [hf] at h; cases h; cases hx

/-- A descriptor array the executor places (`descArray`) resolves as `resolveReadSlice` does, fits
its region, and has a host offset that is a multiple of 8. -/
theorem descArray_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) {sp n : UInt64} {r : Rgn} {o : Nat} (hz : n * 16 ≠ 0)
    (h : descArray cx sp n = .ok (r, o)) :
    resolveReadSlice cx.cfg s.mem sp (n * 16) = some (rgnData s.mem r, o) ∧
      o + (n * 16).toNat ≤ (cx.shape r).size ∧
      ∃ off, fixedHostOffset cx.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0 := by
  unfold descArray at h
  split at h
  · rename_i r' o' hrd
    split at h
    · rename_i x hx
      split at h
      · rename_i hal
        cases h
        obtain ⟨hres, hfit⟩ := resolve_dispatch hR hrd hz
        exact ⟨hres, hfit, x, fixed_dispatch hR hrd hx, hal⟩
      · cases h
    · cases h
  · cases h

theorem n16_ne {n : UInt64} (hn : n ≤ 16) (hn0 : n ≠ 0) : n * 16 ≠ 0 := fun h0 => hn0 (by
  have := congrArg UInt64.toNat h0
  rw [u16_toNat hn] at this
  apply UInt64.toNat_inj.mp
  simp only [UInt64.reduceToNat] at this ⊢
  omega)

theorem pdaDescs_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState} {oracle : Option Env}
    (hR : Rel cx ρ c0 σ s) {sp n : UInt64} (hn : n ≤ 16) {σs : St} {seeds : List E}
    {cs : List Cond} (h : pdaDescs cx oracle σ sp n = .ok (σs, seeds, cs))
    (hc : ∀ x ∈ cs, x.holds ρ) :
    (∃ a b, σs = { σ with guesses := a, guessed := b }) ∧
    (n ≠ 0 → ∃ off, fixedHostOffset cx.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) ∧
    ∃ descs dOff SB, resolveReadSlice cx.cfg s.mem sp (n * 16) = some (descs, dOff) ∧
      pdaSeedBytes cx.cfg s.mem descs dOff n.toNat 0 ByteArray.empty = some SB ∧
      BytesOf ρ seeds SB := by
  unfold pdaDescs at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨σ.guesses, σ.guessed, rfl⟩, fun h => absurd rfl h, ByteArray.empty, 0,
      ByteArray.empty, ?_, rfl, BytesOf.nil ρ⟩
    unfold resolveReadSlice
    simp
  · rw [if_neg hn0] at h
    cases hd : descArray cx sp n with
    | error _ => simp [hd, bind, Except.bind] at h
    | ok q =>
    obtain ⟨r, o⟩ := q
    simp only [hd, bind, Except.bind] at h
    obtain ⟨hres, hfit, hal⟩ := descArray_sound hR (n16_ne hn hn0) hd
    rw [u16_toNat hn] at hfit
    obtain ⟨hσ', -, SB, hSB, hB⟩ := pdaSeeds_sound hR n.toNat 0 σ [] [] σs seeds cs h
      ⟨σ.guesses, σ.guessed, rfl⟩ hc (by omega) ByteArray.empty (BytesOf.nil ρ)
    exact ⟨hσ', fun _ => hal, _, _, SB, hres, hSB, hB⟩

theorem pdaFront_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    {oracle : Option Env} (hR : Rel cx ρ c0 σ s) {m : UInt64} (hm : m ≤ 16) {σs : St}
    {seeds pid : List E} {cs : List Cond} (h : pdaFront cx oracle σ m = .ok (σs, seeds, pid, cs))
    (hc : ∀ x ∈ cs, x.holds ρ) :
    (∃ a b, σs = { σ with guesses := a, guessed := b }) ∧ DescsOk cx.cfg s ∧
    ∃ SB PB, pdaRead cx.cfg s m = some (SB, PB) ∧ BytesOf ρ seeds SB ∧ BytesOf ρ pid PB := by
  unfold pdaFront at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i sp h1
    split at h
    · rename_i n h2
      split at h
      · rename_i pp h3
        split at h
        · cases h
        rename_i hmn
        split at h
        · cases h
        rename_i q hq
        obtain ⟨σd, sd, cd⟩ := q
        dsimp only at h
        split at h
        · rename_i pr po hpr
          split at h
          · cases h
          rename_i pl hpl
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hn : n ≤ 16 := by
            have := UInt64.not_lt.mp hmn
            exact UInt64.le_trans this hm
          have r1 : s.getReg 1 = sp := by rw [hR.reg (by decide), h1]; rfl
          have r2 : s.getReg 2 = n := by rw [hR.reg (by decide), h2]; rfl
          have r3 : s.getReg 3 = pp := by rw [hR.reg (by decide), h3]; rfl
          obtain ⟨⟨a, b, rfl⟩, hloc, descs, dOff, SB, hres, hSB, hB⟩ := pdaDescs_sound hR hn hq hc
          obtain ⟨PB, hrg, hPB⟩ := readGuest_of (hR.guess a b) hpr hpl (by decide)
          refine ⟨⟨a, b, rfl⟩, fun hz => ?_, SB, PB, ?_, hB, hPB⟩
          · rw [r1, r2] at *
            exact hloc hz
          · unfold pdaRead
            rw [r1, r2, r3, if_neg (UInt64.not_lt.mpr (UInt64.not_lt.mp hmn)), hres]
            simp only [hSB, hrg, Option.map_some]
        · cases h
      · cases h
    · cases h
  · cases h

theorem curve_dec {cr : Crypto} {ρ : Env} {c : Call} (hh : c.Holds cr ρ) {v : UInt64}
    (hv : c.curve.eval ρ = v) : (v = 1 ∧ cr.onCurve (c.digest ρ) = true) ∨
      (v = 0 ∧ cr.onCurve (c.digest ρ) = false) := by
  rw [hh.2] at hv
  cases hc : cr.onCurve (c.digest ρ)
  · rw [hc] at hv; exact Or.inr ⟨hv.symm, rfl⟩
  · rw [hc] at hv; exact Or.inl ⟨hv.symm, rfl⟩

/-- The `sol_create_program_address` rule: the handler continues into a state related to the
rule's result when the call record holds (`hcl`) and the conditions hold. `hsysk` is what
`SysOkOn` asks of the handler on the key. -/
theorem sysCreate_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    {oracle : Option Env} {sys : SyscallHandler} (hR : Rel cx ρ c0 σ s) {σ2 : St} {cs : List Cond}
    (hs : sysCreate cx oracle σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok (σ2, cs))
    (hb : σ2.used ≤ c0) (hcs : ∀ x ∈ cs, x.holds ρ) (hcr : ρ.crypto = cx.crypto)
    (hsysk : ∀ t : VmState, Contract.Clean t →
      (pdaUnits.toNat : Int) ≤ t.cu.toInt → DescsOk cx.cfg t →
      ∀ seeds pid, pdaRead cx.cfg t 16 = some (seeds, pid) →
      (cx.crypto.sha256 (seeds ++ pid ++ pdaMarker)).size = 32 →
      (cx.crypto.onCurve (cx.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = true →
        ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧
          SvRes cx.cfg t t' pdaUnits.toNat (t.getReg 4) ByteArray.empty 1 ∧
          Contract.Within (Contract.writes cx.cfg t (t.getReg 4) 0) t t') ∧
      (cx.crypto.onCurve (cx.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = false →
        (∃ d off, locateWrite cx.cfg t.mem (t.getReg 4) 32 = some (d, off) ∧
          (d.region t.mem).writable = true) →
        ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧
          SvRes cx.cfg t t' pdaUnits.toNat (t.getReg 4) (cx.crypto.sha256 (seeds ++ pid ++ pdaMarker)) 0 ∧
          Contract.Within (Contract.writes cx.cfg t (t.getReg 4) 32) t t')) :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  unfold sysCreate at hs
  simp only [bind, Except.bind] at hs
  split at hs
  case h_2 => cases hs
  rename_i out h4
  split at hs
  · cases hs
  rename_i q hq
  obtain ⟨σs, seeds, pid, csF⟩ := q
  dsimp only at hs
  split at hs
  · cases hs
  rename_i g hg
  obtain ⟨v, gs, gd⟩ := g
  dsimp only at hs
  have r4 : (Contract.args s).getReg 4 = out := by
    rw [show (Contract.args s).getReg 4 = s.getReg 4 from rfl, hR.reg (by decide), h4]; rfl
  -- the record and its meaning
  let c : Call := ⟨pdaMsg seeds pid none, max σ.nvar cx.varFloor⟩
  let σ2' : St := { ({ σ with used := σ.used + 1, steps := σ.steps + 1 } : St) with
    used := σ.used + 1 + pdaUnits.toNat, guesses := gs, guessed := gd,
    nvar := max σ.nvar cx.varFloor + 5 }
  have hout : cs = csF ++ [.call c, .jcc false .eq c.curve (.k v) true] ∧
      ((v = 1 ∧ σ2 = σ2'.put 0 (.k 1)) ∨ (v = 0 ∧ ∃ dr dO, writeRegion cx out 32 = some (dr, dO) ∧
        σ2 = (writeList dr dO c.digestByte 32 σ2').put 0 (.k 0))) := by
    by_cases hv1 : v = 1
    · rw [if_pos hv1] at hs; cases hs; exact ⟨rfl, Or.inl ⟨hv1, rfl⟩⟩
    · rw [if_neg hv1] at hs
      by_cases hv0 : v = 0
      · rw [if_pos hv0] at hs
        split at hs
        · rename_i dr dO hwr; cases hs; exact ⟨rfl, Or.inr ⟨hv0, dr, dO, hwr, rfl⟩⟩
        · cases hs
      · rw [if_neg hv0] at hs; cases hs
  obtain ⟨rfl, hcase⟩ := hout
  have hcs' : ∀ x ∈ csF ++ [.call c, .jcc false .eq c.curve (.k v) true], x.holds ρ := hcs
  obtain ⟨-, hdesc, SB, PB, hrd, hSB, hPB⟩ := pdaFront_sound hR (UInt64.le_refl _) hq
    fun x hx => hcs' x (List.mem_append_left _ hx)
  have hcv : c.curve.eval ρ = v := jcc_eq (hcs' _ (by simp))
  have hcalls : σ2.used = σ.used + 1 + pdaUnits.toNat := by
    rcases hcase with ⟨-, rfl⟩ | ⟨-, dr, dO, hwr, rfl⟩
    · rfl
    · exact (writeList_spec cx (locate_dispatch hR hwr).1 _ _ _ _).2.2.2.1
  have hh : c.Holds cx.crypto ρ := by
    have := hcs' (.call c) (by simp)
    rw [← hcr]; exact this
  have hmsg := create_msg_bytes hSB hPB (max σ.nvar cx.varFloor)
  have hdig : cx.crypto.sha256 (SB ++ PB ++ pdaMarker) = c.digest ρ := by
    rw [← hmsg]; exact hh.1
  have hb' : ((σ.used + 1 + pdaUnits.toNat : Nat) : Int) ≤ c0 := by rw [← hcalls]; exact hb
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : (pdaUnits.toNat : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  have hcu' : ∀ t' : VmState, t'.cu.toInt = (Contract.args s).cu.toInt - (pdaUnits.toNat : Nat) →
      t'.cu.toInt = c0 - (σ.used + 1 + pdaUnits.toNat : Nat) := by
    intro t' h
    rw [h]
    show (s.cu - 1).toInt - _ = _
    rw [cu_pred hpos, hR.cu]
    push_cast
    omega
  have hsk := hsysk _ (Contract.args_cu hpos) hcost hdesc SB PB hrd (by rw [hdig]; exact digest_size ρ c)
  rw [hdig] at hsk
  rcases curve_dec hh hcv with ⟨rfl, hon⟩ | ⟨rfl, hoff⟩
  · -- a curve point: no address, `r0 = 1`
    obtain ⟨t', hcall, ⟨heq, hcu, -⟩, hwith⟩ := hsk.1 hon
    refine ⟨hpos, t', hcall, ?_⟩
    have hσ2 : σ2 = σ2'.put 0 (.k 1) := by
      rcases hcase with ⟨-, h⟩ | ⟨h0, -⟩
      · exact h
      · exact absurd h0 (by decide)
    subst hσ2
    have hmid := Rel.afterWrite (σ' := { σ2' with pc := σ.pc + 1 }) (dr := .stack) (dO := 0) hR
      (by decide) hwith (fun hn => absurd rfl hn) rfl rfl rfl (hcu' t' hcu)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun hn => absurd rfl hn)
    rw [heq]
    exact hmid.put (d := 0) (by decide) (.k 1)
  · -- not a curve point: the digest at `r4`, `r0 = 0`
    rcases hcase with ⟨h1, -⟩ | ⟨-, dr, dO, hwr, rfl⟩
    · exact absurd h1 (by decide)
    obtain ⟨hdr, hloc, hwrt, hfit⟩ := locate_dispatch hR hwr
    obtain ⟨t', hcall, ⟨heq, hcu, hbytes⟩, hwith⟩ :=
      hsk.2 hoff ⟨_, _, by rw [r4]; exact hloc, hwrt⟩
    refine ⟨hpos, t', hcall, ?_⟩
    rw [digest_size] at hbytes
    obtain ⟨rid, off, hloc', hby⟩ := hbytes (by decide)
    rw [r4, show (Contract.args s).mem = s.mem from rfl, show Nat.toUInt64 32 = (32 : UInt64) from rfl,
      hloc] at hloc'
    cases hloc'
    rw [r4] at hwith
    obtain ⟨e1, e2, e3, e4, e6, e7, e8⟩ := writeList_spec cx hdr dO c.digestByte 32 σ2'
    generalize writeList dr dO c.digestByte 32 σ2' = τ at e1 e2 e3 e4 e6 e7 e8 ⊢
    have hmid := Rel.afterWrite (σ' := { τ with pc := σ.pc + 1 }) hR hdr hwith (fun _ => hloc) e1 e3 rfl
      (by show t'.cu.toInt = _; rw [e4]; exact hcu' t' hcu)
      (fun r hr j => e6 r hr j) (fun j hj => e7 j hj)
      (fun _ j hj1 hj2 => by
        have hj3 : j < dO + 32 := by simpa using hj2
        have hj' := hby (j - dO) (by omega)
        rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
        show _ = ((τ.cell cx dr j).eval ρ).toUInt8
        rw [hj', e8 j hj1 hj3, mkBsel0_byte, digest_get! ρ c (by omega)])
    rw [heq]
    exact hmid.put (d := 0) (by decide) (.k 0)

theorem pdaFind_of {cr : Crypto} {seeds pid : ByteArray} {k : Nat}
    (hon : ∀ j, j < k → cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid j)) = true)
    (hoff : cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid k)) = false) :
    ∀ n i, i ≤ k → k < i + n →
      pdaFind cr seeds pid i n = some (k, cr.sha256 (pdaBumpMsg seeds pid k))
  | 0, _, _, h => by omega
  | n + 1, i, hi, h => by
    show (if cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i)) then pdaFind cr seeds pid (i + 1) n
      else some (i, cr.sha256 (pdaBumpMsg seeds pid i))) = _
    by_cases hik : i = k
    · subst hik
      rw [hoff]
      rfl
    · rw [hon i (by omega)]
      exact pdaFind_of hon hoff n (i + 1) (by omega) (by omega)

/-- The `sol_try_find_program_address` rule: the handler continues into a state related to the
rule's result when the call records hold (`hcl`) and the conditions hold. `hsysk` is what
`SysOkOn` asks of the handler on the key. -/
theorem sysFind_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    {oracle : Option Env} {sys : SyscallHandler} (hR : Rel cx ρ c0 σ s) {σ2 : St} {cs : List Cond}
    (hs : sysFind cx oracle σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok (σ2, cs))
    (hb : σ2.used ≤ c0) (hcs : ∀ x ∈ cs, x.holds ρ) (hcr : ρ.crypto = cx.crypto)
    (hsysk : ∀ t : VmState, Contract.Clean t →
      DescsOk cx.cfg t → ∀ seeds pid, pdaRead cx.cfg t 15 = some (seeds, pid) →
      ∀ k h, pdaFind cx.crypto seeds pid 0 255 = some (k, h) → h.size = 32 →
      ((pdaUnits.toNat * (k + 1) : Nat) : Int) ≤ t.cu.toInt →
      (∃ d off, locateWrite cx.cfg t.mem (t.getReg 4) 32 = some (d, off) ∧
        (d.region t.mem).writable = true) →
      (∃ d off, locateWrite cx.cfg t.mem (t.getReg 5) 1 = some (d, off) ∧
        (d.region t.mem).writable = true) →
      pdaOutsApart cx.cfg t.mem (t.getReg 4) (t.getReg 5) = true →
      ∃ t', sys SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t = .cont t' ∧
        FindRes cx.cfg t t' (pdaUnits.toNat * (k + 1)) h (255 - k).toUInt8) :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_TRY_FIND_PROGRAM_ADDRESS (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  unfold sysFind at hs
  simp only [bind, Except.bind] at hs
  split at hs
  case h_2 => cases hs
  rename_i out h4
  split at hs
  case h_2 => cases hs
  rename_i bp h5
  split at hs
  · cases hs
  rename_i q hq
  obtain ⟨σs, seeds, pid, csF⟩ := q
  dsimp only at hs
  split at hs
  · cases hs
  rename_i g hg
  obtain ⟨kv, gs, gd⟩ := g
  dsimp only at hs
  generalize hkk : kv.toNat = k at hs
  let b := max σ.nvar cx.varFloor
  let σ2' : St := { ({ σ with used := σ.used + 1, steps := σ.steps + 1 } : St) with
    used := σ.used + 1 + pdaUnits.toNat * (k + 1), guesses := gs, guessed := gd,
    nvar := b + 5 * (k + 1) }
  have hout : ∃ dr dO br bO, kv < 255 ∧ writeRegion cx out 32 = some (dr, dO) ∧
      writeRegion cx bp 1 = some (br, bO) ∧ (bO + 1 ≤ dO ∨ dO + 32 ≤ bO) ∧
      σ2 = ((writeList dr dO (pdaCall seeds pid b k).digestByte 32 σ2').write br bO .b1
        (.k (255 - k).toUInt64)).put 0 (.k 0) ∧
      cs = csF ++ (List.range (k + 1)).map (fun i => .call (pdaCall seeds pid b i)) ++
        (List.range k).map (fun i => .jcc false .eq (pdaCall seeds pid b i).curve (.k 1) true) ++
        [.jcc false .eq (pdaCall seeds pid b k).curve (.k 0) true] := by
    by_cases h255 : 255 ≤ kv
    · rw [if_pos h255] at hs; cases hs
    · rw [if_neg h255] at hs
      split at hs
      · rename_i dr dO hwr
        split at hs
        · rename_i br bO hwb
          split at hs
          · rename_i hap
            cases hs
            exact ⟨dr, dO, br, bO, UInt64.not_le.mp h255, hwr, hwb, hap, rfl, rfl⟩
          · cases hs
        · cases hs
      · cases hs
  obtain ⟨dr, dO, br, bO, hk255, hwr, hwb, hap, rfl, rfl⟩ := hout
  have hk : k < 255 := by rw [← hkk]; simpa [UInt64.lt_iff_toNat_lt] using hk255
  have r4 : (Contract.args s).getReg 4 = out := by
    rw [show (Contract.args s).getReg 4 = s.getReg 4 from rfl, hR.reg (by decide), h4]; rfl
  have r5 : (Contract.args s).getReg 5 = bp := by
    rw [show (Contract.args s).getReg 5 = s.getReg 5 from rfl, hR.reg (by decide), h5]; rfl
  obtain ⟨-, hdesc, SB, PB, hrd, hSB, hPB⟩ := pdaFront_sound hR (m := 15)
    (UInt64.le_iff_toNat_le.mpr (by simp)) hq
    fun x hx => hcs x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have hcl' : ∀ i, i ≤ k → (pdaCall seeds pid b i).Holds cx.crypto ρ := fun i hi => by
    have := hcs (.call (pdaCall seeds pid b i)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))))
    rw [← hcr]; exact this
  have hdig : ∀ i, i ≤ k →
      cx.crypto.sha256 (pdaBumpMsg SB PB i) = (pdaCall seeds pid b i).digest ρ := fun i hi => by
    rw [← bump_msg_bytes hSB hPB b i]; exact (hcl' i hi).1
  have hon : ∀ j, j < k → cx.crypto.onCurve (cx.crypto.sha256 (pdaBumpMsg SB PB j)) = true := by
    intro j hj
    have hc := jcc_eq (hcs _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
    rw [hdig j (by omega)]
    rcases curve_dec (hcl' j (by omega)) hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by decide)
  have hoff : cx.crypto.onCurve (cx.crypto.sha256 (pdaBumpMsg SB PB k)) = false := by
    have hc := jcc_eq (hcs _ (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [hdig k (Nat.le_refl _)]
    rcases curve_dec (hcl' k (Nat.le_refl _)) hc with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h
  have hfind := pdaFind_of hon hoff 255 0 (by omega) (by omega)
  obtain ⟨hdr, hloc, hwrt, hfit⟩ := locate_dispatch hR hwr
  obtain ⟨hdrb, hlocb, hwrtb, hfitb⟩ := locate_dispatch hR hwb
  have e1 := writeList_spec cx hdr dO (pdaCall seeds pid b k).digestByte 32 σ2'
  generalize hτ1 : writeList dr dO (pdaCall seeds pid b k).digestByte 32 σ2' = τ1 at e1
  obtain ⟨e1r, e1p, e1f, e1u, e1o, e1x, e1i⟩ := e1
  have hused : τ1.used = σ.used + 1 + pdaUnits.toNat * (k + 1) := e1u
  have hb' : ((σ.used + 1 + pdaUnits.toNat * (k + 1) : Nat) : Int) ≤ c0 := by
    have h := hb
    simp only [St.put, St.write_used] at h
    rw [hτ1, hused] at h
    exact h
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : ((pdaUnits.toNat * (k + 1) : Nat) : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  obtain ⟨t', hcall, heq, hcu, tm, htm, hwith1, ⟨d1, o1, hl1, hby1⟩, hwith2, ⟨d2, o2, hl2, hby2⟩⟩ :=
    hsysk _ (Contract.args_cu hpos) hdesc SB PB hrd k _ hfind
      (by rw [hdig k (Nat.le_refl _)]; exact digest_size ρ _) hcost
      ⟨_, _, by rw [r4]; exact hloc, hwrt⟩ ⟨_, _, by rw [r5]; exact hlocb, hwrtb⟩
      (by
        unfold pdaOutsApart
        rw [r4, r5, show (Contract.args s).mem = s.mem from rfl, hloc, hlocb]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact hap)
  refine ⟨hpos, t', hcall, ?_⟩
  have htmcu : tm.cu = t'.cu := by rw [htm]
  rw [r4, show (Contract.args s).mem = s.mem from rfl, hloc] at hl1
  cases hl1
  rw [r4] at hwith1
  have hmid := Rel.afterWrite (σ' := { τ1 with pc := σ.pc + 1 }) hR hdr hwith1 (fun _ => hloc) e1r e1f rfl
    (by
      show tm.cu.toInt = _
      rw [htmcu, hcu, hused]
      show (s.cu - 1).toInt - _ = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega)
    (fun r hr j => e1o r hr j) (fun j hj => e1x j hj)
    (fun _ j hj1 hj2 => by
      have hj3 : j < dO + 32 := by simpa using hj2
      have hj' := hby1 (j - dO) (by omega)
      rw [region_dst _ hdr, show dO + (j - dO) = j by omega] at hj'
      show _ = ((τ1.cell cx dr j).eval ρ).toUInt8
      rw [hj', e1i j hj1 hj3, mkBsel0_byte, hdig k (Nat.le_refl _), digest_get! ρ _ (by omega)])
  have hX : tm = { Contract.args s with cu := tm.cu, mem := tm.mem } := by
    conv => lhs; rw [htm]
    rw [htmcu]
  rw [← hX] at hmid
  obtain ⟨hdrb', hlocb', -, -⟩ := locate_dispatch hmid hwb
  rw [r5, hlocb'] at hl2
  cases hl2
  rw [r5] at hwith2
  have e2r := St.write_regs τ1 br bO .b1 (.k (255 - k).toUInt64)
  have hmid2 := Rel.afterWrite' (σ' := { τ1.write br bO .b1 (.k (255 - k).toUInt64) with pc := σ.pc + 1 })
    hmid hdrb hwith2 (fun _ => hlocb') e2r (St.write_frames _ _ _ _ _) rfl
    (by
      show t'.cu.toInt = _
      rw [St.write_used, hcu, hused]
      show (s.cu - 1).toInt - _ = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega)
    (fun r hr j => cell_write_other cx τ1 hr bO .b1 _ j)
    (fun j hj => by
      have h1 : (MemWidth.b1.bytes).toNat = 1 := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      show (τ1.write br bO .b1 _).cell cx br j = τ1.cell cx br j
      rw [cell_write_same cx τ1 br hdrb, h1, if_neg (by rw [h1'] at hj; exact hj)])
    (fun _ j hj1 hj2 => by
      have h1 : (MemWidth.b1.bytes).toNat = 1 := rfl
      have hj : j = bO := by simp at hj2; omega
      subst hj
      show _ = (((τ1.write br j .b1 _).cell cx br j).eval ρ).toUInt8
      rw [region_dst _ hdrb] at hby2
      rw [hby2, cell_write_same cx τ1 br hdrb, h1, if_pos ⟨Nat.le_refl _, by omega⟩, Nat.sub_self,
        mkBsel0_byte]
      simp only [E.eval]
      apply UInt8.toNat_inj.mp
      simp)
  have hfin := hmid2.put (d := 0) (by decide) (.k 0)
  rw [hX] at hfin
  rw [heq]
  exact hfin

/-! ## The log keys that read nothing back: `sol_log_pubkey`, `sol_log_data` -/

/-- The runtime's sum of `k` descriptor lengths from `i`, added to `acc`, is the sum when it fits
in 64 bits. -/
theorem logDataSumLengths_eq (D : ByteArray) (dOff : Nat) :
    ∀ k i (acc : UInt64), acc.toNat + descLenSum D dOff k i < 2 ^ 64 →
      logDataSumLengths D dOff k i acc = some (UInt64.ofNat (acc.toNat + descLenSum D dOff k i)) := by
  intro k
  induction k with
  | zero => intro i acc _; simp [logDataSumLengths, descLenSum]
  | succ k ih =>
    intro i acc h
    simp only [descLenSum] at h
    have hl : Sbpf.readU64LE D (dOff + i * 16 + 8) = descLen D dOff i := rfl
    unfold logDataSumLengths
    rw [hl]
    have hsub : (0xFFFFFFFFFFFFFFFF - acc : UInt64).toNat = 2 ^ 64 - 1 - acc.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have := acc.toNat_lt; simp; omega))]
      rfl
    rw [if_neg (by intro h'; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsub] at h'; omega)]
    have hadd : (acc + descLen D dOff i).toNat = acc.toNat + (descLen D dOff i).toNat := by
      rw [UInt64.toNat_add]; omega
    show _ = some (UInt64.ofNat (acc.toNat + ((descLen D dOff i).toNat + descLenSum D dOff k (i + 1))))
    rw [ih (i + 1) _ (by rw [hadd]; omega), hadd, Nat.add_assoc]

/-- The runtime's check of `sol_log_data`'s slices passes when every non-empty one is readable. -/
theorem logDataValidate_true (cfg : AgaveConfig) (m : GuestMem) (D : ByteArray) (dOff : Nat) :
    ∀ k i, (∀ j, j < k → descLen D dOff (i + j) ≠ 0 →
      ∃ buf o, resolveReadSlice cfg m (descPtr D dOff (i + j)) (descLen D dOff (i + j)) = some (buf, o)) →
      logDataValidateSlices cfg m D dOff k i = true := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i h
    unfold logDataValidateSlices
    have hp : Sbpf.readU64LE D (dOff + i * 16) = descPtr D dOff i := rfl
    have hl : Sbpf.readU64LE D (dOff + i * 16 + 8) = descLen D dOff i := rfl
    rw [hp, hl]
    dsimp only
    have hc : (decide (descLen D dOff i > 0) && (resolveReadSlice cfg m (descPtr D dOff i)
        (descLen D dOff i)).isNone) = false := by
      by_cases h0 : descLen D dOff i = 0
      · simp [h0]
      · obtain ⟨buf, o, hr⟩ := h 0 (by omega) (by simpa using h0)
        simp only [Nat.add_zero] at hr
        simp [hr]
    rw [hc]
    simp only [Bool.false_eq_true, ite_false]
    exact ih (i + 1) fun j hj hz => by
      have := h (j + 1) (by omega) (by rw [show i + (j + 1) = i + 1 + j by omega]; exact hz)
      rw [show i + (j + 1) = i + 1 + j by omega] at this
      exact this

theorem logSlices_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ0 : St} {s : VmState}
    {oracle : Option Env} (hR0 : Rel cx ρ c0 σ0 s) {r : Rgn} {o : Nat} :
    ∀ k i σ tot cs σ' tot' cs', logSlices cx oracle r o k i σ tot cs = .ok (σ', tot', cs') →
      (∃ a b, σ = { σ0 with guesses := a, guessed := b }) →
      (∀ x ∈ cs', x.holds ρ) → o + 16 * (i + k) ≤ (cx.shape r).size →
      (∃ a b, σ' = { σ0 with guesses := a, guessed := b }) ∧ (∃ more, cs' = cs ++ more) ∧
      tot' = tot + descLenSum (rgnData s.mem r) o k i ∧
      ∀ j, j < k → descLen (rgnData s.mem r) o (i + j) ≠ 0 →
        ∃ buf off, resolveReadSlice cx.cfg s.mem (descPtr (rgnData s.mem r) o (i + j))
          (descLen (rgnData s.mem r) o (i + j)) = some (buf, off) := by
  intro k
  induction k with
  | zero =>
    intro i σ tot cs σ' tot' cs' h hσ _ _
    simp only [logSlices, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hσ, ⟨[], by simp⟩, by simp [descLenSum], fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    intro i σ tot cs σ' tot' cs' h hσ hc hfit
    obtain ⟨ga, gb, rfl⟩ := hσ
    have hR := hR0.guess ga gb
    simp only [logSlices, bind, Except.bind] at h
    split at h
    · cases h
    rename_i pe hpe
    split at h
    · cases h
    rename_i le hle
    split at h
    · cases h
    rename_i q1 hq1
    obtain ⟨p, gs1, c1⟩ := q1
    dsimp only at h
    split at h
    · cases h
    rename_i q2 hq2
    obtain ⟨l, gs2, c2⟩ := q2
    dsimp only at h
    split at h
    · cases h
    rename_i hrd
    obtain ⟨hσ', ⟨more, hmore⟩, htot, hread⟩ := ih (i + 1) _ _ _ σ' tot' cs' h
      ⟨gs2.1, gs2.2, rfl⟩ hc (by omega)
    have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx => hc x (by rw [hmore]; simp [hx])
    have hc2 : ∀ x ∈ c2, x.holds ρ := fun x hx => hc x (by rw [hmore]; simp [hx])
    have hp := addrOf_sound hq1 hc1
    have hl := addrOf_sound hq2 hc2
    rw [load_eval hR hpe (by rw [show (MemWidth.b8.bytes).toNat = 8 from rfl]; omega)] at hp
    rw [load_eval (hR0.guess gs1.1 gs1.2) hle (by rw [show (MemWidth.b8.bytes).toNat = 8 from rfl]; omega)] at hl
    have e1 : descPtr (rgnData s.mem r) o i = p := by
      unfold descPtr; rw [← hp, Nat.mul_comm i 16]; rfl
    have e2 : descLen (rgnData s.mem r) o i = l := by
      unfold descLen; rw [← hl, Nat.mul_comm i 16]; rfl
    refine ⟨hσ', ⟨c1 ++ c2 ++ more, by rw [hmore]; simp⟩, ?_, fun j hj hz => ?_⟩
    · rw [htot]; simp only [descLenSum, e2]; omega
    · rcases j with _ | j
      · rw [Nat.add_zero, e1] at *
        rw [e2] at hz ⊢
        cases hr : readRegion cx p l with
        | none => exact absurd ⟨hz, by simp [hr]⟩ hrd
        | some x =>
          obtain ⟨r', o'⟩ := x
          exact ⟨_, _, (resolve_dispatch hR0 hr hz).1⟩
      · rw [show i + (j + 1) = i + 1 + j by omega] at hz ⊢
        exact hread j (by omega) hz

theorem mul16_toNat {n : UInt64} (hn : n ≤ MAX_LOG_DATA_SLICES) : (n * 16).toNat = 16 * n.toNat := by
  have : n.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp hn
  rw [UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem logDescs_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState} {oracle : Option Env}
    (hR : Rel cx ρ c0 σ s) {sp n : UInt64} (hn : n ≤ MAX_LOG_DATA_SLICES) {σs : St} {tot : Nat}
    {cs : List Cond} (h : logDescs cx oracle σ sp n = .ok (σs, tot, cs))
    (hc : ∀ x ∈ cs, x.holds ρ) :
    (∃ a b, σs = { σ with guesses := a, guessed := b }) ∧
    (n ≠ 0 → ∃ off, fixedHostOffset cx.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) ∧
    ∃ D dOff, resolveReadSlice cx.cfg s.mem sp (n * 16) = some (D, dOff) ∧
      tot = descLenSum D dOff n.toNat 0 ∧
      ∀ i, i < n.toNat → descLen D dOff i ≠ 0 →
        ∃ buf o, resolveReadSlice cx.cfg s.mem (descPtr D dOff i) (descLen D dOff i) = some (buf, o) := by
  unfold logDescs at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨σ.guesses, σ.guessed, rfl⟩, fun h => absurd rfl h, ByteArray.empty, 0, ?_, rfl,
      fun i hi => absurd hi (by simp)⟩
    unfold resolveReadSlice
    simp
  · rw [if_neg hn0] at h
    cases hd : descArray cx sp n with
    | error _ => simp [hd, bind, Except.bind] at h
    | ok q =>
    obtain ⟨r, o⟩ := q
    simp only [hd, bind, Except.bind] at h
    have hz : n * 16 ≠ 0 := fun h0 => hn0 (by
      have := congrArg UInt64.toNat h0
      rw [mul16_toNat hn] at this
      apply UInt64.toNat_inj.mp
      simp only [UInt64.reduceToNat] at this ⊢
      omega)
    obtain ⟨hres, hfit, hal⟩ := descArray_sound hR hz hd
    rw [mul16_toNat hn] at hfit
    obtain ⟨hσ', -, htot, hread⟩ := logSlices_sound hR n.toNat 0 σ 0 [] σs tot cs h
      ⟨σ.guesses, σ.guessed, rfl⟩ hc (by omega)
    refine ⟨hσ', fun _ => hal, _, _, hres, by rw [htot]; omega, fun i hi hz => ?_⟩
    have := hread i hi (by simpa using hz)
    simpa using this

theorem sysLogPubkey_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    {sys : SyscallHandler} (hR : Rel cx ρ c0 σ s) {σ2 : St}
    (hs : sysLogPubkey cx σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok σ2)
    (hb : σ2.used ≤ c0)
    (hsysk : ∀ t : VmState, Contract.Clean t → (100 : Int) ≤ t.cu.toInt →
      (∃ buf o, resolveReadSlice cx.cfg t.mem (t.getReg 1) 32 = some (buf, o)) →
      ∃ t', sys SYS_SOL_LOG_PUBKEY t = .cont t' ∧ ChargeOk 100 t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_LOG_PUBKEY (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  unfold sysLogPubkey at hs
  simp only [bind, Except.bind] at hs
  split at hs
  case h_2 => cases hs
  rename_i p h1
  split at hs
  case h_2 => cases hs
  rename_i x hrd
  simp only [pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  obtain ⟨r, o⟩ := x
  have r1 : (Contract.args s).getReg 1 = p := by
    rw [show (Contract.args s).getReg 1 = s.getReg 1 from rfl, hR.reg (by decide), h1]; rfl
  have hb' : σ.used + 1 + 100 ≤ c0 := by simpa [St.put] using hb
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : (100 : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    omega
  obtain ⟨t', hcall, heq, hcu⟩ := hsysk _ (Contract.args_cu hpos) hcost
    ⟨_, _, by rw [r1]; exact (resolve_dispatch hR hrd (by decide)).1⟩
  refine ⟨hpos, t', hcall, ?_⟩
  have hmid : Rel cx ρ c0
      { σ with used := σ.used + 1 + 100, steps := σ.steps + 1, pc := σ.pc + 1 }
      { Contract.args s with cu := t'.cu } := by
    refine Rel.ofRegions ?_ hR.nregs hR.nsym hR.regs hR.nframes hR.frames ?_
      (fun r hr => hR.region hr) hR.rodata hR.next (fun i hi => hR.ext i hi)
    · show s.pc + 1 = σ.pc + 1
      rw [hR.pc]
    · show t'.cu.toInt = _
      rw [hcu]
      show (s.cu - 1).toInt - _ = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega
  rw [heq]
  exact hmid.put (d := 0) (by decide) (.k 0)

theorem sysLogData_sound {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState}
    {oracle : Option Env} {sys : SyscallHandler} (hR : Rel cx ρ c0 σ s) {σ2 : St} {cs : List Cond}
    (hs : sysLogData cx oracle σ { σ with used := σ.used + 1, steps := σ.steps + 1 } = .ok (σ2, cs))
    (hb : σ2.used ≤ c0) (hcs : ∀ x ∈ cs, x.holds ρ)
    (hsysk : ∀ t : VmState, Contract.Clean t →
      t.getReg 2 ≤ MAX_LOG_DATA_SLICES → DescsOk cx.cfg t →
      ∀ D dOff, resolveReadSlice cx.cfg t.mem (t.getReg 1) (t.getReg 2 * 16) = some (D, dOff) →
      100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0 < 2 ^ 64 →
      ((100 + (100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0) : Nat) : Int) ≤
        t.cu.toInt →
      (∀ i, i < (t.getReg 2).toNat → descLen D dOff i ≠ 0 →
        ∃ buf o, resolveReadSlice cx.cfg t.mem (descPtr D dOff i) (descLen D dOff i) = some (buf, o)) →
      ∃ t', sys SYS_SOL_LOG_DATA t = .cont t' ∧
        ChargeOk (100 + (100 * (t.getReg 2).toNat + descLenSum D dOff (t.getReg 2).toNat 0)) t t') :
    ¬s.cu ≤ 0 ∧ ∃ t', sys SYS_SOL_LOG_DATA (Contract.args s) = .cont t' ∧
      Rel cx ρ c0 { σ2 with pc := σ.pc + 1 } t' := by
  unfold sysLogData at hs
  simp only [bind, Except.bind] at hs
  split at hs
  case h_2 => cases hs
  rename_i sp h1
  split at hs
  case h_2 => cases hs
  rename_i n h2
  split at hs
  · cases hs
  rename_i hmax
  split at hs
  · cases hs
  rename_i q hq
  obtain ⟨σs, tot, csD⟩ := q
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hlen
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have hn : n ≤ MAX_LOG_DATA_SLICES := UInt64.not_lt.mp hmax
  have r1 : (Contract.args s).getReg 1 = sp := by
    rw [show (Contract.args s).getReg 1 = s.getReg 1 from rfl, hR.reg (by decide), h1]; rfl
  have r2 : (Contract.args s).getReg 2 = n := by
    rw [show (Contract.args s).getReg 2 = s.getReg 2 from rfl, hR.reg (by decide), h2]; rfl
  obtain ⟨⟨a, b, rfl⟩, hal, D, dOff, hres, htot, hread⟩ := logDescs_sound hR hn hq hcs
  have hb' : σ.used + 1 + 100 + (100 * n.toNat + tot) ≤ c0 := by simpa [St.put] using hb
  obtain ⟨hpos, -⟩ := hR.tick (by omega)
  have hcost : ((100 + (100 * n.toNat + tot) : Nat) : Int) ≤ (Contract.args s).cu.toInt := by
    show _ ≤ (s.cu - 1).toInt
    rw [cu_pred hpos, hR.cu]
    push_cast
    omega
  have hmem : (Contract.args s).mem = s.mem := rfl
  obtain ⟨t', hcall, heq, hcu⟩ := hsysk _ (Contract.args_cu hpos) (by rw [r2]; exact hn)
    (fun hz => by rw [hmem, r1, r2]; rw [r2] at hz; exact hal hz) D dOff
    (by rw [hmem, r1, r2]; exact hres) (by rw [r2, ← htot]; omega) (by rw [r2, ← htot]; exact hcost)
    (by rw [hmem, r2]; exact hread)
  refine ⟨hpos, t', hcall, ?_⟩
  rw [r2, ← htot] at hcu
  have hmid : Rel cx ρ c0
      { σ with used := σ.used + 1 + 100 + (100 * n.toNat + tot), steps := σ.steps + 1,
               pc := σ.pc + 1, guesses := a, guessed := b }
      { Contract.args s with cu := t'.cu } := by
    refine Rel.ofRegions ?_ hR.nregs hR.nsym hR.regs hR.nframes hR.frames ?_
      (fun r hr => hR.region hr) hR.rodata hR.next (fun i hi => hR.ext i hi)
    · show s.pc + 1 = σ.pc + 1
      rw [hR.pc]
    · show t'.cu.toInt = _
      rw [hcu]
      show (s.cu - 1).toInt - _ = _
      rw [cu_pred hpos, hR.cu]
      push_cast
      omega
  rw [heq]
  exact hmid.put (d := 0) (by decide) (.k 0)

/-- Pinning registers keeps the relation whenever the conditions it assumed hold, and keeps the
program counter. -/
theorem pinArgs_sound {cx : Ctx} {ρ : Env} {c0 : Int} {s : VmState} {oracle : Option Env} :
    ∀ (rs : List Reg) {σ σ' : St} {cs : List Cond}, (∀ r ∈ rs, regOk r = true) →
      Rel cx ρ c0 σ s → pinArgs oracle rs σ = .ok (σ', cs) → (∀ x ∈ cs, x.holds ρ) →
      Rel cx ρ c0 σ' s ∧ σ'.pc = σ.pc
  | [], σ, σ', cs, _, hR, h, _ => by
    simp only [pinArgs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, rfl⟩
  | r :: rs, σ, σ', cs, hrs, hR, h, hc => by
    unfold pinArgs at h
    split at h
    · cases h
    rename_i v gs c1 ha
    split at h
    · cases h
    rename_i σ'' c2 hp
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hr := hrs r (List.mem_cons_self ..)
    have hv : s.getReg r = v := by
      rw [hR.reg hr]; exact addrOf_sound ha fun x hx => hc x (List.mem_append_left _ hx)
    obtain ⟨h1, h2⟩ := pinArgs_sound rs (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
      ((hR.pin hr hv).guess gs.1 gs.2) hp fun x hx => hc x (List.mem_append_right _ hx)
    exact ⟨h1, h2⟩

theorem sysArgs_ok (h : UInt32) : ∀ r ∈ sysArgs h, regOk r = true := by
  unfold sysArgs
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  · decide

theorem step_callSyscall (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hR : Rel cx ρ c0 σ s)
    (hs : step cx oracle σ hints = .ok (o, h', conds)) (hb : o.st.used ≤ c0)
    {sv : SysvarTable} (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : SvRel cx ρ sv)
    (hcs : ∀ x ∈ conds, x.holds ρ) (hcr : ρ.crypto = cx.crypto)
    {h : UInt32} (hf : cx.code.fetch σ.pc = some (.callSyscall h)) :
    Res cx ρ c0 o (stepInsn p sys s) := by
  have hF := ha.code _ _ hf
  rw [← hR.pc] at hF
  unfold step at hs
  rw [hf] at hs
  dsimp only at hs
  cases hpa : pinArgs oracle (sysArgs h) σ with
  | error _ => rw [hpa] at hs; cases hs
  | ok qp =>
  obtain ⟨σp, cp⟩ := qp
  rw [hpa] at hs
  simp only [bind, Except.bind] at hs
  cases hss : sysStep cx oracle σp { σp with used := σp.used + 1, steps := σp.steps + 1 } h with
  | error _ => rw [hss] at hs; cases hs
  | ok q =>
    obtain ⟨σ2, cs⟩ := q
    rw [hss] at hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨hRp, hpc⟩ := pinArgs_sound (sysArgs h) (sysArgs_ok h) hR hpa
      fun x hx => hcs x (List.mem_append_left _ hx)
    have hcs' : ∀ x ∈ cs, x.holds ρ := fun x hx => hcs x (List.mem_append_right _ hx)
    clear hR
    have hb' : σ2.used ≤ c0 := by simpa [Out.st] using hb
    suffices H : ¬s.cu ≤ 0 ∧ ∃ t', sys h (Contract.args s) = .cont t' ∧
        Rel cx ρ c0 { σ2 with pc := σp.pc + 1 } t' by
      obtain ⟨hpos, t', hcall, hrel⟩ := H
      rw [Contract.step_syscall hF hpos, invoke_cont hcall]
      rw [hpc] at hrel
      exact hrel
    have hk' : h ∈ cx.keys := by
      apply Classical.byContradiction
      intro hn
      unfold sysStep at hss
      rw [if_pos hn] at hss
      cases hss
    unfold sysStep at hss
    rw [if_neg (not_not_intro hk')] at hss
    have unit : ∀ {x : Except String St} {y : St × List Cond},
        x.map (·, ([] : List Cond)) = .ok y → ∃ z, x = .ok z ∧ y = (z, []) := by
      intro x y hx
      cases x with
      | error _ => cases hx
      | ok z => exact ⟨z, rfl, by simp [Except.map] at hx; exact hx.symm⟩
    by_cases hh : h = SYS_SOL_MEMCPY
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysCopy_sound hRp hz hb' fun t hc hcost hpre =>
        let ⟨t', h1, h2, h3⟩ := hsys.memcpy hk' t hc hcost
          (fun hn => let ⟨x, y, w⟩ := hpre hn; ⟨x rfl, y, w⟩)
        ⟨t', h1, copyOk_move h2, h3⟩
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_MEMMOVE
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysCopy_sound hRp hz hb' fun t hc hcost hpre =>
        hsys.memmove hk' t hc hcost (fun hn => let ⟨_, y, w⟩ := hpre hn; ⟨y, w⟩)
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_MEMSET
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysSet_sound hRp hz hb' (hsys.memset hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_MEMCMP
    · subst hh
      rw [if_pos rfl] at hss
      exact sysCmp_sound hRp hss hb' hcs' (hsys.memcmp hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_LOG
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysLog_sound hRp hz hb' (hsys.log hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_GET_CLOCK_SYSVAR
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysTyped_sound hRp hsv hz hb'
        (hsys.typed _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_GET_RENT_SYSVAR
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysTyped_sound hRp hsv hz hb'
        (hsys.typed _ _ _ _ _ (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_GET_SYSVAR
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysGet_sound hRp hsv hz hb' (hsys.getSysvar hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_GET_STACK_HEIGHT
    · subst hh
      rw [if_pos rfl] at hss
      simp only [Except.ok.injEq, Prod.mk.injEq] at hss
      obtain ⟨rfl, rfl⟩ := hss
      exact sysHeight_sound hRp hb' (hsys.stackHeight hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_CREATE_PROGRAM_ADDRESS
    · subst hh
      rw [if_pos rfl] at hss
      exact sysCreate_sound hRp hss hb' hcs' hcr (hsys.create hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS
    · subst hh
      rw [if_pos rfl] at hss
      exact sysFind_sound hRp hss hb' hcs' hcr (hsys.find hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_LOG_PUBKEY
    · subst hh
      rw [if_pos rfl] at hss
      obtain ⟨z, hz, hy⟩ := unit hss
      cases hy
      exact sysLogPubkey_sound hRp hz hb' (hsys.logPubkey hk')
    rw [if_neg hh] at hss
    by_cases hh : h = SYS_SOL_LOG_DATA
    · subst hh
      rw [if_pos rfl] at hss
      exact sysLogData_sound hRp hss hb' hcs' (hsys.logData hk')
    rw [if_neg hh] at hss
    cases hss

/-- One symbolic step is sound: if it succeeds from a related state, its
recorded conditions hold and its charge fits the budget, then the reference
step lands in a related state (and halts successfully exactly at the
outermost exit). -/
theorem step_sound (ha : Agrees cx p) (hv : ρ.ver = cx.ver) {sv : SysvarTable}
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : SvRel cx ρ sv) (hR : Rel cx ρ c0 σ s) (hs : step cx oracle σ hints = .ok (o, h', conds))
    (hc : ∀ x ∈ conds, x.holds ρ) (hcr : ρ.crypto = cx.crypto) (hb : o.st.used ≤ c0) :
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
    | callSyscall => exact step_callSyscall ha hv hR hs hb hsys hsv hc hcr hf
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
    {sv : SysvarTable} (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0) :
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
            have hres := step_sound ha hv hsys hsv hR hst
              (fun x hx => hc x (List.mem_append_left _ hx)) hcr (by simp only [Out.st]; omega)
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
            have hres := step_sound ha hv hsys hsv hR hst hc1 hcr (by simp only [Out.st]; omega)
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

theorem blit_some {cfg : AgaveConfig} {m : GuestMem} {a len : UInt64} {d : SliceDst} {off : Nat}
    (hl : locateWrite cfg m a len = some (d, off)) (hw : (d.region m).writable = true)
    (buf : ByteArray) (o : Nat) : ∃ m', blitGuestSliceFrom cfg m a buf o len = some m' := by
  unfold blitGuestSliceFrom
  split
  · exact ⟨_, rfl⟩
  · rw [hl]; simp [hw]

theorem fill_some {cfg : AgaveConfig} {m : GuestMem} {a len : UInt64} {d : SliceDst} {off : Nat}
    (hl : locateWrite cfg m a len = some (d, off)) (hw : (d.region m).writable = true)
    (v : UInt8) : ∃ m', fillGuestSlice cfg m a len v = some m' := by
  unfold fillGuestSlice
  split
  · exact ⟨_, rfl⟩
  · rw [hl]; simp [hw]

/-- A result slot on the stack or heap at an offset that is a multiple of four passes the
runtime's alignment check, whatever the input regions' host addresses. -/
theorem hostAligned_of_locate {c : SyscallCfg} {m : GuestMem} {a len : UInt64} {align : Nat}
    {d : SliceDst} {off : Nat} (hl : locateWrite c.vm m a len = some (d, off))
    (hr : d = .stack ∨ d = .heap) (ha : off % align = 0) : hostAligned c m a len align = true := by
  unfold hostAligned hostOffset
  unfold locateWrite at hl
  cases h1 : m.stack.sliceOffset c.vm a len with
  | some o =>
    rw [h1] at hl; cases hl
    simp [ha]
  | none =>
    rw [h1] at hl
    cases h2 : m.input.offsetOf a len with
    | some o => rw [h2] at hl; cases hl; simp at hr
    | none =>
      rw [h2] at hl
      cases h3 : m.heap.offsetOf a len with
      | some o =>
        rw [h3] at hl; cases hl
        simp [ha]
      | none =>
        rw [h3] at hl
        dsimp only at hl
        split at hl
        · cases hl
        · cases hf : findExtRegionIdx m.extRegions a len with
          | none => rw [hf] at hl; cases hl
          | some p => rw [hf] at hl; cases hl; simp at hr

/-- A callee within its effects keeps the layout, so a later write locates where it would have
before. -/
theorem within_locate {e : Contract.Effects} {s t : VmState} (hw : Contract.Within e s t)
    (cfg : AgaveConfig) (a len : UInt64) :
    locateWrite cfg t.mem a len = locateWrite cfg s.mem a len := by
  obtain ⟨a1, a2, -, a4, a5, -, a7, a8, -, a10, a11, -⟩ := hw.layout
  have hext : ExtRegionsLayoutEq t.mem.extRegions s.mem.extRegions := by
    refine ⟨hw.ext.size, fun i h1 h2 => ?_⟩
    have hv := hw.ext.vaddr i
    have hd := hw.ext.dsize i
    have hwr := hw.ext.writable i
    rw [getElem!_pos t.mem.extRegions i h1, getElem!_pos s.mem.extRegions i h2] at hv hd hwr
    exact ⟨hv, hd, hwr⟩
  unfold locateWrite
  simp only [MemRegion.sliceOffset, MemRegion.offsetOf, a1, a2, a4, a5, a7, a8, a10, a11,
    findExtRegionIdx_congr_layout hext]

theorem within_writable {e : Contract.Effects} {s t : VmState} (hw : Contract.Within e s t)
    (d : SliceDst) : (d.region t.mem).writable = (d.region s.mem).writable := by
  obtain ⟨-, -, a3, -, -, a6, -, -, a9, -⟩ := hw.layout
  cases d
  · exact a3.symm
  · exact a6.symm
  · exact a9.symm
  · exact hw.ext.writable _

/-- The candidate a search takes is one of those it tries. -/
theorem pdaFind_lt {cr : Crypto} {seeds pid : ByteArray} :
    ∀ {n i k : Nat} {h : ByteArray}, pdaFind cr seeds pid i n = some (k, h) → k < i + n
  | 0, _, _, _, hf => by cases hf
  | n + 1, i, k, h, hf => by
    have e : pdaFind cr seeds pid i (n + 1) =
        if cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i)) then pdaFind cr seeds pid (i + 1) n
        else some (i, cr.sha256 (pdaBumpMsg seeds pid i)) := rfl
    rw [e] at hf
    split at hf
    · have := pdaFind_lt hf; omega
    · cases hf; omega

/-- trjitt's built-in handler continues on every copy, fill, comparison and log the executor
accepts, for every set of keys. -/
theorem sys_ok_builtin_on (keys : List UInt32) (c : SyscallCfg) (hal : c.checkAligned = true) :
    SysOkOn keys c.vm c.sysvars c.stackHeight c.crypto (solanaBuiltinSyscallHandler c) := by
  refine ⟨fun _ t hc hcost hpre => ?_, fun _ t hc hcost hpre => ?_, fun _ t hc hcost hpre => ?_,
    fun _ t hc hcost hz h1 h2 h4 => ?_, fun _ t hc hcost hpre => ?_,
    fun key id size n cost hk _ t hc hcost hout hloc b hfind hsize => ?_,
    fun _ t hc hcost hout hdst buf o hres hov b hfind => ?_, fun _ t hc hcost => ?_,
    fun _ t hc hcost hdesc seeds pid hrd hsz => ?_,
    fun _ t hc hdesc seeds pid hrd k h hfind hsz hcost hout hbump hap => ?_,
    fun _ t hc hcost hrd => ?_, fun _ t hc hmax hdesc D dOff hres hfits hcost hread => ?_⟩
  · obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    have hm : s1.mem = t.mem := by rw [(Contract.consume_some hs1).1]
    have hcont : ∃ t', solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY t = .cont t' := by
      have e : solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY t =
          match consumeCu t (Contract.memCost t) with
          | none => .halt .syscallAbort { t with cu := 0 }
          | some s1 =>
            if t.getReg 3 > 0 && absDiffU64 (t.getReg 1) (t.getReg 2) < t.getReg 3 then
              .halt .syscallAbort s1
            else
              match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
              | none => .halt .syscallAbort s1
              | some (srcBuf, srcOff) =>
                match blitGuestSliceFrom c.vm s1.mem (t.getReg 1) srcBuf srcOff (t.getReg 3) with
                | none => .halt .syscallAbort s1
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
          | none => .halt .syscallAbort { t with cu := 0 }
          | some s1 =>
            match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
            | none => .halt .syscallAbort s1
            | some (srcBuf, srcOff) =>
              match blitGuestSliceFrom c.vm s1.mem (t.getReg 1) srcBuf srcOff (t.getReg 3) with
              | none => .halt .syscallAbort s1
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
          | none => .halt .syscallAbort { t with cu := 0 }
          | some s1 =>
            match fillGuestSlice c.vm s1.mem (t.getReg 1) (t.getReg 3) (t.getReg 2).toUInt8 with
            | none => .halt .syscallAbort s1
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
        | none => .halt .syscallAbort { t with cu := 0 }
        | some s1 =>
          match resolveReadSlice c.vm s1.mem (t.getReg 1) (t.getReg 3) with
          | none => .halt .syscallAbort s1
          | some (b1, off1) =>
            match resolveReadSlice c.vm s1.mem (t.getReg 2) (t.getReg 3) with
            | none => .halt .syscallAbort s1
            | some (b2, off2) =>
              match writeGuestSlice c.vm s1.mem (t.getReg 4)
                  (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (t.getReg 3).toNat).toUInt32) with
              | none => .halt .syscallAbort s1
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
        | none => .halt .syscallAbort { t with cu := 0 }
        | some s1 =>
          match resolveReadSlice c.vm s1.mem (t.getReg 1) (t.getReg 2) with
          | none => .halt .syscallAbort s1
          | some (buf, off) =>
            if !isValidUtf8Slice buf off (t.getReg 2).toNat then .halt .syscallAbort s1
            else .cont (s1.setReg 0 0) := rfl
    have hcont : solanaBuiltinSyscallHandler c SYS_SOL_LOG t = .cont (s1.setReg 0 0) := by
      rw [e, hs1]
      dsimp only
      rw [hm, hres]
      simp [hval]
    exact ⟨_, hcont, (Contract.log_meets c).result t _ hc hcont⟩

  · -- the typed sysvar getters
    obtain ⟨d, off, hl, hw, hd, hal8⟩ := hloc
    have e : solanaBuiltinSyscallHandler c key t = typedSysvar c id size n cost t := by
      rcases hk with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl
    have hn : 0 < n ∧ n < 2 ^ 64 ∧ size ≤ n := by
      rcases hk with ⟨-, -, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ <;> decide
    obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hm : s1.mem = t.mem := by rw [e1]
    have hbsz : (b ++ zeroBytes (n - size)).size = n := by
      rw [ByteArray.size_append, zeroBytes_size]; omega
    obtain ⟨m', hb⟩ := blit_some hl hw (b ++ zeroBytes (n - size)) 0
    have hwr : writeGuestSlice c.vm t.mem (t.getReg 1) (b ++ zeroBytes (n - size)) = some m' := by
      unfold writeGuestSlice
      rw [if_neg (by rw [hbsz]; simp; omega), if_neg (by rw [hbsz]; simp [UInt64.size]; omega), hbsz]
      exact hb
    have hok : sysvarOutOk c (t.getReg 1) = true := by
      unfold sysvarOutOk
      simp [hal, show ¬(0x400000000 ≤ t.getReg 1) from UInt64.not_le.mpr hout]
    have haln : hostAligned c t.mem (t.getReg 1) n.toUInt64 8 = true := hostAligned_of_locate hl hd hal8
    have hcont : solanaBuiltinSyscallHandler c key t = .cont ({ s1 with mem := m' }.setReg 0 0) := by
      rw [e]
      unfold typedSysvar
      rw [hs1]
      dsimp only
      rw [hm, hok, haln, hfind]
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsize, bne_self_eq_false]
      unfold sysvarWrite
      rw [hm, hwr]
    have hrw := (write_rewrites hwr).1
    rw [hbsz] at hrw
    refine ⟨_, hcont, ⟨by rw [e1]; rfl, e3, fun _ => ?_⟩, Contract.within_write hs1 hrw⟩
    obtain ⟨d', off', hl', hby⟩ := (write_rewrites hwr).2 (by rw [hbsz]; omega)
    exact ⟨d', off', hl', fun j hj => by simpa [VmState.setReg] using hby j hj⟩
  · -- `sol_get_sysvar`
    obtain ⟨s1, hs1⟩ := consume_isSome hc hcost
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hm : s1.mem = t.mem := by rw [e1]
    have hok : sysvarOutOk c (t.getReg 2) = true := by
      unfold sysvarOutOk
      simp [hal, show ¬(0x400000000 ≤ t.getReg 2) from UInt64.not_le.mpr hout]
    have hcw : canWriteGuestSlice c.vm t.mem (t.getReg 2) (t.getReg 4) = true := by
      unfold canWriteGuestSlice
      by_cases hz : t.getReg 4 = 0
      · simp [hz]
      · obtain ⟨d, off, hl, hw⟩ := hdst hz
        simp [hz, hl, hw]
    have hrd : readGuestSlice c.vm t.mem (t.getReg 1) 32 = some (buf.extract o (o + 32)) := by
      unfold readGuestSlice
      rw [hres]
      rfl
    have hsum : (t.getReg 3 + t.getReg 4).toNat = (t.getReg 3).toNat + (t.getReg 4).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt hov
    have hnov : ¬(t.getReg 3 + t.getReg 4 < t.getReg 3) := by
      rw [UInt64.lt_iff_toNat_lt, hsum]
      omega
    have e : solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR t = getSysvar c t := rfl
    by_cases hshort : b.size < (t.getReg 3).toNat + (t.getReg 4).toNat
    · have hcont : solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR t =
          .cont ({ s1 with mem := s1.mem }.setReg 0 1) := by
        rw [e]
        unfold getSysvar
        dsimp only
        rw [hs1]
        dsimp only
        rw [hm, hok, hcw, hrd]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnov, hfind, hsum, hshort]
        unfold sysvarWrite
        rfl
      refine ⟨_, hcont, fun _ => ⟨⟨by rw [e1]; rfl, e3, fun h => absurd rfl h⟩, ?_⟩,
        fun h => absurd hshort h⟩
      exact Contract.within_result trivial 1 hs1
    · have hrange : (t.getReg 3).toNat + (t.getReg 4).toNat ≤ b.size := by omega
      have hbsz : (b.extract (t.getReg 3).toNat ((t.getReg 3).toNat + (t.getReg 4).toNat)).size =
          (t.getReg 4).toNat := svExtract_size hrange
      obtain ⟨m', hwr⟩ : ∃ m', writeGuestSlice c.vm t.mem (t.getReg 2)
          (b.extract (t.getReg 3).toNat ((t.getReg 3).toNat + (t.getReg 4).toNat)) = some m' := by
        by_cases hz : t.getReg 4 = 0
        · refine ⟨t.mem, ?_⟩
          unfold writeGuestSlice
          rw [if_pos (by rw [hbsz, hz]; rfl)]
        · obtain ⟨d, off, hl, hw⟩ := hdst hz
          obtain ⟨m', hb⟩ := blit_some hl hw
            (b.extract (t.getReg 3).toNat ((t.getReg 3).toNat + (t.getReg 4).toNat)) 0
          refine ⟨m', ?_⟩
          have hz' : (t.getReg 4).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
          unfold writeGuestSlice
          rw [if_neg (by rw [hbsz]; simpa using hz'),
            if_neg (by rw [hbsz]; have := (t.getReg 4).toNat_lt; simp [UInt64.size]; omega),
            hbsz, UInt64.ofNat_toNat]
          exact hb
      have hcont : solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR t =
          .cont ({ s1 with mem := m' }.setReg 0 0) := by
        rw [e]
        unfold getSysvar
        dsimp only
        rw [hs1]
        dsimp only
        rw [hm, hok, hcw, hrd]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnov, hfind, hsum, hshort]
        unfold sysvarWrite
        rw [hm, hwr]
      have hrw := (write_rewrites hwr).1
      have h4T : (t.getReg 4).toNat.toUInt64 = t.getReg 4 := UInt64.ofNat_toNat
      rw [hbsz, h4T] at hrw
      refine ⟨_, hcont, fun h => absurd h hshort,
        fun _ => ⟨⟨by rw [e1]; rfl, e3, fun hn => ?_⟩, Contract.within_write hs1 hrw⟩⟩
      obtain ⟨d', off', hl', hby⟩ := (write_rewrites hwr).2 hn
      exact ⟨d', off', hl', fun j hj => by simpa [VmState.setReg] using hby j hj⟩
  · -- sol_get_stack_height
    obtain ⟨s1, hs1⟩ := consume_isSome (c := 100) hc (by simpa using hcost)
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have e : solanaBuiltinSyscallHandler c SYS_SOL_GET_STACK_HEIGHT t =
        match consumeCu t 100 with
        | none => .halt .syscallAbort { t with cu := 0 }
        | some s1 => .cont (s1.setReg 0 c.stackHeight.toUInt64) := rfl
    refine ⟨s1.setReg 0 c.stackHeight.toUInt64, by rw [e, hs1], ?_, ?_⟩
    · rw [e1]; rfl
    · simpa [VmState.setReg] using e3
  · -- sol_create_program_address
    have e : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS t =
        handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS t := rfl
    have hin : pdaInputs c t 16 = some (seeds, pid) := by
      unfold pdaInputs
      rw [if_neg ?_]
      · exact hrd
      by_cases hz : t.getReg 2 = 0
      · simp [hz]
      · obtain ⟨off, hf, hal8⟩ := hdesc hz
        simp [hostAligned, hostOffset_of_fixed hf, hal8]
    obtain ⟨s1, hs1⟩ := consume_isSome (c := pdaUnits) hc hcost
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hm : s1.mem = t.mem := by rw [e1]
    have hh : handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS t =
        if c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) then
          sysvarWrite c s1 (t.getReg 4) ByteArray.empty 1
        else sysvarWrite c s1 (t.getReg 4) (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) 0 := by
      unfold handlePdaSyscall
      simp only [beq_self_eq_true, ite_true, hin, hs1]
    refine ⟨fun hon => ⟨{ s1 with mem := s1.mem }.setReg 0 1,
      by rw [e, hh, if_pos hon]; unfold sysvarWrite; rfl,
      ⟨by rw [e1]; rfl, e3, fun h => absurd rfl h⟩, Contract.within_result trivial 1 hs1⟩,
      fun hoff hdst => ?_⟩
    obtain ⟨d, off, hl, hw⟩ := hdst
    obtain ⟨m', hb⟩ := blit_some hl hw (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) 0
    have hwr : writeGuestSlice c.vm t.mem (t.getReg 4)
        (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = some m' := by
      unfold writeGuestSlice
      rw [if_neg (by rw [hsz]; decide), if_neg (by rw [hsz]; decide), hsz]
      exact hb
    have hcont : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS t =
        .cont ({ s1 with mem := m' }.setReg 0 0) := by
      rw [e, hh, if_neg (by rw [hoff]; decide)]
      unfold sysvarWrite
      rw [hm, hwr]
    have hrw := (write_rewrites hwr).1
    rw [hsz] at hrw
    refine ⟨_, hcont, ⟨by rw [e1]; rfl, e3, fun hn => ?_⟩, Contract.within_write hs1 hrw⟩
    obtain ⟨d', off', hl', hby⟩ := (write_rewrites hwr).2 hn
    exact ⟨d', off', hl', fun j hj => by simpa [VmState.setReg] using hby j hj⟩
  · -- sol_try_find_program_address: one charge, the address at `r4`, then the bump at `r5`
    have e : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t =
        handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t := rfl
    have hin : pdaInputs c t 15 = some (seeds, pid) := by
      unfold pdaInputs
      rw [if_neg ?_]
      · exact hrd
      by_cases hz : t.getReg 2 = 0
      · simp [hz]
      · obtain ⟨off, hf, hal8⟩ := hdesc hz
        simp [hostAligned, hostOffset_of_fixed hf, hal8]
    have hk : k < 255 := pdaFind_lt hfind
    have hcu64 : (pdaUnits * (k.toUInt64 + 1)).toNat = pdaUnits.toNat * (k + 1) := by
      have hkn : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)
      rw [UInt64.toNat_mul, UInt64.toNat_add, hkn]
      show 1500 * ((k + 1) % 2 ^ 64) % 2 ^ 64 = 1500 * (k + 1)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s1, hs1⟩ := consume_isSome (c := pdaUnits * (k.toUInt64 + 1)) hc (by rw [hcu64]; exact hcost)
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hm : s1.mem = t.mem := by rw [e1]
    obtain ⟨d, off, hl, hw⟩ := hout
    obtain ⟨m1, hb1⟩ := blit_some hl hw h 0
    have hwr1 : writeGuestSlice c.vm t.mem (t.getReg 4) h = some m1 := by
      unfold writeGuestSlice
      rw [if_neg (by rw [hsz]; decide), if_neg (by rw [hsz]; decide), hsz]
      exact hb1
    have hrw1 := (write_rewrites hwr1).1
    rw [hsz] at hrw1
    have hw1 : Contract.Within (Contract.writes c.vm t (t.getReg 4) 32) t { s1 with mem := m1 } :=
      Contract.within_mem hs1 hrw1
    obtain ⟨db, ob, hlb, hwb⟩ := hbump
    have hlb' : locateWrite c.vm m1 (t.getReg 5) 1 = some (db, ob) := by
      rw [within_locate hw1]; exact hlb
    have hwb' : (db.region m1).writable = true := by
      rw [within_writable hw1 db]; exact hwb
    obtain ⟨m2, hb2⟩ := blit_some hlb' hwb' (ByteArray.mk #[(255 - k).toUInt8]) 0
    have hb1sz : (ByteArray.mk #[(255 - k).toUInt8]).size = 1 := rfl
    have hwr2 : writeGuestSlice c.vm m1 (t.getReg 5) (ByteArray.mk #[(255 - k).toUInt8]) = some m2 := by
      unfold writeGuestSlice
      rw [if_neg (by rw [hb1sz]; decide), if_neg (by rw [hb1sz]; decide), hb1sz]
      exact hb2
    have hcont : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t =
        .cont ({ ({ s1 with mem := m1 } : VmState) with mem := m2 }.setReg 0 0) := by
      rw [e]
      unfold handlePdaSyscall
      rw [if_neg (by decide), if_pos (by decide), hin]
      dsimp only
      rw [hfind]
      dsimp only
      rw [hs1]
      dsimp only
      rw [hm, hap]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hwr1]
      dsimp only
      unfold sysvarWrite
      rw [hwr2]
    have hrw2 := (write_rewrites hwr2).1
    refine ⟨_, hcont, by rw [e1]; rfl, ?_, { s1 with mem := m1 }, by rw [e1]; rfl, hw1, ?_,
      Contract.within_write_last hrw2, ?_⟩
    · show s1.cu.toInt = _
      rw [e3, hcu64]
    · obtain ⟨d', off', hl', hby⟩ := (write_rewrites hwr1).2 (by rw [hsz]; decide)
      rw [hsz] at hl' hby
      exact ⟨d', off', hl', hby⟩
    · obtain ⟨d', off', hl', hby⟩ := (write_rewrites hwr2).2 (by rw [hb1sz]; decide)
      rw [hb1sz] at hl' hby
      have hb0 : (ByteArray.mk #[(255 - k).toUInt8]).get! 0 = (255 - k).toUInt8 := rfl
      have h0 := hby 0 (by decide)
      rw [hb0, Nat.add_zero] at h0
      exact ⟨d', off', hl', h0⟩
  · -- sol_log_pubkey
    obtain ⟨buf, o, hr⟩ := hrd
    obtain ⟨s1, hs1⟩ := consume_isSome (c := 100) hc hcost
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hm : s1.mem = t.mem := by rw [e1]
    have e : solanaBuiltinSyscallHandler c SYS_SOL_LOG_PUBKEY t =
        match consumeCu t 100 with
        | none => .halt .syscallAbort { t with cu := 0 }
        | some s1 =>
          match resolveReadSlice c.vm s1.mem (t.getReg 1) 32 with
          | none => .halt .syscallAbort s1
          | some _ => .cont (s1.setReg 0 0) := rfl
    refine ⟨s1.setReg 0 0, by rw [e, hs1]; dsimp only; rw [hm, hr], ?_, ?_⟩
    · rw [e1]; rfl
    · simpa [VmState.setReg] using e3
  · -- sol_log_data
    have hN : (t.getReg 2).toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp hmax
    have e : solanaBuiltinSyscallHandler c SYS_SOL_LOG_DATA t =
        match consumeCu t 100 with
        | none => .halt .syscallAbort { t with cu := 0 }
        | some st1 =>
          if t.getReg 2 > MAX_LOG_DATA_SLICES then .halt .syscallAbort st1
          else
            match resolveReadSlice c.vm st1.mem (t.getReg 1) (t.getReg 2 * 16) with
            | none => .halt .syscallAbort st1
            | some (descs, dOff) =>
              if !hostAligned c st1.mem (t.getReg 1) (t.getReg 2 * 16) 8 then .halt .syscallAbort st1
              else
                match logDataSumLengths descs dOff (t.getReg 2).toNat 0 0 with
                | none => .halt .syscallAbort { st1 with cu := 0 }
                | some totalBytes =>
                  if totalBytes > 0xFFFFFFFFFFFFFFFF - t.getReg 2 * 100 then
                    .halt .syscallAbort { st1 with cu := 0 }
                  else
                    match consumeCu st1 (t.getReg 2 * 100 + totalBytes) with
                    | none => .halt .syscallAbort { st1 with cu := 0 }
                    | some st2 =>
                      if !logDataValidateSlices c.vm st2.mem descs dOff (t.getReg 2).toNat 0 then
                        .halt .syscallAbort st2
                      else .cont (st2.setReg 0 0) := rfl
    obtain ⟨s1, hs1⟩ := consume_isSome (c := 100) hc (by push_cast at hcost ⊢; omega)
    obtain ⟨e1, hp1, e3⟩ := Contract.consume_some hs1
    replace e3 : s1.cu.toInt = t.cu.toInt - 100 := by simpa using e3
    have hm : s1.mem = t.mem := by rw [e1]
    have hsum := logDataSumLengths_eq D dOff (t.getReg 2).toNat 0 0
      (by show 0 + descLenSum D dOff (t.getReg 2).toNat 0 < 2 ^ 64; omega)
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at hsum
    generalize hT : descLenSum D dOff (t.getReg 2).toNat 0 = T at hsum hfits hcost
    have hTn : (UInt64.ofNat T).toNat = T := UInt64.toNat_ofNat_of_lt' (by show T < 2 ^ 64; omega)
    have hbase : (t.getReg 2 * 100).toNat = 100 * (t.getReg 2).toNat := by
      rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcl1 : Contract.Clean s1 := Int64.le_iff_toInt_le.mpr hp1
    have hc2 : ((t.getReg 2 * 100 + UInt64.ofNat T).toNat : Int) ≤ s1.cu.toInt := by
      rw [UInt64.toNat_add, hbase, hTn, Nat.mod_eq_of_lt (by omega), e3]
      push_cast at hcost ⊢
      omega
    obtain ⟨s2, hs2⟩ := consume_isSome hcl1 hc2
    obtain ⟨e1', -, e3'⟩ := Contract.consume_some hs2
    have hm2 : s2.mem = t.mem := by rw [e1', hm]
    have hval := logDataValidate_true c.vm t.mem D dOff (t.getReg 2).toNat 0
      (fun j hj hz => by simpa using hread j hj (by simpa using hz))
    have halign : hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true := by
      by_cases hz : t.getReg 2 = 0
      · simp [hostAligned, hz]
      · obtain ⟨off, hf, h8⟩ := hdesc hz
        simp [hostAligned, hostOffset_of_fixed hf, h8]
    have hov : ¬ (UInt64.ofNat T > 0xFFFFFFFFFFFFFFFF - t.getReg 2 * 100) := by
      intro h'
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hTn, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [hbase]; simp; omega)), hbase] at h'
      simp at h'; omega
    refine ⟨s2.setReg 0 0, ?_, ?_, ?_⟩
    · rw [e, hs1]
      try dsimp only
      rw [if_neg (UInt64.not_lt.mpr hmax), hm, hres]
      try dsimp only
      rw [halign]
      try dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hsum]
      try dsimp only
      rw [if_neg hov, hs2]
      try dsimp only
      rw [hm2, hval]
      rfl
    · rw [e1', e1]; rfl
    · show s2.cu.toInt = _
      rw [e3', e3, UInt64.toNat_add, hbase, hTn, Nat.mod_eq_of_lt (by omega)]
      push_cast
      omega


/-- trjitt's built-in handler meets every rule the executor has, serving its configuration's
sysvar table, for a program not of the deprecated loader. -/
theorem sys_ok_builtin (c : SyscallCfg) (hal : c.checkAligned = true) :
    SysOk c.vm c.sysvars c.stackHeight c.crypto (solanaBuiltinSyscallHandler c) :=
  sys_ok_builtin_on allKeys c hal

#trjitt_verify_axioms step_sound
#trjitt_verify_axioms run_sound
#trjitt_verify_axioms sys_ok_builtin

end Trjitt.Decompile.Sym
