import Trjitt.Avx512CodecSound
import Trjitt.Backend.X64Simd8Emit

/-!
# The 8-lane backend's vector bytes decode to the operations it selected (`Trjitt.Avx512EmitSound`)

`Trjitt.Backend.Simd8Select` chooses lane operations (`LOp`, `MOp`), `Simd8SelectSound` and
`Simd8MemCtrlProofs` prove what they compute, and `Trjitt.Backend.X64Simd8Emit` writes bytes for
them. This module joins the last two with the decoder of `Trjitt.Avx512CodecSound`.

* `asLOp`, `asMOp` read a decoded instruction as the operation it performs: which operation, on which
  registers, under which mask, with a constant where the operand is an embedded broadcast from the
  constant pool.
* `emitLOps_decodes`, `emitMOps_decodes`: the emitter appends to the code exactly the bytes of a
  sequence of encodable instructions, those bytes decode to that sequence, and read as operations
  it is the selected list.
* `emitLOps_run`: so the decoded instructions compute in every active lane what the selected list
  does. In unified mode masked operations are emitted without a mask; there every running lane is
  active.

Byte swaps (`LOp.bswap`) are two instructions and a table in memory, and are not covered. Neither
are the scalar instructions around the vector code, branches between blocks, and the runtime.
-/

namespace Trjitt.Avx512EmitSound
open Trjitt.Emit.X64Avx512Encoder Trjitt.Avx512CodecSound
open Trjitt.Backend.Simd8Select Trjitt.Backend.X64Simd8Emit

deriving instance DecidableEq for Mem

/-! ## 1. Reading instructions as operations -/

/-- The operation of a two-operand vector instruction. -/
def ETag.asBin : ETag → Option LBin
  | .vpaddq => some .add | .vpsubq => some .sub | .vpmullq => some .mullq
  | .vpmuludq => some .muludq | .vpandq => some .and | .vporq => some .or | .vpxorq => some .xor
  | .vpsllvq => some .sllv | .vpsrlvq => some .srlv | .vpsravq => some .srav
  | _ => none

def ETag.asSh : ETag → Option LSh
  | .vpsllqI => some .sll | .vpsrlqI => some .srl | .vpsraqI => some .sra
  | _ => none

/-- The lane operation an instruction performs. `const m` is the quadword at `m`, which an
embedded broadcast or `vpbroadcastq` gives to every lane. -/
def asLOp (const : Mem → UInt64) (i : EInsn) : Option LOp :=
  if i.z then none
  else
    match ETag.asBin i.tag, ETag.asSh i.tag, i.rm with
    | some op, _, .reg r => some (.bin op i.reg i.v (.reg r) (i.k != 0))
    | some op, _, .mem m true => some (.bin op i.reg i.v (.const (const m)) (i.k != 0))
    | none, some op, .reg r => some (.sh op i.v r i.imm (i.k != 0))
    | none, none, .reg r =>
      if i.tag = .vmovdqa64Ld then some (.mov i.reg (.reg r) (i.k != 0)) else none
    | none, none, .mem m false =>
      if i.tag = .vpbroadcastq then some (.mov i.reg (.const (const m)) (i.k != 0)) else none
    | _, _, _ => none

/-- The operation on the arena line at `line` an instruction performs. -/
def asMOp (const : Mem → UInt64) (line : Mem) (i : EInsn) : Option MOp :=
  match i.tag, i.rm with
  | .vmovdqa64Ld, .mem m false =>
    if i.z = false ∧ m = line then some (.load i.reg (i.k != 0)) else none
  | .vmovdqa64St, .mem m false =>
    if i.z = false ∧ m = line then some (.store i.reg (i.k != 0)) else none
  | .vpandq, .mem m false =>
    if i.z = false ∧ m = line then some (.loadAnd i.reg i.v (i.k != 0)) else none
  | .vpsrlqI, .mem m false =>
    if i.z = false ∧ m = line then some (.loadShr i.v i.imm (i.k != 0)) else none
  | .vpternlogq, .reg r =>
    if i.z = false ∧ i.imm = 0xD8 then some (.blend i.reg i.v r (i.k != 0)) else none
  | .vpsllqX, .reg r => if i.z = false ∧ i.k = 0 ∧ r = zT3 then some (.cntShl i.reg i.v) else none
  | .vpsrlqX, .reg r => if i.z = false ∧ i.k = 0 ∧ r = zT3 then some (.cntShr i.reg i.v) else none
  | _, _ => (asLOp const i).map .lane

/-- The operation as the block version performs it: unmasked in a unified block. -/
def inMode (m : Mode) : LOp → LOp
  | .bin op d a b k => .bin op d a b (k && !m.uni)
  | .sh op d a n k => .sh op d a n (k && !m.uni)
  | .mov d b k => .mov d b (k && !m.uni)
  | .bswap n d a k => .bswap n d a (k && !m.uni)

def inModeM (m : Mode) : MOp → MOp
  | .load d k => .load d (k && !m.uni)
  | .loadAnd d a k => .loadAnd d a (k && !m.uni)
  | .loadShr d n k => .loadShr d n (k && !m.uni)
  | .store s k => .store s (k && !m.uni)
  | .blend d a b k => .blend d a b (k && !m.uni)
  | .cntShl d a => .cntShl d a
  | .cntShr d a => .cntShr d a
  | .lane op => .lane (inMode m op)

/-- Operands an instruction can name, and not a byte swap. -/
def LOpOk : LOp → Prop
  | .bin _ d a (.reg z) _ => d < 32 ∧ a < 32 ∧ z < 32
  | .bin _ d a (.const _) _ => d < 32 ∧ a < 32
  | .sh _ d a n _ => d < 32 ∧ a < 32 ∧ n < 256
  | .mov d (.reg z) _ => d < 32 ∧ z < 32
  | .mov d (.const _) _ => d < 32
  | .bswap .. => False

def MOpOk : MOp → Prop
  | .load d _ => d < 32
  | .loadAnd d a _ => d < 32 ∧ a < 32
  | .loadShr d n _ => d < 32 ∧ n < 256
  | .store s _ => s < 32
  | .blend d a b _ => d < 32 ∧ a < 32 ∧ b < 32
  | .cntShl d a => d < 32 ∧ a < 32
  | .cntShr d a => d < 32 ∧ a < 32
  | .lane op => LOpOk op

/-! ## 2. The constant pool -/

/-- The pool's index is right about what it lists. -/
def PoolOk (s : St) : Prop := ∀ v i, s.poolIx.get? v = some i → s.pool[i]? = some v

/-- `const` reads the pool at `r15`. -/
def ReadsPool (pool : Array UInt64) (const : Mem → UInt64) : Prop :=
  ∀ (i : Nat) (v : UInt64), pool[i]? = some v → const { base := R15, disp := Int.ofNat (8 * i) } = v

/-- What the emitter keeps of the pool: its entries stay where they are. -/
def Extends (a b : Array UInt64) : Prop :=
  ∀ (i : Nat) (v : UInt64), a[i]? = some v → b[i]? = some v

theorem Extends.trans {a b c : Array UInt64} (h : Extends a b) (h' : Extends b c) : Extends a c :=
  fun i v hi => h' i v (h i v hi)

theorem Extends.size {a b : Array UInt64} (h : Extends a b) : a.size ≤ b.size := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · omega
  · have := h (a.size - 1) a[a.size - 1] (Array.getElem?_eq_getElem (by omega))
    have := (Array.getElem?_eq_some_iff.mp this).1
    omega

theorem poolMem_spec (v : UInt64) (s : St) (hs : PoolOk s) :
    ∃ i, ((poolMem v).run s).1 = { base := R15, disp := Int.ofNat (8 * i) } ∧
      ((poolMem v).run s).2.pool[i]? = some v ∧
      ((poolMem v).run s).2.cb = s.cb ∧ PoolOk ((poolMem v).run s).2 ∧
      Extends s.pool ((poolMem v).run s).2.pool := by
  unfold poolMem
  cases h : s.poolIx.get? v with
  | some i =>
    simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, h]
    exact ⟨i, by trivial, hs v i h, by trivial, hs, fun _ _ h => h⟩
  | none =>
    simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, h]
    refine ⟨s.pool.size, by trivial, by simp, by trivial, fun w i hw => ?_, fun i w hi => ?_⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
      split at hw
      · rename_i he
        cases hw
        simp [eq_of_beq he]
      · have := hs w i (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)
        have hlt := (Array.getElem?_eq_some_iff.mp this).1
        simp only [Array.getElem?_push]
        rw [ite_eq_right (by omega)]
        exact this
    · have hlt := (Array.getElem?_eq_some_iff.mp hi).1
      simp only [Array.getElem?_push]
      rw [ite_eq_right (by omega)]
      exact hi

theorem raw_run (f : ByteArray → ByteArray) (s : St) :
    ((raw f).run s).2.cb.bytes = f s.cb.bytes ∧ ((raw f).run s).2.pool = s.pool ∧
      ((raw f).run s).2.poolIx = s.poolIx := ⟨rfl, rfl, rfl⟩

/-! ## 3. One operation -/

/-- What emitting one operation does to the state: one encodable instruction is appended, read by
`rd` as `want`. -/
def Emits (f : M Unit) (s : St) (rd : (Mem → UInt64) → EInsn → Prop) : Prop :=
  ∃ i : EInsn, ((f.run s).2.pool.size < 2 ^ 28 → i.Wf) ∧
    (f.run s).2.cb.bytes = i.push s.cb.bytes ∧ PoolOk (f.run s).2 ∧
    Extends s.pool (f.run s).2.pool ∧
    ∀ const, ReadsPool (f.run s).2.pool const → rd const i

theorem emits_raw (f : ByteArray → ByteArray) (s : St) (hs : PoolOk s) (i : EInsn) (hwf : i.Wf)
    (rd : (Mem → UInt64) → EInsn → Prop) (hf : ∀ b, f b = i.push b)
    (hrd : ∀ const, rd const i) :
    Emits (raw f) s rd :=
  ⟨i, fun _ => hwf, hf _, hs, fun _ _ h => h, fun const _ => hrd const⟩

theorem emits_pool (v : UInt64) (f : Mem → ByteArray → ByteArray) (s : St) (hs : PoolOk s)
    (i : Mem → EInsn) (hwf : ∀ m, MemWf false m → (i m).Wf)
    (rd : (Mem → UInt64) → EInsn → Prop)
    (hf : ∀ m b, f m b = (i m).push b) (hrd : ∀ const m, const m = v → rd const (i m)) :
    Emits (do let m ← poolMem v; raw (f m)) s rd := by
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := poolMem_spec v s hs
  have e : (do let m ← poolMem v; raw (f m) : M Unit).run s =
      (raw (f ((poolMem v).run s).1)).run ((poolMem v).run s).2 := rfl
  refine ⟨i { base := R15, disp := Int.ofNat (8 * n) }, fun hsz => hwf _ ?_, ?_, ?_, ?_,
    fun const hc => hrd const _ (hc n v (by rw [e]; exact h2))⟩
  · rw [e] at hsz
    have hsz' : ((poolMem v).run s).2.pool.size < 2 ^ 28 := hsz
    have hlt := (Array.getElem?_eq_some_iff.mp h2).1
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> simp only [R15, Int.ofNat_eq_natCast] <;> omega
  · rw [e, (raw_run _ _).1, h1, h3]; exact hf _ _
  · rw [e]; exact h4
  · rw [e]; exact h5

/-- The instruction of a two-operand operation. -/
def binTag : LBin → ETag
  | .add => .vpaddq | .sub => .vpsubq | .mullq => .vpmullq | .muludq => .vpmuludq
  | .and => .vpandq | .or => .vporq | .xor => .vpxorq
  | .sllv => .vpsllvq | .srlv => .vpsrlvq | .srav => .vpsravq

def shTag : LSh → ETag
  | .sll => .vpsllqI | .srl => .vpsrlqI | .sra => .vpsraqI

def shExt : LSh → Nat
  | .sll => Op.extSll | .srl => Op.extSrl | .sra => Op.extSra

theorem kOf_lt (m : Mode) (b : Bool) : (if b then m.k else 0) < 8 := by
  unfold Mode.k; cases b <;> cases m.uni <;> decide

theorem kOf_ne (m : Mode) (b : Bool) : ((if b then m.k else 0) != 0) = (b && !m.uni) := by
  unfold Mode.k; cases b <;> cases m.uni <;> rfl

/-- **One lane operation is one instruction, and it is that operation.** -/
theorem emitLOp_emits (m : Mode) (op : LOp) (s : St) (hs : PoolOk s) (hop : LOpOk op) :
    Emits (emitLOp m op) s (fun const i => asLOp const i = some (inMode m op)) := by
  cases op with
  | bin op d a b msk =>
    cases b with
    | reg z =>
      obtain ⟨h1, h2, h3⟩ := hop
      refine emits_raw _ s hs
        { tag := binTag op, reg := d, v := a, rm := .reg z, k := if msk then m.k else 0 } ?_ _ ?_ ?_
      · have hk := kOf_lt m msk
        generalize (if msk then m.k else 0) = k at hk
        cases op <;> simp [EInsn.Wf, binTag, ETag.form, RegKind.Ok, RmWf, h1, h2, h3, hk]
      · intro b; cases op <;> rfl
      · intro const
        have hk := kOf_ne m msk
        generalize (if msk then m.k else 0) = k at hk
        cases op <;> simp [asLOp, binTag, ETag.asBin, inMode, hk]
    | const c =>
      obtain ⟨h1, h2⟩ := hop
      refine emits_pool c
        (fun mem b => evexRM (binEvex op) b d a mem (if msk then m.k else 0) false true)
        s hs (fun mem => { tag := binTag op, reg := d, v := a, rm := .mem mem true,
                           k := if msk then m.k else 0 }) ?_ _ ?_ ?_
      · intro mem hm
        have hk := kOf_lt m msk
        generalize (if msk then m.k else 0) = k at hk
        cases op <;> simp [EInsn.Wf, binTag, ETag.form, RegKind.Ok, RmWf, h1, h2, hm, hk]
      · intro mem b; cases op <;> rfl
      · intro const mem hc
        have hk := kOf_ne m msk
        generalize (if msk then m.k else 0) = k at hk
        cases op <;> simp [asLOp, binTag, ETag.asBin, inMode, hk, hc]
  | sh op d a n msk =>
    obtain ⟨h1, h2, h3⟩ := hop
    have hk := kOf_lt m msk
    have hne := kOf_ne m msk
    have key : emitLOp m (.sh op d a n msk) = raw (fun b =>
        EInsn.push b { tag := shTag op, reg := shExt op, v := d, rm := .reg a, imm := n,
                       k := if msk then m.k else 0 }) := by
      cases op <;> rfl
    rw [key]
    generalize (if msk then m.k else 0) = k at hk hne
    refine emits_raw _ s hs _ ?_ _ (fun _ => rfl) ?_
    · cases op <;> simp [EInsn.Wf, shTag, shExt, ETag.form, RegKind.Ok, RmWf, h1, h2, h3, hk]
    · intro const
      cases op <;> simp [asLOp, shTag, ETag.asBin, ETag.asSh, inMode, hne]
  | mov d b msk =>
    have hk := kOf_lt m msk
    have hne := kOf_ne m msk
    cases b with
    | reg z =>
      obtain ⟨h1, h2⟩ := hop
      refine emits_raw _ s hs
        { tag := .vmovdqa64Ld, reg := d, rm := .reg z, k := if msk then m.k else 0 } ?_ _
        (fun _ => rfl) ?_
      · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, hk]
      · intro const; simp [asLOp, ETag.asBin, ETag.asSh, inMode, hne]
    | const c =>
      have h1 : d < 32 := hop
      refine emits_pool c (fun mem b => evexRM Op.vpbroadcastq b d 0 mem (if msk then m.k else 0))
        s hs (fun mem => { tag := .vpbroadcastq, reg := d, rm := .mem mem false,
                           k := if msk then m.k else 0 }) ?_ _ (fun _ _ => rfl) ?_
      · intro mem hm; simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, hm, hk]
      · intro const mem hc; simp [asLOp, ETag.asBin, ETag.asSh, inMode, hne, hc]
  | bswap => exact hop.elim

/-- **One operation on an arena line is one instruction, and it is that operation.** -/
theorem emitMOp_emits (m : Mode) (line : Mem) (hl : MemWf false line) (op : MOp) (s : St)
    (hs : PoolOk s) (hop : MOpOk op) :
    Emits (emitMOp m line op) s (fun const i => asMOp const line i = some (inModeM m op)) := by
  cases op with
  | load d msk =>
    have h1 : d < 32 := hop
    refine emits_raw _ s hs
      { tag := .vmovdqa64Ld, reg := d, rm := .mem line false,
        k := if msk then m.k else 0 } ?_ _ (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, hl, kOf_lt m msk]
    · intro const; simp [asMOp, inModeM, kOf_ne m msk]
  | store d msk =>
    have h1 : d < 32 := hop
    refine emits_raw _ s hs
      { tag := .vmovdqa64St, reg := d, rm := .mem line false,
        k := if msk then m.k else 0 } ?_ _ (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, hl, kOf_lt m msk]
    · intro const; simp [asMOp, inModeM, kOf_ne m msk]
  | loadAnd d a msk =>
    obtain ⟨h1, h2⟩ := hop
    refine emits_raw _ s hs
      { tag := .vpandq, reg := d, v := a, rm := .mem line false,
        k := if msk then m.k else 0 } ?_ _ (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, hl, kOf_lt m msk]
    · intro const; simp [asMOp, inModeM, kOf_ne m msk]
  | loadShr d n msk =>
    obtain ⟨h1, h2⟩ := hop
    refine emits_raw _ s hs
      { tag := .vpsrlqI, reg := Op.extSrl, v := d, rm := .mem line false,
        imm := n, k := if msk then m.k else 0 } ?_ _ (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, hl, kOf_lt m msk]
    · intro const; simp [asMOp, inModeM, kOf_ne m msk]
  | blend d a b msk =>
    obtain ⟨h1, h2, h3⟩ := hop
    refine emits_raw _ s hs
      { tag := .vpternlogq, reg := d, v := a, rm := .reg b, imm := 0xD8,
        k := if msk then m.k else 0 } ?_ _ (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, h3, kOf_lt m msk]
    · intro const; simp [asMOp, inModeM, kOf_ne m msk]
  | cntShl d a =>
    obtain ⟨h1, h2⟩ := hop
    refine emits_raw _ s hs { tag := .vpsllqX, reg := d, v := a, rm := .reg zT3 } ?_ _
      (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, zT3]
    · intro const; simp [asMOp, inModeM]
  | cntShr d a =>
    obtain ⟨h1, h2⟩ := hop
    refine emits_raw _ s hs { tag := .vpsrlqX, reg := d, v := a, rm := .reg zT3 } ?_ _
      (fun _ => rfl) ?_
    · simp [EInsn.Wf, ETag.form, RegKind.Ok, RmWf, h1, h2, zT3]
    · intro const; simp [asMOp, inModeM]
  | lane op =>
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := emitLOp_emits m op s hs hop
    refine ⟨i, h1, h2, h3, h4, fun const hc => ?_⟩
    have h : asLOp const i = some (inMode m op) := h5 const hc
    show asMOp const line i = some (inModeM m (.lane op))
    have hr : (asLOp const i).map MOp.lane = some (inModeM m (.lane op)) := by rw [h]; rfl
    unfold asMOp
    split <;> try exact hr
    all_goals
      rename_i ht hrm
      simp [asLOp, ht, hrm, ETag.asBin, ETag.asSh] at h

/-! ## 4. Lists of operations -/

/-- Emitting a list whose operations are one instruction each. -/
theorem emits_list {α γ : Type} (emit : α → M Unit) (ok : α → Prop)
    (rd : (Mem → UInt64) → EInsn → γ) (want : α → γ)
    (h1 : ∀ a s, PoolOk s → ok a → Emits (emit a) s (fun const i => rd const i = want a)) :
    ∀ (ops : List α) (s : St), PoolOk s → (∀ a ∈ ops, ok a) →
    ∃ prog : List EInsn, (((ops.forM emit).run s).2.pool.size < 2 ^ 28 → ∀ i ∈ prog, i.Wf) ∧
      ((ops.forM emit).run s).2.cb.bytes = (prog.map Insn.evex).foldl Insn.push s.cb.bytes ∧
      PoolOk ((ops.forM emit).run s).2 ∧ Extends s.pool ((ops.forM emit).run s).2.pool ∧
      ∀ const, ReadsPool ((ops.forM emit).run s).2.pool const →
        prog.map (rd const) = ops.map want := by
  intro ops
  induction ops with
  | nil =>
    intro s hs _
    exact ⟨[], fun _ i hi => by simp at hi, rfl, hs, fun _ _ h => h, fun _ _ => rfl⟩
  | cons a ops ih =>
    intro s hs hok
    obtain ⟨i, w1, b1, p1, e1, r1⟩ := h1 a s hs (hok a (List.mem_cons_self ..))
    obtain ⟨prog, w2, b2, p2, e2, r2⟩ := ih ((emit a).run s).2 p1
      (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    have e : ((a :: ops).forM emit).run s = (ops.forM emit).run ((emit a).run s).2 := rfl
    rw [e]
    refine ⟨i :: prog, fun hsz j hj => ?_, ?_, p2, e1.trans e2, fun const hc => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact w1 (Nat.lt_of_le_of_lt e2.size hsz)
      · exact w2 hsz j hj
    · rw [b2, b1]; rfl
    · rw [List.map_cons, List.map_cons, r1 const fun i v hi => hc i v (e2 i v hi), r2 const hc]

/-- The bytes a list of operations appends, and the instructions they decode to. `rd` reads an
instruction as an operation. -/
theorem decodes_of_emits {α γ : Type} (emit : α → M Unit) (ok : α → Prop)
    (rd : (Mem → UInt64) → EInsn → γ) (want : α → γ)
    (h1 : ∀ a s, PoolOk s → ok a → Emits (emit a) s (fun const i => rd const i = want a))
    (ops : List α) (s : St) (hs : PoolOk s) (hok : ∀ a ∈ ops, ok a)
    (hsz : ((ops.forM emit).run s).2.pool.size < 2 ^ 28) :
    ∃ (code : ByteArray) (prog : List EInsn),
      ((ops.forM emit).run s).2.cb.bytes = s.cb.bytes ++ code ∧
      decodeEvexStream code = some (prog.map .evex) ∧
      PoolOk ((ops.forM emit).run s).2 ∧
      ∀ const, ReadsPool ((ops.forM emit).run s).2.pool const →
        prog.map (rd const) = ops.map want := by
  obtain ⟨prog, w, b, p, _, r⟩ := emits_list emit ok rd want h1 ops s hs hok
  have hwf : ∀ i ∈ prog.map Insn.evex, i.Wf := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact w hsz j hj
  exact ⟨_, prog, by rw [b, foldl_push_eq_append _ hwf], decodeStream_encodeStream _ hwf, p, r⟩

/-- **The emitted bytes decode to the selected operations.** `emitLOps` appends code that the
decoder reads as one instruction per operation, each performing that operation: the selected
opcode, on the selected registers, under the mask of the block version, with each constant read
from the pool the image carries. -/
theorem emitLOps_decodes (m : Mode) (ops : List LOp) (s : St) (hs : PoolOk s)
    (hok : ∀ op ∈ ops, LOpOk op) (hsz : ((emitLOps m ops).run s).2.pool.size < 2 ^ 28) :
    ∃ (code : ByteArray) (prog : List EInsn),
      ((emitLOps m ops).run s).2.cb.bytes = s.cb.bytes ++ code ∧
      decodeEvexStream code = some (prog.map .evex) ∧
      PoolOk ((emitLOps m ops).run s).2 ∧
      ∀ const, ReadsPool ((emitLOps m ops).run s).2.pool const →
        prog.map (asLOp const) = ops.map fun op => some (inMode m op) :=
  decodes_of_emits (emitLOp m) LOpOk asLOp (fun op => some (inMode m op))
    (fun op s hs h => emitLOp_emits m op s hs h) ops s hs hok hsz

/-- The same for the operations of a memory access on the arena line at `line`. -/
theorem emitMOps_decodes (m : Mode) (line : Mem) (hl : MemWf false line) (ops : List MOp) (s : St)
    (hs : PoolOk s) (hok : ∀ op ∈ ops, MOpOk op)
    (hsz : ((emitMOps m line ops).run s).2.pool.size < 2 ^ 28) :
    ∃ (code : ByteArray) (prog : List EInsn),
      ((emitMOps m line ops).run s).2.cb.bytes = s.cb.bytes ++ code ∧
      decodeEvexStream code = some (prog.map .evex) ∧
      PoolOk ((emitMOps m line ops).run s).2 ∧
      ∀ const, ReadsPool ((emitMOps m line ops).run s).2.pool const →
        prog.map (asMOp const line) = ops.map fun op => some (inModeM m op) :=
  decodes_of_emits (emitMOp m line) MOpOk (fun const i => asMOp const line i)
    (fun op => some (inModeM m op))
    (fun op s hs h => emitMOp_emits m line hl op s hs h) ops s hs hok hsz

/-! ## 5. What the decoded instructions compute -/

/-- Run decoded instructions in one lane, each as the operation it is read as. -/
def runE (const : Mem → UInt64) (act : Bool) : Lane → List EInsn → Option Lane
  | st, [] => some st
  | st, i :: is =>
    match asLOp const i with
    | some op => runE const act (op.eval act st) is
    | none => none

/-- Dropping the mask changes nothing in an active lane. -/
theorem inMode_eval (m : Mode) (act : Bool) (h : m.uni = true → act = true) (st : Lane) (op : LOp) :
    (inMode m op).eval act st = op.eval act st := by
  cases hu : m.uni with
  | false => cases op <;> simp [inMode, LOp.eval, hu]
  | true => cases op <;> simp [inMode, LOp.eval, hu, h hu]

/-- **The bytes compute what was selected.** The code `emitLOps` appends decodes, and its
instructions take each lane where the selected list takes it: every lane in split mode, where `act`
is the lane's bit in `k1`, and every running lane in unified mode. With `alu64Sel_active` and its
companions in `Simd8SelectSound`, that is what the sBPF instruction does. -/
theorem emitLOps_run (m : Mode) (ops : List LOp) (s : St) (hs : PoolOk s)
    (hok : ∀ op ∈ ops, LOpOk op) (hsz : ((emitLOps m ops).run s).2.pool.size < 2 ^ 28) :
    ∃ (code : ByteArray) (prog : List EInsn),
      ((emitLOps m ops).run s).2.cb.bytes = s.cb.bytes ++ code ∧
      decodeEvexStream code = some (prog.map .evex) ∧
      ∀ const, ReadsPool ((emitLOps m ops).run s).2.pool const →
        ∀ act, (m.uni = true → act = true) →
          ∀ st, runE const act st prog = some (run act st ops) := by
  obtain ⟨code, prog, h1, h2, hp, h3⟩ := emitLOps_decodes m ops s hs hok hsz
  refine ⟨code, prog, h1, h2, fun const hc act hact st => ?_⟩
  have h := h3 const hc
  clear h1 h2 h3 hsz hok hc hp hs
  induction ops generalizing prog st with
  | nil =>
    rw [List.map_nil, List.map_eq_nil_iff] at h
    subst h; rfl
  | cons op ops ih =>
    cases prog with
    | nil => cases h
    | cons i prog =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      simp only [runE, h.1, inMode_eval m act hact]
      exact ih prog _ h.2

/-- The empty state's pool is consistent, so the theorems apply from the start of a compilation. -/
theorem poolOk_init (cb : _) (labels : Array UInt32) : PoolOk { cb, labels } := by
  intro v i h
  simp at h

/-- `r3 += r4` and `r3 <<= 5` in split mode: `vpaddq zmm3 {k1}, zmm3, zmm4` and
`vpsllq zmm3 {k1}, zmm3, 5`. -/
theorem sample_bytes :
    ((emitLOps { uni := false } [.bin .add 3 3 (.reg 4) true, .sh .sll 3 3 5 true]).run
      {}).2.cb.bytes.data.toList =
      [0x62, 0xF1, 0xE5, 0x49, 0xD4, 0xDC, 0x62, 0xF1, 0xE5, 0x49, 0x73, 0xF3, 0x05] := by
  decide +kernel

#trjitt_verify_axioms poolMem_spec
#trjitt_verify_axioms emitLOp_emits
#trjitt_verify_axioms emitMOp_emits
#trjitt_verify_axioms emitLOps_decodes
#trjitt_verify_axioms emitMOps_decodes
#trjitt_verify_axioms emitLOps_run
#trjitt_verify_axioms poolOk_init
#trjitt_verify_axioms sample_bytes

end Trjitt.Avx512EmitSound
