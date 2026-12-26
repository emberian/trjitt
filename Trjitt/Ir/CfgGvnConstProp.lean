-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.TargetIrWfPasses

/-!
# Extended basic block value numbering

The RPO walker forwards a table along proven single-predecessor edges. A
value number denotes an immutable value, even after its defining register is
overwritten. Each register carries its current number and the expression
which produced it. The eleven registers are also the entire availability
set. Losing the last copy of a value retires the expression automatically.

The table is a little-endian slab of five words per register. It is private
to one path, with copy-on-write at forks. The interpretation of numbers and
its extension on assignment exist only in proofs.
-/

namespace Trjitt.Ir.CfgGvnConstProp

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.ArenaSlabs FusedPipeline

private abbrev Env := UInt64 → UInt64

private structure Key where
  kind : UInt64
  code : UInt64
  x : UInt64
  y : UInt64
  deriving Inhabited

private structure Cell where
  vn : UInt64
  key : Key
  deriving Inhabited

private structure Table where
  data : ByteArray
  next : UInt64
  deriving Inhabited

private def blank : Table := ⟨zeroByteArray 440, 257⟩
private def unknown : Key := ⟨0, 0, 0, 0⟩
@[inline] private def literal (v : UInt64) : Key := ⟨1, 0, v, 0⟩

@[inline] private def read (b : ByteArray) (r : Reg) : Cell :=
  let i := 40 * r.toNat
  let n := baReadU64LE b i
  if n == 0 then ⟨r.toUInt64 + 1, unknown⟩
  else ⟨n, baReadU64LE b (i+8), baReadU64LE b (i+16), baReadU64LE b (i+24), baReadU64LE b (i+32)⟩

@[inline] private def write (b : ByteArray) (r : Reg) (c : Cell) : ByteArray :=
  let i := 40 * r.toNat
  let b := baWriteU64LE b i c.vn
  let b := baWriteU64LE b (i+8) c.key.kind
  let b := baWriteU64LE b (i+16) c.key.code
  let b := baWriteU64LE b (i+24) c.key.x
  baWriteU64LE b (i+32) c.key.y

private theorem read_blank (r : Reg) :
    read blank.data r = ⟨r.toUInt64 + 1, unknown⟩ := by
  have hz (i : Nat) : baReadU64LE (zeroByteArray 440) i = 0 := by
    unfold baReadU64LE baReadU32LE
    simp [zeroByteArray_get!]
  simp [read, blank, hz]

private theorem write_size (b : ByteArray) (d : Reg) (c : Cell) :
    (write b d c).size = b.size := by simp only [write, baWriteU64LE_size]

private theorem read_write (b : ByteArray) (d : Reg) (c : Cell)
    (hs : b.size = 440) (hd : d.toNat < 11) (hc : c.vn ≠ 0) :
    read (write b d c) d = c := by
  unfold read write
  dsimp only
  simp (disch := first | omega | (simp only [baWriteU64LE_size, hs]; omega)) only [
    baReadU64LE_write_self, baReadU64LE_write_disjoint,
    beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte]

private theorem read_write_ne (b : ByteArray) (d r : Reg) (c : Cell) (h : r ≠ d) :
    read (write b d c) r = read b r := by
  have hn : r.toNat ≠ d.toNat := mt UInt8.toNat_inj.mp h
  unfold read write
  dsimp only
  simp (disch := omega) only [baReadU64LE_write_disjoint]

@[inline] private def alu (v : Version) (w : Bool) (a : AluOp) (imm : Bool)
    (x y : UInt64) : Option UInt64 :=
  if w then evalAlu32 v a imm x y else evalAlu64 v a imm x y

/-- The result includes the fault code. A rewrite must preserve both ways of trapping. -/
private def compute (v : Version) (w : Bool) (a : AluOp) (imm : Bool)
    (x y : UInt64) : Except UInt8 UInt64 :=
  match alu v w a imm x y with
  | some z => .ok z
  | none => .error (if w then divFaultKind32 a x y else divFaultKind64 a x y)

private def denote (v : Version) (e : Env) (k : Key) : Except UInt8 UInt64 :=
  let a := aluOpOfU8 k.code.toUInt8
  if k.kind = 1 then .ok k.x
  else if k.kind = 2 then compute v false a true (e k.x) k.y
  else if k.kind = 3 then compute v true a true (e k.x) k.y
  else if k.kind = 4 then compute v false a false (e k.x) (e k.y)
  else if k.kind = 5 then compute v true a false (e k.x) (e k.y)
  else .ok (evalEndian (endianOfU8 k.code.toUInt8) (e k.x))

private def Ext (n : UInt64) (e f : Env) : Prop := ∀ i, i < n → f i = e i

private def Means (v : Version) (n : UInt64) (e : Env) (k : Key) (x : UInt64) : Prop :=
  k.kind ≠ 0 → ∀ f, Ext n e f → denote v f k = .ok x

private structure Model (v : Version) (t : Table) (vm : VmState) (e : Env) : Prop where
  size : t.data.size = 440
  pos : 0 < t.next
  idPos : ∀ r, (read t.data r).vn ≠ 0
  bound : ∀ r, (read t.data r).vn < t.next
  val : ∀ r, e (read t.data r).vn = vm.getReg r
  key : ∀ r, Means v t.next e (read t.data r).key (vm.getReg r)

private def Holds (v : Version) (t : Table) (vm : VmState) := ∃ e, Model v t vm e

private theorem holds_blank (v : Version) (vm : VmState) : Holds v blank vm := by
  refine ⟨fun i => vm.getReg (i - 1).toUInt8, ?_⟩
  constructor
  · dsimp only [blank]
    exact zeroByteArray_size 440
  · change (0 : UInt64) < 257
    decide
  · intro r
    rw [read_blank]
    change r.toUInt64 + 1 ≠ 0
    have h := r.toNat_lt
    intro he
    have := congrArg UInt64.toNat he
    simp [UInt64.toNat_add] at this
    omega
  · intro r
    rw [read_blank]
    change r.toUInt64 + 1 < 257
    have h := r.toNat_lt
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    omega
  · intro r
    simp [read_blank]
  · intro r
    rw [read_blank]
    exact fun h => (h rfl).elim

private theorem holds_regs {v t vm vm'} (h : Holds v t vm) (he : vm'.regs = vm.regs) :
    Holds v t vm' := by
  obtain ⟨e, m⟩ := h
  have eq (r : Reg) : vm'.getReg r = vm.getReg r := by simp only [VmState.getReg, he]
  exact ⟨e, m.size, m.pos, m.idPos, m.bound, fun r => (m.val r).trans (eq r).symm,
    fun r => (eq r).symm ▸ m.key r⟩

@[inline] private def fresh (t : Table) (d : Reg) (k : Key) : Table :=
  match t with
  | ⟨b, n⟩ =>
    if n ≥ 0xffffffffffffff00 || d.toNat ≥ 11 then blank
    else ⟨write b d ⟨n + d.toUInt64, k⟩, n+256⟩

@[inline] private def aliasReg (t : Table) (d s : Reg) : Table :=
  match t with
  | ⟨b, n⟩ => if d.toNat ≥ 11 then blank else ⟨write b d (read b s), n⟩

private theorem holds_fresh {v t vm e} (m : Model v t vm e) (hw : RegsWf vm) (d : Reg)
    (k : Key) (x : UInt64) (h : Means v t.next e k x) :
    Holds v (fresh t d k) (vm.setReg d x) := by
  cases t with
  | mk b n =>
    unfold fresh
    dsimp only
    split
    · exact holds_blank _ _
    rename_i hcond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
    have hd : d.toNat < 11 := by omega
    have hn : n.toNat < 0xffffffffffffff00 :=
      Nat.lt_of_not_ge (fun h => hcond.1 (UInt64.le_iff_toNat_le.mpr h))
    have hlow : n ≤ n + d.toUInt64 := by
      simp [UInt64.le_iff_toNat_le, UInt64.toNat_add]; omega
    have hhigh : n + d.toUInt64 < n + 256 := by
      simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
    have hl := UInt64.lt_of_le_of_lt hlow hhigh
    have hpos : 0 < n := m.pos
    have hid := UInt64.lt_of_lt_of_le hpos hlow
    let f : Env := fun i => if i = n + d.toUInt64 then x else e i
    have hf : Ext n e f := fun i hi => ite_eq_right (UInt64.ne_of_lt (UInt64.lt_of_lt_of_le hi hlow))
    have he : ∀ g, Ext (n+256) f g → Ext n e g :=
      fun g hg i hi => (hg i (UInt64.lt_trans hi hl)).trans (hf i hi)
    have hs := read_write b d ⟨n + d.toUInt64,k⟩ m.size hd (UInt64.ne_of_lt hid).symm
    have hv := vmState_getReg_setReg_self vm d x (by unfold RegsWf at hw; omega)
    refine ⟨f, ?_⟩
    constructor
    · dsimp only; rw [write_size]; exact m.size
    · exact UInt64.lt_trans hpos hl
    all_goals
      intro r
      dsimp only
      by_cases hr : r = d
      · subst r
        rw [hs]
        try rw [hv]
        first | exact (UInt64.ne_of_lt hid).symm | exact hhigh | exact ite_eq_left rfl
              | exact fun hn g hg => h hn g (he g hg)
      · rw [read_write_ne _ _ _ _ hr]
        first
        | exact m.idPos r
        | exact UInt64.lt_trans (m.bound r) hl
        | (rw [vmState_getReg_setReg_ne _ _ _ _ hr]; exact (hf _ (m.bound r)).trans (m.val r))
        | (rw [vmState_getReg_setReg_ne _ _ _ _ hr]; exact fun hn g hg => m.key r hn g (he g hg))

private theorem holds_alias {v t vm e} (m : Model v t vm e) (hw : RegsWf vm) (d s : Reg) :
    Holds v (aliasReg t d s) (vm.setReg d (vm.getReg s)) := by
  cases t with
  | mk b n =>
    unfold aliasReg
    dsimp only
    split
    · exact holds_blank _ _
    rename_i hd
    have hs := read_write b d (read b s) m.size (by omega) (m.idPos s)
    have hv := vmState_getReg_setReg_self vm d (vm.getReg s) (by unfold RegsWf at hw; omega)
    refine ⟨e, ?_⟩
    constructor
    · dsimp only; rw [write_size]; exact m.size
    · exact m.pos
    all_goals
      intro r
      dsimp only
      by_cases hr : r = d
      · subst r; rw [hs]; try rw [hv]
        first | exact m.idPos s | exact m.bound s | exact m.val s | exact m.key s
      · rw [read_write_ne _ _ _ _ hr]; try rw [vmState_getReg_setReg_ne _ _ _ _ hr]
        first | exact m.idPos r | exact m.bound r | exact m.val r | exact m.key r

private inductive Form where
  | imm (w : Bool) (op : AluOp) (i : Int32)
  | reg (w : Bool) (op : AluOp) (s : Reg)
  | endian (k : EndianKind)

@[inline] private def Form.view (d : Reg) : Form → IrOpView
  | .imm false a i => .alu64Imm a d i
  | .imm true a i => .alu32Imm a d i
  | .reg false a s => .alu64Reg a d s
  | .reg true a s => .alu32Reg a d s
  | .endian k => .endian k d

private def Form.eval (v : Version) (vm : VmState) (d : Reg) : Form → Except UInt8 UInt64
  | .imm w a i => compute v w a true (vm.getReg d) (sext32To64 i)
  | .reg w a s => compute v w a false (vm.getReg d) (vm.getReg s)
  | .endian k => .ok (evalEndian k (vm.getReg d))

@[inline] private def mov (s : Reg) : Form := .reg false .mov s
@[inline] private def lit (i : Int32) : Form := .imm false .mov i

@[inline] private def commutes : AluOp → Bool
  | .add | .mul | .or | .and | .xor => true
  | _ => false

private theorem commute (v : Version) (w : Bool) (a : AluOp) (x y : UInt64)
    (h : commutes a = true) : compute v w a false x y = compute v w a false y x := by
  cases a <;> try cases h
  all_goals cases w <;> simp only [compute, alu, Bool.false_eq_true, ↓reduceIte, evalAlu32, evalAlu64, divFaultKind32]
  all_goals first
    | rw [UInt32.add_comm] | rw [UInt64.add_comm] | rw [UInt32.mul_comm] | rw [UInt64.mul_comm]
    | rw [UInt32.or_comm] | rw [UInt64.or_comm] | rw [UInt32.and_comm] | rw [UInt64.and_comm]
    | rw [UInt32.xor_comm] | rw [UInt64.xor_comm]

@[inline] private def number (t : Table) (d : Reg) : UInt64 := (read t.data d).vn

@[inline] private def keyFor (t : Table) (d : Reg) (f : Form) : Key :=
  let x := number t d
  match f with
  | .imm w a i => ⟨if w then 3 else 2, (aluOpToU8 a).toUInt64, x, sext32To64 i⟩
  | .reg w a s =>
    let y := number t s
    let k := if w then 5 else 4
    let o := (aluOpToU8 a).toUInt64
    if commutes a && y < x then ⟨k, o, y, x⟩ else ⟨k, o, x, y⟩
  | .endian k => ⟨6, (endianToU8 k).toUInt64, x, 0⟩

private theorem key_eval {v t vm e} (m : Model v t vm e) (d : Reg) (f : Form)
    (g : Env) (hg : Ext t.next e g) :
    denote v g (keyFor t d f) = f.eval v vm d := by
  have he (r) : g (number t r) = vm.getReg r := (hg _ (m.bound r)).trans (m.val r)
  cases f with
  | imm w a i => cases w <;> simp [keyFor, denote, he, Form.eval]
  | reg w a s =>
    unfold keyFor
    dsimp only
    split
    · rename_i h
      have hc := (Bool.and_eq_true _ _).mp h |>.1
      cases w <;> simp [denote, he, Form.eval, commute v _ a (vm.getReg s) _ hc]
    · cases w <;> simp [denote, he, Form.eval]
  | endian k => simp [keyFor, denote, he, Form.eval]

private theorem key_live (t : Table) (d : Reg) (f : Form) : (keyFor t d f).kind ≠ 0 := by
  cases f with
  | imm w => cases w <;> exact of_decide_eq_true rfl
  | reg w => unfold keyFor; dsimp only; split <;> cases w <;> exact of_decide_eq_true rfl
  | endian => exact of_decide_eq_true rfl

@[inline] private def known (t : Table) (r : Reg) : Option UInt64 :=
  let k := (read t.data r).key
  if k.kind == 1 then some k.x else none

private theorem known_eq {v t vm e} (m : Model v t vm e) {r : Reg} {x}
    (h : known t r = some x) : vm.getReg r = x := by
  unfold known at h
  dsimp only at h
  split at h
  · rename_i hk
    have hk' := beq_iff_eq.mp hk
    have hm := m.key r (by rw [hk']; decide) e (fun _ _ => rfl)
    simp only [denote, hk', ↓reduceIte, Except.ok.injEq] at hm
    exact hm.symm.trans (Option.some.inj h)
  · contradiction

private theorem same_number {v t vm e} (m : Model v t vm e) (d s : Reg)
    (h : number t d = number t s) : vm.getReg d = vm.getReg s :=
  (m.val d).symm.trans ((congrArg e h).trans (m.val s))

/-- Compare the entire expression, including the width and immediate/register distinction.
    Scan only live registers, never expression history. -/
@[inline] private def matchesKey (b : ByteArray) (r : Reg) (k : Key) : Bool :=
  let i := 40 * r.toNat
  baReadU64LE b (i+8) == k.kind && baReadU64LE b (i+16) == k.code &&
  baReadU64LE b (i+24) == k.x && baReadU64LE b (i+32) == k.y && baReadU64LE b i != 0

private theorem matchesKey_eq (b : ByteArray) (r : Reg) (k : Key)
    (h : matchesKey b r k = true) : (read b r).key = k := by
  simp only [matchesKey, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨a,c⟩,x⟩,y⟩,n⟩ := h
  simp [read, a, c, x, y, n]

private def findKey (t : Table) (k : Key) : Nat → Reg
  | 0 => 255
  | i+1 =>
    let r := i.toUInt8
    if matchesKey t.data r k then r else findKey t k i

private theorem findKey_eq (t : Table) (k : Key) (n : Nat) :
    (findKey t k n).toNat < 11 → (read t.data (findKey t k n)).key = k := by
  induction n with
  | zero => exact fun h => absurd h (by change ¬ (255 : Reg).toNat < 11; decide)
  | succ i ih =>
    rw [findKey]; dsimp only; split
    · exact fun _ => matchesKey_eq _ _ _ (by assumption)
    · exact ih

/-- Numbers advance by 256 per definition. Their low byte encodes the
    original register plus one. Revalidate it before forwarding a copy, so
    an overwritten definition costs one failed probe. -/
@[inline] private def source (t : Table) (s : Reg) : Reg :=
  let n := number t s
  let r := (n - 1).toUInt8
  if r != s && number t r == n then r else s

private theorem source_eq {v t vm e} (m : Model v t vm e) (s : Reg) :
    vm.getReg (source t s) = vm.getReg s := by
  unfold source
  dsimp only
  split
  · rename_i h
    exact same_number m _ _ (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2)
  · rfl

/-- An unknown destination is immaterial for a move. The source of negation
    is immaterial as well, including its register-register encoding. -/
@[inline] private def constResult (v : Version) (t : Table) (d : Reg) (f : Form) : Option UInt64 :=
  match f with
  | .imm w a i =>
    if a = .mov then alu v w .mov true 0 (sext32To64 i)
    else (known t d).bind fun x => alu v w a true x (sext32To64 i)
  | .reg w a s =>
    if a = .mov then (known t s).bind fun y => alu v w .mov false 0 y
    else if a = .neg then (known t d).bind fun x => alu v w .neg false x 0
    else (known t d).bind fun x => (known t s).bind fun y => alu v w a false x y
  | .endian k => (known t d).map (evalEndian k)

private theorem const_eq {v t vm e} (m : Model v t vm e) {d : Reg} {f : Form} {x}
    (h : constResult v t d f = some x) : f.eval v vm d = .ok x := by
  cases f with
  | imm w a i =>
    by_cases ha : a = .mov
    · subst a
      cases w <;> simp [constResult, Form.eval, compute, alu, evalAlu32, evalAlu64] at h ⊢ <;> rw [h]
    · cases hd : known t d with
      | none => simp [constResult, ha, hd] at h
      | some y =>
        simp [constResult, ha, hd] at h
        simp [Form.eval, compute, known_eq m hd, h]
  | reg w a s =>
    by_cases ha : a = .mov
    · subst a
      cases hs : known t s with
      | none => simp [constResult, hs] at h
      | some y =>
        cases w <;> simp [constResult, hs, Form.eval, compute, alu, evalAlu32, evalAlu64, known_eq m hs] at h ⊢ <;> rw [h]
    · cases hd : known t d with
      | none => simp [constResult, ha, hd] at h
      | some y =>
        by_cases hn : a = .neg
        · subst a
          cases w <;> simp [constResult, hd, Form.eval, compute, alu, evalAlu32, evalAlu64, known_eq m hd] at h ⊢ <;> rw [h]
        · cases hs : known t s with
          | none => simp [constResult, ha, hn, hd, hs] at h
          | some z =>
            simp [constResult, ha, hn, hd, hs] at h
            simp [Form.eval, compute, known_eq m hd, known_eq m hs, h]
  | endian k =>
    cases hd : known t d with
    | none => simp [constResult, hd] at h
    | some y =>
      simp [constResult, hd] at h
      simp [Form.eval, known_eq m hd, h]

private theorem power64 (x k : UInt64) :
    (x * (1 <<< k) = x <<< k) ∧ (x / (1 <<< k) = x >>> k) ∧
    (x % (1 <<< k) = x &&& ((1 <<< k) - 1)) := by
  let i := k.toNat % 64
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hv : (k.toBitVec % 64).toNat = i := by rw [BitVec.toNat_umod]; rfl
  have hp : ((1 : UInt64) <<< k).toBitVec = BitVec.twoPow 64 i := by
    rw [UInt64.toBitVec_shiftLeft]
    change 1#64 <<< (k.toBitVec % 64).toNat = _
    rw [hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_mul, hp, BitVec.mul_twoPow_eq_shiftLeft, UInt64.toBitVec_shiftLeft]
    change _ = x.toBitVec <<< (k.toBitVec % 64).toNat
    rw [hv]
  · apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_div, hp, BitVec.udiv_twoPow_eq_of_lt hi, UInt64.toBitVec_shiftRight]
    change _ = x.toBitVec >>> (k.toBitVec % 64).toNat
    rw [hv]
  · have hn : ((1 : UInt64) <<< k).toNat = 2 ^ i := by
      change ((1 : UInt64) <<< k).toBitVec.toNat = _
      rw [hp, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hi)]
    have hle : (1 : UInt64) ≤ 1 <<< k := by
      rw [UInt64.le_iff_toNat_le, hn]
      exact Nat.two_pow_pos i
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hle, hn]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm

private theorem power32 (x k : UInt32) :
    (x * (1 <<< k) = x <<< k) ∧ (x / (1 <<< k) = x >>> k) ∧
    (x % (1 <<< k) = x &&& ((1 <<< k) - 1)) := by
  let i := k.toNat % 32
  have hi : i < 32 := Nat.mod_lt _ (by decide)
  have hv : (k.toBitVec % 32).toNat = i := by rw [BitVec.toNat_umod]; rfl
  have hp : ((1 : UInt32) <<< k).toBitVec = BitVec.twoPow 32 i := by
    rw [UInt32.toBitVec_shiftLeft]
    change 1#32 <<< (k.toBitVec % 32).toNat = _
    rw [hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq
    rw [UInt32.toBitVec_mul, hp, BitVec.mul_twoPow_eq_shiftLeft, UInt32.toBitVec_shiftLeft]
    change _ = x.toBitVec <<< (k.toBitVec % 32).toNat
    rw [hv]
  · apply UInt32.eq_of_toBitVec_eq
    rw [UInt32.toBitVec_div, hp, BitVec.udiv_twoPow_eq_of_lt hi, UInt32.toBitVec_shiftRight]
    change _ = x.toBitVec >>> (k.toBitVec % 32).toNat
    rw [hv]
  · have hn : ((1 : UInt32) <<< k).toNat = 2 ^ i := by
      change ((1 : UInt32) <<< k).toBitVec.toNat = _
      rw [hp, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hi)]
    have hle : (1 : UInt32) ≤ 1 <<< k := by
      rw [UInt32.le_iff_toNat_le, hn]
      exact Nat.two_pow_pos i
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_mod, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ hle, hn]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm

@[inline] private def narrow (x : UInt64) := Int32.ofUInt32 x.toUInt32
@[inline] private def amount64 (i : Int32) : UInt64 := sext32To64 i &&& 63
@[inline] private def amount32 (i : Int32) : UInt32 := (sext32To64 i).toUInt32 &&& 31

/-- Validate the exact masked shift, including the high bit. The round trip
    on the remainder mask excludes masks that a signed immediate cannot encode. -/
@[inline] private def reducePow64 (d : Reg) (a : AluOp) (y : UInt64) (f : Form) : Form :=
  if y = 1 then if a = .mod then lit 0 else mov d
  else
    let i := narrow y.log2
    if y ≠ 0 ∧ y = 1 <<< amount64 i then
      if a = .mul then .imm false .lsh i
      else if a = .div then .imm false .rsh i
      else if sext32To64 (narrow (y-1)) = y-1 then .imm false .and (narrow (y-1))
      else f
    else f

private def arith64 (a : AluOp) (x y : UInt64) : Except UInt8 UInt64 :=
  if a = .mul then .ok (x*y)
  else if y = 0 then .error FAULT_DIV_BY_ZERO
  else .ok (if a = .div then x/y else x%y)

private theorem reducePow64_eq (v : Version) (vm : VmState) (d : Reg)
    (a : AluOp) (y : UInt64) (f : Form) (ha : a = .mul ∨ a = .div ∨ a = .mod)
    (hf : f.eval v vm d = arith64 a (vm.getReg d) y) :
    (reducePow64 d a y f).eval v vm d = f.eval v vm d := by
  rw [hf]
  unfold reducePow64
  split
  · subst y
    rcases ha with rfl | rfl | rfl <;>
      simp [arith64, mov, lit, Form.eval, compute, alu, evalAlu64] <;> rfl
  dsimp only
  split
  · rename_i h
    have hp := power64 (vm.getReg d) (amount64 (narrow y.log2))
    rw [← h.2] at hp
    rcases ha with rfl | rfl | rfl
    · simp [arith64, Form.eval, compute, alu, evalAlu64, hp.1, amount64]
    · simp [arith64, Form.eval, compute, alu, evalAlu64, h.1, hp.2.1, amount64]
    · simp only [reduceCtorEq, ↓reduceIte]
      split
      · rename_i hm
        simp [arith64, Form.eval, compute, alu, evalAlu64, h.1, hp.2.2, hm]
      · exact hf
  · exact hf

@[inline] private def reducePow32 (v : Version) (a : AluOp) (y : UInt32) (f : Form) : Form :=
  if y = 1 then
    if a = .mod then lit 0
    else if a = .mul && !v.explicitSignExt then .imm true .add 0
    else .endian .le32
  else if a = .mul && !v.explicitSignExt then f
  else
    let i := Int32.ofUInt32 y.log2
    if y ≠ 0 ∧ y = 1 <<< amount32 i then
      if a = .mul then .imm true .lsh i
      else if a = .div then .imm true .rsh i
      else .imm true .and (Int32.ofUInt32 (y-1))
    else f

private theorem low32 (x : UInt64) : evalEndian .le32 x = x.toUInt32.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [evalEndian, UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem low_sext (y : UInt32) : (sext32To64 (Int32.ofUInt32 y)).toUInt32 = y := by
  apply UInt32.eq_of_toBitVec_eq
  rw [Backend.BitVecBridges.uint64_toUInt32_toBitVec, Backend.BitVecBridges.sext32To64_toBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]
  rfl

private theorem reducePow32_eq (v : Version) (vm : VmState) (d : Reg)
    (a : AluOp) (im : Bool) (y : UInt64) (f : Form) (ha : a = .mul ∨ a = .div ∨ a = .mod)
    (hf : f.eval v vm d = compute v true a im (vm.getReg d) y) :
    (reducePow32 v a y.toUInt32 f).eval v vm d = f.eval v vm d := by
  have hpqr : v.enablePqr = v.explicitSignExt := by cases v <;> rfl
  have hz : (sext32To64 0).toUInt32 = 0 := rfl
  rw [hf]
  unfold reducePow32
  split
  · rename_i h
    rcases ha with rfl | rfl | rfl
    · cases hv : v.explicitSignExt <;>
        simp [Form.eval, compute, alu, evalAlu32, h, hz, hpqr, hv, low32]
    · simp [Form.eval, compute, alu, evalAlu32, h, low32]
    · simp [lit, Form.eval, compute, alu, evalAlu32, evalAlu64, h] <;> rfl
  split
  · exact hf
  rename_i hc
  dsimp only
  split
  · rename_i h
    have hp := power32 (vm.getReg d).toUInt32 (amount32 (Int32.ofUInt32 y.toUInt32.log2))
    rw [← h.2] at hp
    rcases ha with rfl | rfl | rfl
    · have hv : v.explicitSignExt = true := by simpa using hc
      simp [Form.eval, compute, alu, evalAlu32, hpqr, hv, hp.1, amount32]
    · simp [Form.eval, compute, alu, evalAlu32, h.1, hp.2.1, amount32]
    · simp [Form.eval, compute, alu, evalAlu32, h.1, hp.2.2, low_sext]
  · exact hf

@[inline] private def divisor (v : Version) (im : Bool) (y : UInt64) :=
  if im && v.enablePqr then zext32 y else y

@[inline] private def reduce64 (v : Version) (d : Reg) (a : AluOp) (im : Bool) (y : UInt64)
    (f : Form) : Form :=
  match a with
  | .add | .or | .xor | .lsh | .rsh | .arsh => if y = 0 then mov d else f
  | .sub => if y = 0 ∧ (im && v.swapSubImm) = false then mov d else f
  | .and => if y = 0 then lit 0 else if y = -1 then mov d else f
  | .mul => if y = 0 then lit 0 else reducePow64 d a y f
  | .div | .mod => reducePow64 d a (divisor v im y) f
  | _ => f

private theorem reduce64_eq (v : Version) (vm : VmState) (d : Reg)
    (a : AluOp) (im : Bool) (y : UInt64) (f : Form)
    (hf : f.eval v vm d = compute v false a im (vm.getReg d) y) :
    (reduce64 v d a im y f).eval v vm d = f.eval v vm d := by
  cases a with
  | div | mod =>
    apply reducePow64_eq
    · simp
    · rw [hf]
      simp [compute, alu, evalAlu64, divisor, arith64, divFaultKind64]
      by_cases hz : (if im = true ∧ v.enablePqr = true then zext32 y else y) = 0 <;> simp [hz]
  | mul =>
    simp only [reduce64]
    split
    · subst y
      rw [hf]
      simp [lit, Form.eval, compute, alu, evalAlu64] <;> rfl
    · exact reducePow64_eq _ _ _ _ _ _ (.inl rfl) hf
  | sub =>
    simp only [reduce64]
    split
    · rename_i h
      rw [hf]
      simp [mov, Form.eval, compute, alu, evalAlu64, h.1, h.2]
    · rfl
  | and =>
    simp only [reduce64]
    split
    · subst y
      rw [hf]
      simp [lit, Form.eval, compute, alu, evalAlu64] <;> rfl
    split
    · subst y
      rw [hf]
      simp [mov, Form.eval, compute, alu, evalAlu64]
    · rfl
  | arsh =>
    by_cases hy : y = 0
    · subst y
      rw [hf]; simp [reduce64, mov, Form.eval, compute, alu, evalAlu64, arsh64]
    · simp [reduce64, hy]
  | add | or | xor | lsh | rsh =>
    by_cases hy : y = 0
    · subst y
      rw [hf]; simp [reduce64, mov, Form.eval, compute, alu, evalAlu64]
    · simp [reduce64, hy]
  | _ => rfl

@[inline] private def extend32 (v : Version) : Form :=
  if v.explicitSignExt then .endian .le32 else .imm true .add 0

@[inline] private def reduce32 (v : Version) (a : AluOp) (im : Bool) (b : UInt64)
    (f : Form) : Form :=
  let y := b.toUInt32
  match a with
  | .add => if y = 0 then extend32 v else f
  | .sub => if y = 0 ∧ (im && v.swapSubImm) = false then extend32 v else f
  | .or | .xor | .lsh | .rsh | .arsh => if y = 0 then .endian .le32 else f
  | .and => if y = 0 then lit 0 else if y = -1 then .endian .le32 else f
  | .mul => if y = 0 then lit 0 else reducePow32 v a y f
  | .div | .mod => reducePow32 v a y f
  | _ => f

private theorem reduce32_eq (v : Version) (vm : VmState) (d : Reg)
    (a : AluOp) (im : Bool) (y : UInt64) (f : Form)
    (hf : f.eval v vm d = compute v true a im (vm.getReg d) y) :
    (reduce32 v a im y f).eval v vm d = f.eval v vm d := by
  have hz : (sext32To64 0).toUInt32 = 0 := rfl
  cases a with
  | div | mod => exact reducePow32_eq _ _ _ _ _ _ _ (by simp) hf
  | mul =>
    simp only [reduce32]
    split
    · rename_i h
      rw [hf]
      cases v <;>
        simp [lit, Form.eval, compute, alu, evalAlu32, evalAlu64, h, Version.enablePqr,
          Version.explicitSignExt] <;> rfl
    · exact reducePow32_eq _ _ _ _ _ _ _ (.inl rfl) hf
  | sub =>
    simp only [reduce32]
    split
    · rename_i h
      rw [hf]
      cases hv : v.explicitSignExt <;>
        simp [extend32, Form.eval, compute, alu, evalAlu32, h.1, h.2, hz, hv, low32]
    · rfl
  | add =>
    simp only [reduce32]
    split
    · rename_i h
      rw [hf]
      cases hv : v.explicitSignExt <;>
        simp [extend32, Form.eval, compute, alu, evalAlu32, h, hz, hv, low32]
    · rfl
  | and =>
    simp only [reduce32]
    split
    · rename_i h
      rw [hf]
      simp [lit, Form.eval, compute, alu, evalAlu32, evalAlu64, h] <;> rfl
    split
    · rename_i h
      rw [hf]
      simp [Form.eval, compute, alu, evalAlu32, h, low32]
    · rfl
  | arsh =>
    by_cases hy : y.toUInt32 = 0
    · have hs : (y &&& 31).toNat = 0 := by
        rw [UInt64.toNat_and]
        change y.toNat &&& (2^5-1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mod_of_dvd _ (show 2^5 ∣ 2^32 by decide),
          ← UInt64.toNat_toUInt32, hy]
        rfl
      rw [hf]
      simp only [reduce32, hy, ↓reduceIte, Form.eval, compute, alu, evalAlu32, arsh32, hs, low32]
      simp
    · simp [reduce32, hy]
  | or | xor | lsh | rsh =>
    by_cases hy : y.toUInt32 = 0
    · rw [hf]; simp [reduce32, Form.eval, compute, alu, evalAlu32, low32, hy]
    · simp [reduce32, hy]
  | _ => rfl

/-- Register and immediate encodings differ for these versioned operations. -/
@[inline] private def sameEncoding (v : Version) (w : Bool) (y : UInt64) : AluOp → Bool
  | .sub => !v.swapSubImm
  | .mov => !w || !v.explicitSignExt
  | .div | .mod => w || !v.enablePqr || zext32 y == y
  | .uhmul => zext32 y == y
  | _ => true

private theorem sameEncoding_eq (v : Version) (w : Bool) (a : AluOp) (x y : UInt64)
    (h : sameEncoding v w y a = true) : compute v w a true x y = compute v w a false x y := by
  cases a <;> cases w <;> first | rfl | skip
  all_goals cases v <;> first | rfl | (cases h; done) | skip
  all_goals
    have hy : zext32 y = y := by simpa [sameEncoding, Version.enablePqr] using h
    simp [compute, alu, evalAlu64, Version.enablePqr, hy]

@[inline] private def reduce (v : Version) (w : Bool) (d : Reg) (a : AluOp)
    (im : Bool) (y : UInt64) (f : Form) :=
  if w then reduce32 v a im y f else reduce64 v d a im y f

private theorem reduce_eq (v : Version) (vm : VmState) (w : Bool) (d : Reg) (a : AluOp)
    (im : Bool) (y : UInt64) (f : Form)
    (hf : f.eval v vm d = compute v w a im (vm.getReg d) y) :
    (reduce v w d a im y f).eval v vm d = f.eval v vm d := by
  cases w
  · exact reduce64_eq v vm d a im y f hf
  · exact reduce32_eq v vm d a im y f hf

@[inline] private def sameArgs (w : Bool) (a : AluOp) (d : Reg) (f : Form) : Form :=
  match a with
  | .sub | .xor => lit 0
  | .and | .or => if w then .endian .le32 else mov d
  | _ => f

private theorem sameArgs_eq (v : Version) (vm : VmState) (w : Bool) (a : AluOp) (d s : Reg)
    (h : vm.getReg d = vm.getReg s) :
    (sameArgs w a d (.reg w a s)).eval v vm d = (Form.reg w a s).eval v vm d := by
  cases a <;> first | rfl | skip
  all_goals cases w <;> simp [sameArgs, lit, mov, Form.eval, compute, alu, evalAlu32, evalAlu64, h, low32]
  all_goals first | rfl | (cases v <;> rfl)

@[inline] private def normalize (v : Version) (t : Table) (d : Reg) (f : Form) : Form :=
  match f with
  | .imm w a i => reduce v w d a true (sext32To64 i) f
  | .reg w a s =>
    if number t d = number t s then sameArgs w a d f
    else
      match known t s with
      | some y =>
        let i := narrow y
        let fallback := if sameEncoding v w y a && sext32To64 i == y then Form.imm w a i else f
        reduce v w d a false y fallback
      | none => .reg w a (source t s)
  | .endian _ => f

private theorem normalize_eq {v t vm e} (m : Model v t vm e) (d : Reg) (f : Form) :
    (normalize v t d f).eval v vm d = f.eval v vm d := by
  cases f with
  | endian => rfl
  | imm w a i => exact reduce_eq _ _ _ _ _ true (sext32To64 i) _ rfl
  | reg w a s =>
    simp only [normalize]
    split
    · exact sameArgs_eq _ _ _ _ _ _ (same_number m _ _ (by assumption))
    cases hs : known t s with
    | none => simp only [Form.eval, source_eq m]
    | some y =>
      dsimp only
      have he := known_eq m hs
      split
      · rename_i hc
        obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hc
        have hi : (Form.imm w a (narrow y)).eval v vm d = compute v w a false (vm.getReg d) y := by
          rw [Form.eval, beq_iff_eq.mp h2, sameEncoding_eq _ _ _ _ _ h1]
        rw [reduce_eq _ _ _ _ _ _ _ _ hi, hi, Form.eval, he]
      · exact reduce_eq _ _ _ _ _ _ _ _ (by rw [Form.eval, he])

@[inline] private def recordConst (t : Table) (d : Reg) (f : Form) (x : UInt64) : Form × Table :=
  let i := narrow x
  if sext32To64 i == x then (lit i, fresh t d (literal x))
  else
    let r := findKey t (literal x) 11
    if r.toNat < 11 then (mov r, aliasReg t d r)
    else (f, fresh t d (literal x))

@[inline] private def intern (v : Version) (t : Table) (d : Reg) (f : Form) : Form × Table :=
  match constResult v t d f with
  | some x => recordConst t d f x
  | none =>
    match f with
    | .reg false .mov s => (f, aliasReg t d s)
    | _ =>
      let k := keyFor t d f
      let r := findKey t k 11
      if r.toNat < 11 then (mov r, aliasReg t d r) else (f, fresh t d k)

private def Correct (v : Version) (vm : VmState) (d : Reg)
    (f : Form) (out : Form × Table) : Prop :=
  out.1.eval v vm d = f.eval v vm d ∧
  ∀ x, f.eval v vm d = .ok x → Holds v out.2 (vm.setReg d x)

private theorem intern_correct {v t vm e} (m : Model v t vm e) (hw : RegsWf vm)
    (d : Reg) (f : Form) : Correct v vm d f (intern v t d f) := by
  unfold intern
  split
  · rename_i x hx
    have he := const_eq m hx
    have ht : ∀ y, f.eval v vm d = .ok y → Holds v (fresh t d (literal x)) (vm.setReg d y) := by
      intro y hy
      rw [he] at hy
      cases hy
      exact holds_fresh m hw _ _ _ (fun _ _ _ => rfl)
    unfold recordConst
    dsimp only
    split
    · rename_i hh
      exact ⟨(congrArg Except.ok (beq_iff_eq.mp hh)).trans he.symm, ht⟩
    split
    · rename_i hr
      let r := findKey t (literal x) 11
      have hk : (read t.data r).key = literal x := findKey_eq _ _ _ hr
      have hm := m.key r
      rw [hk] at hm
      have hv : (Except.ok x : Except UInt8 UInt64) = .ok (vm.getReg r) :=
        hm (by exact of_decide_eq_true rfl) e (fun _ _ => rfl)
      have eq := he.trans hv
      refine ⟨eq.symm, fun y hy => ?_⟩
      rw [eq] at hy
      cases hy
      exact holds_alias m hw d r
    · exact ⟨rfl, ht⟩
  split
  · rename_i s _
    refine ⟨rfl, fun x hx => ?_⟩
    change Except.ok (vm.getReg s) = (Except.ok x : Except UInt8 UInt64) at hx
    cases hx
    exact holds_alias m hw d s
  · dsimp only
    split
    · rename_i hr
      let r := findKey t (keyFor t d f) 11
      have hk : (read t.data r).key = keyFor t d f := findKey_eq _ _ _ hr
      have hm := m.key r
      rw [hk] at hm
      have he := hm (key_live t d f) e (fun _ _ => rfl)
      rw [key_eval m _ _ _ (fun _ _ => rfl)] at he
      refine ⟨he.symm, fun x hx => ?_⟩
      rw [he] at hx
      cases hx
      exact holds_alias m hw d r
    · exact ⟨rfl, fun x hx => holds_fresh m hw _ _ _ fun _ g hg =>
        (key_eval m d f g hg).trans hx⟩

/-- Keep large folded results available even if the slot cannot encode them.
    Fold the normalized operation so algebraic zeros become available too. -/
@[inline] private def optimize (v : Version) (t : Table) (d : Reg) (f : Form) : Form × Table :=
  intern v t d (normalize v t d f)

private theorem optimize_correct {v t vm e} (m : Model v t vm e) (hw : RegsWf vm)
    (d : Reg) (f : Form) : Correct v vm d f (optimize v t d f) := by
  have h := intern_correct m hw d (normalize v t d f)
  have he := normalize_eq m d f
  exact ⟨h.1.trans he, fun x hx => h.2 x (he.trans hx)⟩

private inductive Cond where
  | i64 (c : JmpCond) (d : Reg) (i : Int32)
  | r64 (c : JmpCond) (d s : Reg)
  | i32 (c : JmpCond) (d : Reg) (i : Int32)
  | r32 (c : JmpCond) (d s : Reg)

@[inline] private def Cond.view (off : Int16) : Cond → IrOpView
  | .i64 c d i => .jcc64Imm c d off i
  | .r64 c d s => .jcc64Reg c d s off
  | .i32 c d i => .jcc32Imm c d off i
  | .r32 c d s => .jcc32Reg c d s off

@[inline] private def Cond.result (t : Table) : Cond → Option Bool
  | .i64 c d i => (known t d).map fun x => evalJcc64 c x (sext32To64 i)
  | .r64 c d s => (known t d).bind fun x => (known t s).map (evalJcc64 c x)
  | .i32 c d i => (known t d).map fun x => evalJcc32 c x (sext32To64 i)
  | .r32 c d s => (known t d).bind fun x => (known t s).map (evalJcc32 c x)

private def Cond.eval (vm : VmState) : Cond → Bool
  | .i64 c d i => evalJcc64 c (vm.getReg d) (sext32To64 i)
  | .r64 c d s => evalJcc64 c (vm.getReg d) (vm.getReg s)
  | .i32 c d i => evalJcc32 c (vm.getReg d) (sext32To64 i)
  | .r32 c d s => evalJcc32 c (vm.getReg d) (vm.getReg s)

private theorem result_eq {v t vm e} (m : Model v t vm e) (c : Cond) {b : Bool}
    (h : c.result t = some b) : c.eval vm = b := by
  cases c with
  | i64 _ d _ | i32 _ d _ =>
    cases hd : known t d with
    | none => simp [Cond.result, hd] at h
    | some x => simpa [Cond.result, Cond.eval, hd, known_eq m hd] using h
  | r64 _ d s | r32 _ d s =>
    cases hd : known t d with
    | none => simp [Cond.result, hd] at h
    | some x =>
      cases hs : known t s with
      | none => simp [Cond.result, hd, hs] at h
      | some y => simpa [Cond.result, Cond.eval, hd, hs, known_eq m hd, known_eq m hs] using h

/-- A conditional step clears both windows, even on the untaken edge.
    A zero-offset jump has exactly that effect and consumes one unit. -/
@[inline] private def branch (fall : Bool) (t : Table) (off : Int16) (c : Cond) : IrOpView :=
  match c.result t with
  | some true => .ja off
  | some false => if fall then .ja 0 else c.view off
  | none => c.view off

private theorem target_zero (pc : Nat) : jumpTargetPc pc 0 = pc + 1 := by
  unfold jumpTargetPc
  rw [show (0 : Int16).toInt = 0 by rfl, Int.add_zero]
  rfl

private theorem branch_step {t e} (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (m : Model p.version t st.vm e) (fall : Bool) (off : Int16) (c : Cond) :
    stepOpView p sys (branch fall t off c) st false = stepOpView p sys (c.view off) st false := by
  have he (r : Reg) : ({st.vm with cu := st.vm.cu - 1} : VmState).getReg r = st.vm.getReg r := rfl
  unfold branch
  split
  · rename_i h
    have hr := result_eq m c h
    cases c <;> simp only [Cond.eval] at hr <;>
      simp only [Cond.view, stepOpView, he, hr, ↓reduceIte]
  · rename_i h
    have hr := result_eq m c h
    split
    · cases c <;> simp only [Cond.eval] at hr <;>
        simp only [Cond.view, stepOpView, he, hr, Bool.false_eq_true, ↓reduceIte, target_zero, IrOpView.slotSpan]
    · rfl
  · rfl

private def finish (st : PackedIrState) (d : Reg) : Except UInt8 UInt64 → PackedStepOutcome
  | .ok x => .cont (({st with vm := {st.vm with cu := st.vm.cu - 1}, coldMidBlock := false} :
      PackedIrState).setReg d x (st.vm.pc + 1))
  | .error fk => .halt .divByZeroOrOverflow {st.vm with cu := st.vm.cu - 1, faultKind := fk}

private theorem form_step (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (d : Reg) (f : Form) :
    stepOpView p sys (f.view d) st false = finish st d (f.eval p.version st.vm d) := by
  have he (r : Reg) : ({st.vm with cu := st.vm.cu - 1} : VmState).getReg r = st.vm.getReg r := rfl
  cases f with
  | endian => rfl
  | imm w | reg w =>
    cases w <;> simp only [Form.view, Form.eval, stepOpView, compute, alu, he,
      Bool.false_eq_true, ↓reduceIte] <;> split <;> rename_i h <;> rw [h] <;> rfl

/-- Only produce ordinary destinations. This leaves manual r10 adjustments
    intact even if their current value happens to be known. -/
@[inline] private def emit (d : Reg) (f g : Form) : IrOpView :=
  let op := g.view d
  if op.operandOk .v0 0 0 then op else f.view d

@[noinline] private def arithmetic (v : Version) (t : Table) (d : Reg) (f : Form) : IrOpView × Table :=
  let (g, t') := optimize v t d f
  (emit d f g, t')

private def step (fall : Bool) (v : Version) (t : Table) (op : IrOpView) : IrOpView × Table :=
  match op with
  | .alu64Imm a d i => arithmetic v t d (.imm false a i)
  | .alu64Reg a d s => arithmetic v t d (.reg false a s)
  | .alu32Imm a d i => arithmetic v t d (.imm true a i)
  | .alu32Reg a d s => arithmetic v t d (.reg true a s)
  | .endian k d => arithmetic v t d (.endian k)
  | .lddw d x => (op, fresh t d (literal x))
  | .ldx _ d _ _ | .fastFrameLoad _ d _ | .fastWinLoad _ _ d _ _ _ =>
    (op, fresh t d unknown)
  | .frameBump _ => (op, fresh t 10 unknown)
  | .jcc64Imm c d o i => (branch fall t o (.i64 c d i), t)
  | .jcc32Imm c d o i => (branch fall t o (.i32 c d i), t)
  | .jcc64Reg c d s o => (branch fall t o (.r64 c d s), t)
  | .jcc32Reg c d s o => (branch fall t o (.r32 c d s), t)
  | .ja _ | .stx .. | .stImm .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .nop .. => (op, t)
  | _ => (op, blank)

private theorem arithmetic_step {t e} (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (m : Model p.version t st.vm e) (hw : RegsWf st.vm) (d : Reg) (f : Form) :
    stepOpView p sys (arithmetic p.version t d f).1 st false = stepOpView p sys (f.view d) st false := by
  have he := (optimize_correct m hw d f).1
  simp only [arithmetic, emit]
  split
  · rw [form_step, form_step, he]
  · rfl

private theorem step_eq {t e} (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (m : Model p.version t st.vm e) (hw : RegsWf st.vm) (fall : Bool) (op : IrOpView) :
    stepOpView p sys (step fall p.version t op).1 st false = stepOpView p sys op st false := by
  cases op <;> simp only [step] <;> first
    | rfl
    | exact arithmetic_step p sys st m hw _ _
    | exact branch_step p sys st m fall _ _

private def Transfers (v : Version) (out : Table) (st' : PackedIrState) (res : PackedStepOutcome) :=
  (res = .cont st' → Holds v out st'.vm) ∧
  (∀ e sv, res = .contSpan e st' sv → Holds v out st'.vm)

private theorem arithmetic_transfer {t e} (p : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (m : Model p.version t st.vm e) (hw : RegsWf st.vm)
    (d : Reg) (f : Form) :
    Transfers p.version (arithmetic p.version t d f).2 st' (stepOpView p sys (f.view d) st false) := by
  rw [form_step]
  cases hx : f.eval p.version st.vm d with
  | error => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
  | ok x =>
    refine ⟨fun h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact holds_regs ((optimize_correct m hw d f).2 x hx) rfl

private theorem transfer {t e} (p : PackedIrProg) (sys : SyscallHandler) (st st' : PackedIrState)
    (m : Model p.version t st.vm e) (hw : RegsWf st.vm) (fall : Bool) (op : IrOpView) :
    Transfers p.version (step fall p.version t op).2 st' (stepOpView p sys op st false) := by
  have ht : Holds p.version t st.vm := ⟨_, m⟩
  have hk (d : Reg) (x : UInt64) := holds_fresh m hw d unknown x (fun h => (h rfl).elim)
  cases op with
  | alu64Imm | alu32Imm | alu64Reg | alu32Reg | endian =>
    simp only [step]
    exact arithmetic_transfer p sys st st' m hw _ _
  | lddw d x =>
    simp only [step, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact holds_regs (holds_fresh m hw d (literal x) x (fun _ _ _ => rfl)) rfl
  | frameBump _ =>
    simp only [step, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact holds_regs (hk 10 _) rfl
  | ldx _ d _ _ | fastFrameLoad _ d _ | fastWinLoad _ _ d _ _ _ =>
    simp only [step, stepOpView]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
    · refine ⟨fun h => ?_, fun _ _ h => by cases h⟩
      cases h
      exact holds_regs (hk d _) rfl
  | stx | stImm | fastFrameStoreReg | fastFrameStoreImm
  | fastWinStoreReg | fastWinStoreImm =>
    simp only [step, stepOpView]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
    · exact ⟨fun h => (by cases h; exact holds_regs ht rfl), fun _ _ h => by cases h⟩
  | ja | jcc64Imm | jcc32Imm | jcc64Reg | jcc32Reg =>
    simp only [step, stepOpView]
    exact ⟨fun h => (by cases h; exact holds_regs ht rfl), fun _ _ h => by cases h⟩
  | nop _ =>
    simp only [step, stepOpView, stepMacroFixed, stepMacroCond]
    split
    · split <;> exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
    split
    · exact ⟨fun h => (by cases h; exact holds_regs ht rfl), fun _ _ h => by cases h⟩
    · refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      cases h
      exact holds_regs ht rfl
  | _ => exact ⟨fun _ => holds_blank _ _, fun _ _ _ => holds_blank _ _⟩

private inductive Change (fall : Bool) : IrOpView → IrOpView → Prop where
  | keep (op) : Change fall op op
  | assign (d : Reg) (f g : Form) (ok : (g.view d).operandOk .v0 0 0 = true) :
      Change fall (g.view d) (f.view d)
  | jump (c : Cond) (o j : Int16) (h : j = o ∨ fall = true ∧ j = 0) :
      Change fall (.ja j) (c.view o)

private theorem arithmetic_change (fall : Bool) (v : Version) (t : Table) (d : Reg) (f : Form) :
    Change fall (arithmetic v t d f).1 (f.view d) := by
  simp only [arithmetic, emit]
  split
  · exact .assign _ _ _ (by assumption)
  · exact .keep _

private theorem branch_change (fall : Bool) (t : Table) (o : Int16) (c : Cond) :
    Change fall (branch fall t o c) (c.view o) := by
  unfold branch
  split
  · exact .jump _ _ _ (.inl rfl)
  · split
    · exact .jump _ _ _ (.inr ⟨by assumption, rfl⟩)
    · exact .keep _
  · exact .keep _

private theorem change_step (fall : Bool) (v : Version) (t : Table) (op : IrOpView) :
    Change fall (step fall v t op).1 op := by
  cases op <;> simp only [step] <;> first
    | exact .keep _
    | exact arithmetic_change _ _ _ _ _
    | exact branch_change _ _ _ _

private theorem Change.wf {fall op' op} (h : Change fall op' op) (hne : op' ≠ op) :
    op'.WellFormed := by
  cases h with
  | keep => contradiction
  | assign _ _ g => cases g with
    | imm w | reg w => cases w <;> trivial
    | endian => trivial
  | jump => trivial

private theorem Change.empty {fall op' op} (h : Change fall op' op) :
    (op' == .empty) = (op == .empty) := by
  have hem (d : Reg) (f : Form) : (f.view d == .empty) = false := by
    cases f with
    | imm w | reg w => cases w <;> rfl
    | endian => rfl
  cases h with
  | keep => rfl
  | assign => rw [hem, hem]
  | jump c => cases c <;> rfl

private theorem Change.special {fall op' op} (h : Change fall op' op)
    (hc : op'.isCall = true ∨ op.isCall = true ∨ op' = .exit ∨
      ∃ k sp ct ca a b c d x y, op' = .macroOp k sp ct ca a b c d x y) : op' = op := by
  have no (d : Reg) (f : Form) : (f.view d).isCall = false ∧ f.view d ≠ .exit ∧
      ∀ k sp ct ca a b c d' x y, f.view d ≠ .macroOp k sp ct ca a b c d' x y := by
    cases f with
    | imm w | reg w => cases w <;> simp [Form.view, IrOpView.isCall]
    | endian => simp [Form.view, IrOpView.isCall]
  cases h with
  | keep => rfl
  | assign d f g =>
    rcases hc with h | h | h | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
    · rw [(no d g).1] at h; contradiction
    · rw [(no d f).1] at h; contradiction
    · exact absurd h (no d g).2.1
    · exact absurd h ((no d g).2.2 _ _ _ _ _ _ _ _ _ _)
  | jump c => cases c <;> simp [Cond.view, IrOpView.isCall] at hc

private theorem Change.flow {fall op' op} (h : Change fall op' op) (q i : Nat) :
    hasFlowEdgeOp op' q i → hasFlowEdgeOp op q i := by
  have he (d : Reg) (f : Form) : hasFlowEdgeOp (f.view d) q i = (i = q + 1) := by
    cases f with
    | imm w | reg w => cases w <;> rfl
    | endian => rfl
  cases h with
  | keep => exact id
  | assign => rw [he, he]; exact id
  | jump c o j hj =>
    change i = jumpTargetPc q j → _
    intro hi
    have hi' : i = jumpTargetPc q o ∨ i = q + 1 := by
      rcases hj with rfl | ⟨_, rfl⟩
      · exact .inl hi
      · exact .inr (hi.trans (target_zero _))
    cases c <;> exact hi'

private def spec (fall : Bool) : HeaderRpoSpec where
  name := "cfgGvnConstProp"
  State := Table
  empty := blank
  holds := fun p => Holds p.version
  holds_empty := fun _ _ => holds_blank _ _
  holds_hdr := fun h m => by rw [h.version_eq]; exact m
  meet := fun _ _ => blank
  meet_left := fun _ _ _ _ _ => holds_blank _ _
  meet_right := fun _ _ _ _ _ => holds_blank _ _
  rewriteOp := fun p t op => (step fall p.version t op).1
  rewrite_hdr := fun _ _ h => by rw [h.version_eq]
  rewrite_wf := fun _ _ _ => (change_step _ _ _ _).wf
  rewrite_emp := fun _ _ _ => (change_step _ _ _ _).empty
  rewrite_calls := fun p t op => by
    have h := (change_step fall p.version t op).special
    refine ⟨fun _ e => ?_, fun _ e => ?_, fun _ e => ?_, fun e => ?_,
      fun _ _ _ _ _ _ _ _ _ _ e => ?_⟩
    · exact (h (.inl (by rw [e]; rfl))).symm.trans e
    · exact (h (.inl (by rw [e]; rfl))).symm.trans e
    · exact (h (.inl (by rw [e]; rfl))).symm.trans e
    · exact (h (.inr (.inr (.inl e)))).symm.trans e
    · exact (h (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, e⟩)))).symm.trans e
  rewrite_flow := fun _ _ _ => (change_step _ _ _ _).flow
  rewrite_step := fun p' p sys t op st hh hemp htail hw _ ⟨e,m⟩ => by
    have h := step_eq p' sys st (t := t) (e := e) (hh.version_eq.symm ▸ m) hw fall op
    rw [hh.version_eq] at h
    exact h.trans (stepOpView_congr_prog p' p sys op st false hh hemp htail)
  transferOp := fun p t op => (step fall p.version t op).2
  transfer_hdr := fun _ _ h => by rw [h.version_eq]
  transfer_sound := fun p sys _ op st st' hw _ ⟨_,m⟩ _ _ _ _ => transfer p sys st st' m hw fall op
  stepOp := fun p => step fall p.version
  stepOp_eq := fun _ _ _ => rfl

#trjitt_verify_axioms spec

/-- A zero jump at the last slot would be outside the operand contract. The
    switch only affects untaken folds in programs ending in a conditional. -/
private def allowFall (p : PackedIrProg) : Bool :=
  match p.getSlot (p.numSlots - 1) with
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. => false
  | _ => true

private def passFor (p : PackedIrProg) := (spec (allowFall p)).beforeMacros

end Trjitt.Ir.CfgGvnConstProp

namespace Trjitt.Ir

open Trjitt.Sbpf CfgGvnConstProp

/-- Extended basic block value numbering, folding and strength reduction.
    Run before macro fusion. Slot count, raw replay text and fuel are unchanged. -/
def cfgGvnConstPropPass : VerifiedPackedPass packedSemantics.runFuel where
  name := "cfgGvnConstProp"
  run := fun p => (passFor p).run p
  entryPc_eq := fun p => (passFor p).entryPc_eq p
  wf := fun p => (passFor p).wf p
  sound := fun p => (passFor p).sound p

theorem cfgGvnConstPropPass_hdr (p : PackedIrProg) :
    ProgHeaderEq (cfgGvnConstPropPass.run p) p :=
  (spec (allowFall p)).beforeMacros_hdr p

theorem cfgGvnConstPropPass_numSlots_eq (p : PackedIrProg) :
    (cfgGvnConstPropPass.run p).numSlots = p.numSlots :=
  (cfgGvnConstPropPass_hdr p).numSlots_eq

namespace CfgGvnConstProp

open Backend.Reach

private theorem changes (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots) :
    Change (allowFall p) ((cfgGvnConstPropPass.run p).getSlot q) (p.getSlot q) := by
  change Change _ (((spec (allowFall p)).beforeMacros.run p).getSlot q) _
  rcases (spec (allowFall p)).beforeMacros_slots p with he | hs
  · rw [he]; exact .keep _
  rcases (hs q hq).2 with he | ⟨t,he⟩
  · rw [he]; exact .keep _
  · rw [he]
    exact change_step (allowFall p) p.version t _

private theorem Change.newOp {fall op' op} (h : Change fall op' op) (hne : op' ≠ op) :
    op'.readsTail = false ∧ op'.fits = true ∧ op'.isFrameOp = false := by
  cases h with
  | keep => contradiction
  | assign _ _ g =>
    cases g with
    | imm w | reg w => cases w <;> exact ⟨rfl,rfl,rfl⟩
    | endian => exact ⟨rfl,rfl,rfl⟩
  | jump => exact ⟨rfl,rfl,rfl⟩

private theorem Change.stride {fall op' op} (h : Change fall op' op) :
    op'.slotStride = op.slotStride := by
  have one (d : Reg) (f : Form) : (f.view d).slotStride = 1 := by
    cases f with
    | imm w | reg w => cases w <;> rfl
    | endian => rfl
  cases h with
  | keep => rfl
  | assign => rw [one, one]
  | jump c => cases c <;> rfl

private theorem Change.term {fall op' op} (h : Change fall op' op)
    (ht : op'.isBlockTerminator = true) (p : PackedIrProg) (q : Nat) :
    op.isBlockTerminator = true ∧ ∀ i, i ∈ starts p q op' → i ∈ starts p q op := by
  cases h with
  | keep => exact ⟨ht, fun _ => id⟩
  | assign _ _ g =>
    cases g with
    | imm w | reg w => cases w <;> cases ht
    | endian => cases ht
  | jump c o j hj =>
    rcases hj with rfl | ⟨_, rfl⟩ <;> cases c <;>
      simp [Cond.view, starts, successors, IrOpView.isBlockTerminator, target_zero]

private theorem operands (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots)
    (h : OperandWf p) :
    ((cfgGvnConstPropPass.run p).getSlot q).operandOk p.version p.numSlots q = true := by
  have orig := h q hq
  generalize he : p.getSlot q = op at orig
  have hc := changes p q hq
  rw [he] at hc
  generalize (cfgGvnConstPropPass.run p).getSlot q = op' at hc ⊢
  cases hc with
  | keep => exact orig
  | assign d f g ok =>
    cases g with
    | imm w =>
      cases w
      · simp [Form.view, IrOpView.operandOk, Version.manualStackFrameBump] at ok
        simp [Form.view, IrOpView.operandOk, ok]
      · exact ok
    | reg w => cases w <;> exact ok
    | endian => exact ok
  | jump c o j hj =>
    rcases hj with rfl | ⟨hf, rfl⟩
    · cases c <;> simp only [Cond.view, IrOpView.operandOk, Bool.and_eq_true] at orig <;>
        exact orig.2
    · have hlt : q+1 < p.numSlots := by
        apply Classical.byContradiction
        intro hn
        have hlast : p.numSlots - 1 = q := by omega
        unfold allowFall at hf
        rw [hlast, he] at hf
        cases c <;> cases hf
      simp [IrOpView.operandOk, jumpOk, target_zero, hlt]

private theorem calls (p : PackedIrProg) : KeepsCalls (cfgGvnConstPropPass.run p) p :=
  let hh := cfgGvnConstPropPass_hdr p
  .of_leaders (.of_hdr hh)
    (fun q hq h => (changes p q hq).special (h.imp_right Or.inl))
    (fun _ => hh.leaders_eq)
    (fun q hq => (changes p q hq).empty)
    (fun _ hq hs => hs.congr fun j hj => (changes p j (by omega)).stride.symm)

private theorem heads (p : PackedIrProg) (hw : PackedIrWf p) (h : HeadsWf p) :
    HeadsWf (cfgGvnConstPropPass.run p) := by
  let p' := cfgGvnConstPropPass.run p
  have hh := cfgGvnConstPropPass_hdr p
  have hn := hh.numSlots_eq
  have up : ∀ {i}, i < p.numSlots → Strides p 0 i → Strides p' 0 i :=
    fun hi hs => hs.congr fun j hj => (changes p j (by omega)).stride
  have down : ∀ {i}, i < p.numSlots → Strides p' 0 i → Strides p 0 i :=
    fun hi hs => hs.congr fun j hj => (changes p j (by omega)).stride.symm
  refine .of_edges ?_ (fun _ => ?_) (fun i hi hl => ?_) (fun q i hs hq ht hm hi => ?_)
  · rw [hn, hh.leaders_eq]; exact h.bits
  · rw [hh.entryPc_eq]; exact up hw.entryLt (h.entry hw.entryLt)
  · rw [hn] at hi
    rw [hh.isLeader_eq] at hl
    exact up hi (h.leader hi hl)
  · rw [hn] at hq hi
    obtain ⟨ht', mem⟩ := (changes p q hq).term ht p' q
    exact up hi (h.lands (down hq hs) hq ht'
      (mem_starts_congr (fun j hj => (changes p j hj).empty) hi (mem i hm)) hi)

end CfgGvnConstProp

theorem cfgGvnConstPropPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (cfgGvnConstPropPass.run p) := by
  have hh := cfgGvnConstPropPass_hdr p
  intro q hq
  rw [hh.numSlots_eq] at hq
  rw [hh.version_eq, hh.numSlots_eq]
  exact CfgGvnConstProp.operands p q hq h

theorem cfgGvnConstPropPass_frameOps (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((cfgGvnConstPropPass.run p).getSlot q) := by
  by_cases he : (cfgGvnConstPropPass.run p).getSlot q = p.getSlot q
  · rwa [he]
  · exact .of_not_frameOp ((changes p q hq).newOp he).2.2

theorem cfgGvnConstPropPass_fresh (p : PackedIrProg) (h : Fresh p) :
    Fresh (cfgGvnConstPropPass.run p) := by
  intro q hq
  rw [cfgGvnConstPropPass_numSlots_eq] at hq
  by_cases he : (cfgGvnConstPropPass.run p).getSlot q = p.getSlot q
  · rw [he]; exact h q hq
  · have hn := (changes p q hq).newOp he
    exact ⟨hn.1, hn.2.1⟩

theorem cfgGvnConstPropPass_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (cfgGvnConstPropPass.run p) := by
  have hh := cfgGvnConstPropPass_hdr p
  refine h.of_pass (.of_hdr hh) (cfgGvnConstPropPass.wf p h.toPackedIrWf)
    (cfgGvnConstPropPass_operandWf p h.operands) ?_
    (fun q hq => cfgGvnConstPropPass_frameOps p q hq (h.frames q hq))
    (CfgGvnConstProp.calls p) ?_ (CfgGvnConstProp.heads p h.toPackedIrWf)
  · rcases (spec (allowFall p)).beforeMacros_slots p with he | hs
    · change cfgGvnConstPropPass.run p = p at he
      rw [he]
      exact fun q hq => ⟨h.tails q hq, h.fits q hq⟩
    · have hf : Fresh p := by
        intro q hq
        refine ⟨?_, h.fits q hq⟩
        have hn := (hs q hq).1
        cases ho : p.getSlot q <;> first | rfl | exact absurd ho (hn _ _ _ _ _ _ _ _ _ _)
      intro q hq
      have f := cfgGvnConstPropPass_fresh p hf
      have hl : q < (cfgGvnConstPropPass.run p).numSlots := by rwa [hh.numSlots_eq]
      exact ⟨f.tails q hl, (f q hl).2⟩
  · rw [hh.entryPc_eq]
    exact (changes p _ h.entryLt).empty

#trjitt_verify_axioms cfgGvnConstPropPass
#trjitt_verify_axioms cfgGvnConstPropPass_hdr
#trjitt_verify_axioms cfgGvnConstPropPass_numSlots_eq
#trjitt_verify_axioms cfgGvnConstPropPass_operandWf
#trjitt_verify_axioms cfgGvnConstPropPass_frameOps
#trjitt_verify_axioms cfgGvnConstPropPass_fresh
#trjitt_verify_axioms cfgGvnConstPropPass_targetIrWf

end Trjitt.Ir
