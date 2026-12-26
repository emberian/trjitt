import Trjitt.Avx512EmitSound
import Trjitt.Backend.Simd8MemCtrlProofs

/-!
# Execution of the EVEX portions of native blocks

`execute` fetches from the remaining bytes. Its input contains no decoded opcodes, vector
register numbers, immediates or lane results. Each step updates all eight lanes. A schedule
marks the boundaries of the scalar glue, supplying the resolved arena line and shift count
for an access. A compare writes k2. Split blocks use k1 for merging and comparisons, unified
blocks compare under k7 and write unmasked.

The theorem concerns the vector slices emitted by the backend, including the debit, body and
branch predicate. The scalar dispatcher, address and tile checks, CU slow path, patching,
runtime and hardware are outside the model. As in `Avx512EmitSound`, byte shuffles requiring
a table are excluded.
-/

namespace Trjitt.Avx512WholeRunSound

open Trjitt Trjitt.Sbpf Trjitt.Emit.X64Avx512Encoder
open Trjitt.Avx512CodecSound Trjitt.Avx512EmitSound
open Trjitt.Backend.Simd8Select Trjitt.Backend.X64Simd8Emit

/-! ## Which opmask the bytes name

`asLOp` and `asMOp` distinguish masked from unmasked writes. Also check the actual low
three bits of P2 so a write under k2, for example, cannot be interpreted as one under k1. -/

private def aaa (b out : ByteArray) : Nat :=
  ((bytes out).drop b.size)[3]!.toNat % 8

private theorem aaa_evex (b : ByteArray) (op : EvexOp) (reg v x base k : Nat)
    (z bc : Bool) (md rm : Nat) (tail extra : List UInt8) :
    ((bytes b ++ evexBytes op reg v x base k z bc md rm tail ++ extra).drop b.size)[3]!.toNat % 8 =
      k % 8 := by
  rw [List.append_assoc, ← bytes_length b, List.drop_left]
  change (evexP2 op v k z bc).toUInt8.toNat % 8 = _
  rw [toNat_toUInt8 (evexP2_lt ..), (evexP2_fields ..).1]

private theorem aaa_evex' (b : ByteArray) (op : EvexOp) (reg v x base k : Nat)
    (z bc : Bool) (md rm : Nat) (tail : List UInt8) :
    ((bytes b ++ evexBytes op reg v x base k z bc md rm tail).drop b.size)[3]!.toNat % 8 =
      k % 8 := by
  simpa only [List.append_nil] using aaa_evex b op reg v x base k z bc md rm tail []

private theorem aaa_push (i : EInsn) (b : ByteArray) : aaa b (i.push b) = i.k % 8 := by
  unfold aaa EInsn.push
  cases i.rm <;> cases i.tag.form.imm <;> cases i.tag.form.vsib <;>
    simp only [evexVsib, Bool.false_eq_true, ↓reduceIte, bytes_push, bytes_evexRR, bytes_evexRM,
      aaa_evex, aaa_evex']

private theorem aaa_raw (f : ByteArray → ByteArray) (s : St) :
    aaa s.cb.bytes ((raw f).run s).2.cb.bytes = aaa s.cb.bytes (f s.cb.bytes) := rfl

private theorem aaa_rr (op : EvexOp) (b : ByteArray) (r v a k : Nat) (z : Bool) :
    aaa b (evexRR op b r v a k z) = k % 8 := by
  rw [aaa, bytes_evexRR]
  simpa only [List.append_nil] using (aaa_evex b op r v (a / 16) (a / 8) k z false 3 a [] [])

private theorem aaa_rm (op : EvexOp) (b : ByteArray) (r v : Nat) (mem : Mem) (k : Nat) (z bc : Bool) :
    aaa b (evexRM op b r v mem k z bc) = k % 8 := by
  rw [aaa, bytes_evexRM]
  exact aaa_evex' ..

private theorem aaa_rri (op : EvexOp) (b : ByteArray) (r v a n k : Nat) (z : Bool) :
    aaa b (evexRRI op b r v a n k z) = k % 8 := by
  rw [aaa, evexRRI, bytes_push, bytes_evexRR]
  exact aaa_evex ..

private theorem aaa_rmi (op : EvexOp) (b : ByteArray) (r v : Nat) (mem : Mem)
    (n k : Nat) (z bc : Bool) : aaa b (evexRMI op b r v mem n k z bc) = k % 8 := by
  rw [aaa, evexRMI, bytes_push, bytes_evexRM]
  exact aaa_evex ..

private theorem aaa_pool (s : St) (h : PoolOk s) (c : UInt64) (op : EvexOp)
    (r v k : Nat) (bc : Bool) :
    aaa s.cb.bytes (((do
      let a ← poolMem c
      raw (evexRM op · r v a k false bc) : M Unit).run s).2.cb.bytes) = k % 8 := by
  obtain ⟨_, _, _, he, _⟩ := poolMem_spec c s h
  change aaa s.cb.bytes (evexRM op ((poolMem c).run s).2.cb.bytes r v
    ((poolMem c).run s).1 k false bc) = _
  rw [he, aaa_rm]

private theorem aaa_k (m : Mode) (b : Bool) : (if b then m.k else 0) % 8 ≤ 1 := by
  unfold Mode.k; cases b <;> cases m.uni <;> decide

theorem emitLOp_mask (m : Mode) (op : LOp) (s : St) (hs : PoolOk s) (ho : LOpOk op) :
    aaa s.cb.bytes ((emitLOp m op).run s).2.cb.bytes ≤ 1 := by
  cases op with
  | bin op d a b k =>
    cases b with
    | reg => simp only [emitLOp, vop, aaa_raw, aaa_rr]; exact aaa_k m k
    | const c => rw [emitLOp, vop, aaa_pool s hs]; exact aaa_k m k
  | sh op d a n k =>
    cases op <;> simp only [emitLOp, vshiftI, aaa_raw, aaa_rri] <;> exact aaa_k m k
  | mov d b k =>
    cases b with
    | reg => simp only [emitLOp, vmov, aaa_raw, aaa_rr]; exact aaa_k m k
    | const c => rw [emitLOp, vbroadcastImm, aaa_pool s hs]; exact aaa_k m k
  | bswap => exact ho.elim

theorem emitMOp_mask (m : Mode) (line : Mem) (op : MOp) (s : St) (hs : PoolOk s) (ho : MOpOk op) :
    aaa s.cb.bytes ((emitMOp m line op).run s).2.cb.bytes ≤ 1 := by
  cases op <;> simp only [emitMOp, aaa_raw, aaa_rr, aaa_rm, aaa_rri, aaa_rmi]
  all_goals first | exact aaa_k .. | decide | exact emitLOp_mask m _ s hs ho

/-! ## Fetch, decode, execute -/

abbrev Reader := Mem → UInt64
abbrev Machine := Simd8State × LMask

/-- The value of k1 in split mode or k7 in unified mode is `k`. -/
def active (m : Mode) (k : LMask) (i : Fin 8) : Bool := m.uni || k.getLsbD i

inductive Context where
  | vector
  | arena (line : Mem) (count word : Nat)
  | predicate

def cmpOf : ETag → Nat → Option LCmp
  | .vpcmpq, 0 => some .eq | .vpcmpq, 4 => some .ne
  | .vpcmpq, 1 => some .slt | .vpcmpq, 2 => some .sle
  | .vpcmpq, 5 => some .sge | .vpcmpq, 6 => some .sgt
  | .vpcmpuq, 1 => some .ult | .vpcmpuq, 2 => some .ule
  | .vpcmpuq, 5 => some .uge | .vpcmpuq, 6 => some .ugt
  | .vptestmq, 0 => some .test
  | _, _ => none

/-- Comparisons write k2 under the current lanes' mask. -/
def asPred (m : Mode) (read : Reader) (i : EInsn) : Option (LCmp × Nat × LSrc) := do
  guard (i.reg == 2 && i.k == m.kc && !i.z)
  let cmp ← cmpOf i.tag i.imm
  match i.rm with
  | .reg z => return (cmp, i.v, .reg z)
  | .mem a true => return (cmp, i.v, .const (read a))
  | _ => none

def compareMask (k : LMask) (s : Simd8State) (op : LCmp) (a : Nat) (b : LSrc) : LMask :=
  maskOf (fun j => op.eval (s.z j a) (b.val (s.z j))) &&& k

def step (m : Mode) (k : LMask) (read : Reader) (ctx : Context) (x : Machine) (i : EInsn) :
    Option Machine :=
  match ctx with
  | .vector =>
    if i.k ≤ 1 then (asLOp read i).map fun op =>
      (x.1.ops (fun j => k.getLsbD j) [op], x.2)
    else none
  | .arena line cnt w =>
    if i.k ≤ 1 then (asMOp read line i).map fun op =>
      (x.1.line (fun j => k.getLsbD j) cnt w [op], x.2)
    else none
  | .predicate => (asPred m read i).map fun (op, a, b) => (x.1, compareMask k x.1 op a b)

/-- The remaining byte string is the fetch cursor. Reject truncation, non-EVEX instructions
and instructions outside the supported forms. Each context supplies one unit of fuel. -/
def execute (m : Mode) (k : LMask) (read : Reader) :
    List Context → List UInt8 → Machine → Option (Machine × List UInt8)
  | [], bs, x => some (x, bs)
  | ctx :: cs, bs, x =>
    match decodeList bs with
    | some (.evex i, rest) => (step m k read ctx x i).bind (execute m k read cs rest)
    | _ => none

theorem execute_append (m : Mode) (k : LMask) (read : Reader) (cs ds : List Context)
    (bs : List UInt8) (x : Machine) :
    execute m k read (cs ++ ds) bs x =
      (execute m k read cs bs x).bind fun (y, rest) => execute m k read ds rest y := by
  induction cs generalizing bs x with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, execute]
    split
    · rename_i i rest _
      cases step m k read c x i with
      | none => rfl
      | some y => exact ih rest y
    · rfl

/-- The canonical pool reader. Only addresses justified by `ReadsPool` are used. -/
def readPool (pool : Array UInt64) (a : Mem) : UInt64 :=
  pool[a.disp.toNat / 8]?.getD 0

theorem readPool_ok (pool : Array UInt64) : ReadsPool pool (readPool pool) := by
  intro i v h
  change pool[(8 * i) / 8]?.getD 0 = v
  simp [Nat.mul_comm 8, h]

/-- A fragment consumes exactly the bytes the state monad appends, whatever code follows.
Constants can be read from the final pool even when later fragments extend it. -/
def Correct (m : Mode) (k : LMask) (f : M Unit) (cs : List Context) (x y : Machine) : Prop :=
  ∀ s, PoolOk s →
    PoolOk (f.run s).2 ∧ Extends s.pool (f.run s).2.pool ∧
    ((f.run s).2.pool.size < 2 ^ 28 →
      ∃ code, bytes (f.run s).2.cb.bytes = bytes s.cb.bytes ++ code ∧
        ∀ read, ReadsPool (f.run s).2.pool read → ∀ tail,
          execute m k read cs (code ++ tail) x = some (y, tail))

theorem Correct.nil (m : Mode) (k : LMask) (x : Machine) : Correct m k (pure ()) [] x x := by
  intro s hs
  exact ⟨hs, fun _ _ h => h, fun _ => ⟨[], (List.append_nil _).symm, fun _ _ _ => rfl⟩⟩

theorem Correct.seq {m : Mode} {k : LMask} {f g : M Unit} {cs ds : List Context} {x y z : Machine}
    (h : Correct m k f cs x y) (h' : Correct m k g ds y z) :
    Correct m k (do f; g) (cs ++ ds) x z := by
  intro s hs
  obtain ⟨p, e, a⟩ := h s hs
  obtain ⟨q, d, b⟩ := h' _ p
  refine ⟨q, e.trans d, fun sz => ?_⟩
  obtain ⟨u, hu, eu⟩ := a (Nat.lt_of_le_of_lt d.size sz)
  obtain ⟨v, hv, ev⟩ := b sz
  refine ⟨u ++ v, hv.trans (by rw [hu, List.append_assoc]), fun read hr tail => ?_⟩
  rw [List.append_assoc, execute_append, eu read (fun i w hi => hr i w (d i w hi))]
  exact ev read hr tail

theorem Correct.one {m : Mode} {k : LMask} {f : M Unit} {ctx : Context} {x y : Machine}
    {rd : Reader → EInsn → Prop} (he : ∀ s, PoolOk s → Emits f s rd)
    (ok : ∀ s, PoolOk s → ∀ i : EInsn, i.Wf → (f.run s).2.cb.bytes = i.push s.cb.bytes →
      ∀ read, rd read i → step m k read ctx x i = some y) :
    Correct m k f [ctx] x y := by
  intro s hs
  obtain ⟨i, wf, hb, p, e, r⟩ := he s hs
  refine ⟨p, e, fun sz => ?_⟩
  obtain ⟨u, hu, hd⟩ := i.push_spec (wf sz)
  refine ⟨u, by rw [hb, hu], fun read hr tail => ?_⟩
  simp only [execute, hd]
  rw [ok s hs i (wf sz) hb read (r read hr)]
  rfl

private theorem mask_le {s : St} {f : M Unit} {i : EInsn} (hw : i.Wf)
    (hb : (f.run s).2.cb.bytes = i.push s.cb.bytes)
    (h : aaa s.cb.bytes (f.run s).2.cb.bytes ≤ 1) : i.k ≤ 1 := by
  rw [hb, aaa_push, Nat.mod_eq_of_lt hw.2.2.2.1] at h
  exact h

theorem ops_append (s : Simd8State) (a : Fin 8 → Bool) (us vs : List LOp) :
    s.ops a (us ++ vs) = (s.ops a us).ops a vs := by
  simp only [Simd8State.ops, Backend.Simd8Select.run, List.foldl_append]

private theorem eval_mode (m : Mode) (k : LMask) (j : Fin 8) (st : Lane) (op : LOp) :
    (inMode m op).eval (k.getLsbD j) st = op.eval (active m k j) st := by
  cases h : m.uni <;> cases op <;> simp [active, inMode, LOp.eval, h]

theorem lane_correct (m : Mode) (k : LMask) (op : LOp) (ho : LOpOk op) (x : Machine) :
    Correct m k (emitLOp m op) [.vector] x (x.1.ops (active m k) [op], x.2) := by
  apply Correct.one (fun s hs => emitLOp_emits m op s hs ho)
  intro s hs i hw hb read hr
  have hk := mask_le hw hb (emitLOp_mask m op s hs ho)
  change asLOp read i = some (inMode m op) at hr
  simp only [step, ite_eq_left hk, hr, Option.map_some, Simd8State.ops, Backend.Simd8Select.run,
    List.foldl_cons, List.foldl_nil, eval_mode]

def vectors (ops : List LOp) : List Context := ops.map fun _ => .vector

theorem lanes_correct (m : Mode) (k : LMask) (ops : List LOp) (ho : ∀ op ∈ ops, LOpOk op)
    (x : Machine) :
    Correct m k (emitLOps m ops) (vectors ops) x (x.1.ops (active m k) ops, x.2) := by
  induction ops generalizing x with
  | nil => exact Correct.nil m k x
  | cons op ops ih =>
    rw [show op :: ops = [op] ++ ops from rfl, ops_append]
    exact (lane_correct m k op (ho op (.head _)) x).seq
      (ih (fun o h => ho o (.tail _ h)) _)

/-! ## Execution of memory selections -/

private theorem put_twice (a : Arena) (w : Nat) (p q : Fin 8 → UInt64) :
    (a.putLine w p).putLine w q = a.putLine w q := by
  simp [Arena.putLine]
  funext n
  by_cases h : n / 8 = w <;> simp [h]

theorem line_nil (s : Simd8State) (act : Fin 8 → Bool) (cnt w : Nat) :
    s.line act cnt w [] = s := by
  have h : s.ar.putLine w (fun i => s.ar.tile (8 * w + i)) = s.ar := by
    unfold Arena.putLine
    have e : (fun n => if n / 8 = w then s.ar.tile (8 * w + n % 8) else s.ar.tile n) =
        s.ar.tile := by
      funext n
      split
      · congr 1; omega
      · rfl
    rw [e]
  simp only [Simd8State.line, runM, List.foldl_nil, h]

theorem line_append (s : Simd8State) (act : Fin 8 → Bool) (cnt w : Nat) (us vs : List MOp) :
    s.line act cnt w (us ++ vs) = (s.line act cnt w us).line act cnt w vs := by
  simp only [Simd8State.line, putLine_same, put_twice, runM, List.foldl_append]

private theorem eval_modeM (m : Mode) (k : LMask) (j : Fin 8) (cnt : Nat) (st : Lane × UInt64)
    (op : MOp) : (inModeM m op).eval (k.getLsbD j) cnt st = op.eval (active m k j) cnt st := by
  cases op with
  | lane op => simp only [inModeM, MOp.eval, eval_mode]
  | _ => cases h : m.uni <;> simp [active, inModeM, MOp.eval, h]

theorem memory_correct (m : Mode) (k : LMask) (line : Mem) (hl : MemWf false line)
    (cnt w : Nat) (op : MOp) (ho : MOpOk op) (x : Machine) :
    Correct m k (emitMOp m line op) [.arena line cnt w] x
      (x.1.line (active m k) cnt w [op], x.2) := by
  apply Correct.one (fun s hs => emitMOp_emits m line hl op s hs ho)
  intro s hs i hw hb read hr
  have hk := mask_le hw hb (emitMOp_mask m line op s hs ho)
  change asMOp read line i = some (inModeM m op) at hr
  simp only [step, ite_eq_left hk, hr, Option.map_some, Simd8State.line, runM, List.foldl_cons,
    List.foldl_nil, eval_modeM]

def accesses (line : Mem) (cnt w : Nat) (ops : List MOp) : List Context :=
  ops.map fun _ => .arena line cnt w

theorem memories_correct (m : Mode) (k : LMask) (line : Mem) (hl : MemWf false line)
    (cnt w : Nat) (ops : List MOp) (ho : ∀ op ∈ ops, MOpOk op) (x : Machine) :
    Correct m k (emitMOps m line ops) (accesses line cnt w ops) x
      (x.1.line (active m k) cnt w ops, x.2) := by
  induction ops generalizing x with
  | nil => rw [line_nil]; exact Correct.nil m k x
  | cons op ops ih =>
    rw [show op :: ops = [op] ++ ops from rfl, line_append]
    exact (memory_correct m k line hl cnt w op (ho op (.head _)) x).seq
      (ih (fun o h => ho o (.tail _ h)) _)

/-! ## The actual `jccMask` emitter, including its final instruction -/

def cmpTag : LCmp → ETag
  | .ult | .ule | .ugt | .uge => .vpcmpuq
  | .test => .vptestmq
  | _ => .vpcmpq

def cmpImm (op : LCmp) : Nat :=
  match cmpEvex op with
  | some (_, p) => p.imm
  | none => 0

private theorem cmp_inv (op : LCmp) : cmpOf (cmpTag op) (cmpImm op) = some op := by
  cases op <;> rfl

private def cmpInsn (m : Mode) (op : LCmp) (a : Nat) (b : Rm) : EInsn :=
  { tag := cmpTag op, reg := 2, v := a, rm := b, k := m.kc, imm := cmpImm op }

/-- Factor out the trailing compare from `jccMask`. -/
def emitPred (m : Mode) (op : LCmp) (a : Nat) (b : LSrc) : M Unit :=
  match cmpEvex op with
  | none => vop Op.vptestmq 2 a b m.kc
  | some (code, p) =>
    match b with
    | .reg z => raw (evexRRI code · 2 a z p.imm m.kc)
    | .const v => do
      let mem ← poolMem v
      raw (evexRMI code · 2 a mem p.imm m.kc false true)

theorem jccMask_eq (m : Mode) (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc) :
    jccMask m is64 c d rhs = (do
      let sel := jccSel is64 c d rhs
      emitLOps m sel.prep
      emitPred m sel.cmp sel.a sel.b) := by
  unfold jccMask emitPred
  rfl

def SrcOk : LSrc → Prop
  | .const _ => True
  | .reg r => r < 32

theorem pred_emits (m : Mode) (op : LCmp) (a : Nat) (b : LSrc) (ha : a < 32) (hb : SrcOk b)
    (s : St) (hs : PoolOk s) :
    Emits (emitPred m op a b) s (fun read i => asPred m read i = some (op, a, b)) := by
  have hk : m.kc < 8 := by unfold Mode.kc; cases m.uni <;> decide
  cases b with
  | reg r =>
    change r < 32 at hb
    have eq : emitPred m op a (.reg r) = raw fun buf => (cmpInsn m op a (.reg r)).push buf := by
      cases op <;> rfl
    rw [eq]
    refine emits_raw _ s hs _ ?_ _ (fun _ => rfl) ?_
    · cases op <;> simp [cmpInsn, EInsn.Wf, cmpTag, cmpImm, cmpEvex, CmpPred.imm, ETag.form,
        RegKind.Ok, RmWf, ha, hb, hk]
    · intro read
      simp [asPred, cmpInsn, cmp_inv, guard]
  | const v =>
    have eq : emitPred m op a (.const v) = (do
        let mem ← poolMem v
        raw fun buf => (cmpInsn m op a (.mem mem true)).push buf) := by
      cases op <;> rfl
    rw [eq]
    refine emits_pool v _ s hs (fun mem => cmpInsn m op a (.mem mem true)) ?_ _
      (fun _ _ => rfl) ?_
    · intro mem hm
      cases op <;> simp [cmpInsn, EInsn.Wf, cmpTag, cmpImm, cmpEvex, CmpPred.imm, ETag.form,
        RegKind.Ok, RmWf, ha, hm, hk]
    · intro read mem hv
      simp [asPred, cmpInsn, cmp_inv, hv, guard]

theorem pred_correct (m : Mode) (k : LMask) (op : LCmp) (a : Nat) (b : LSrc)
    (ha : a < 32) (hb : SrcOk b) (x : Machine) :
    Correct m k (emitPred m op a b) [.predicate] x (x.1, compareMask k x.1 op a b) := by
  apply Correct.one (pred_emits m op a b ha hb)
  intro s hs i hw he read hr
  change asPred m read i = some (op, a, b) at hr
  simp only [step, hr, Option.map_some]

private theorem sel_bounds (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc)
    (hd : d < 32) (hr : SrcOk rhs) :
    let sel := jccSel is64 c d rhs
    (∀ o ∈ sel.prep, LOpOk o) ∧ sel.a < 32 ∧ SrcOk sel.b := by
  cases is64 <;> cases rhs <;> simp_all [jccSel, SrcOk, LOpOk, zT0, zT1]

theorem branch_correct (m : Mode) (k : LMask) (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc)
    (hd : d < 32) (hr : SrcOk rhs) (x : Machine) :
    let sel := jccSel is64 c d rhs
    Correct m k (jccMask m is64 c d rhs) (vectors sel.prep ++ [.predicate]) x
      (x.1.ops (active m k) sel.prep, takenMask x.1 k sel) := by
  obtain ⟨hp, ha, hb⟩ := sel_bounds is64 c d rhs hd hr
  let sel := jccSel is64 c d rhs
  have h : compareMask k (x.1.ops (active m k) sel.prep) sel.cmp sel.a sel.b =
      takenMask x.1 k sel := by
    cases is64 <;> cases rhs <;> rfl
  rw [jccMask_eq]
  have e := (lanes_correct m k sel.prep hp x).seq
    (pred_correct m k sel.cmp sel.a sel.b ha hb _)
  dsimp only at e
  rw [h] at e
  exact e

/-! ## Blocks selected from an sBPF program

The selector witnesses below are syntactic. Neither `BodyStep`, `Terminator` nor `NativeBlock`
is an input. The only state-dependent checks in selection concern the addresses and masks
required for native memory accesses. -/

inductive Part where
  | alu (ops : List LOp)
  | mem (line : Mem) (cnt w : Nat) (prep : List LOp) (ops : List MOp)
  | jcc (wide : Bool) (cond : JmpCond) (d : Nat) (rhs : LSrc)

def Part.emit (m : Mode) : Part → M Unit
  | .alu ops => emitLOps m ops
  | .mem line _ _ prep ops => do emitLOps m prep; emitMOps m line ops
  | .jcc wide c d rhs => jccMask m wide c d rhs

def Part.schedule : Part → List Context
  | .alu ops => vectors ops
  | .mem line cnt w prep ops => vectors prep ++ accesses line cnt w ops
  | .jcc wide c d rhs => vectors (jccSel wide c d rhs).prep ++ [.predicate]

def Part.Ok : Part → Prop
  | .alu ops => ∀ o ∈ ops, LOpOk o
  | .mem line _ _ prep ops => MemWf false line ∧ (∀ o ∈ prep, LOpOk o) ∧ (∀ o ∈ ops, MOpOk o)
  | .jcc _ _ d rhs => d < 32 ∧ SrcOk rhs

def Part.eval (m : Mode) (k : LMask) (x : Machine) : Part → Machine
  | .alu ops => (x.1.ops (active m k) ops, x.2)
  | .mem _ cnt w prep ops =>
    ((x.1.ops (active m k) prep).line (active m k) cnt w ops, x.2)
  | .jcc wide c d rhs =>
    let sel := jccSel wide c d rhs
    (x.1.ops (active m k) sel.prep, takenMask x.1 k sel)

theorem Part.correct (m : Mode) (k : LMask) (x : Machine) (u : Part) (hu : u.Ok) :
    Correct m k (u.emit m) u.schedule x (u.eval m k x) := by
  cases u with
  | alu ops => exact lanes_correct m k ops hu x
  | mem line cnt w prep ops =>
    obtain ⟨hl, hp, ho⟩ := hu
    exact (lanes_correct m k prep hp x).seq (memories_correct m k line hl cnt w ops ho _)
  | jcc wide c d rhs => exact branch_correct m k wide c d rhs hu.1 hu.2 x

abbrev emitParts (m : Mode) (us : List Part) := us.forM (Part.emit m)
abbrev schedule (us : List Part) := us.flatMap Part.schedule
abbrev evalParts (m : Mode) (k : LMask) (x : Machine) (us : List Part) := us.foldl (Part.eval m k) x

theorem parts_correct (m : Mode) (k : LMask) (x : Machine) (us : List Part)
    (hu : ∀ u ∈ us, u.Ok) :
    Correct m k (emitParts m us) (schedule us) x (evalParts m k x us) := by
  induction us generalizing x with
  | nil => exact Correct.nil m k x
  | cons u us ih =>
    exact (u.correct m k x (hu _ (.head _))).seq (ih _ fun v h => hu v (.tail _ h))

/-- The constant-address and dynamic access sequences of `memFrame` and `memDynamic`.
The scalar side supplies the correspondence of `line` with arena word `q / 8`. -/
def access (line : Mem) (q : Nat) (dyn : Bool) (prep : List LOp) (ops : List MOp) : Part :=
  .mem line (if dyn then 8 * (q % 8) else 0) (q / 8) prep ops

def immPrep (v : Int32) : List LOp := [.mov zT5 (.const (sext32To64 v)) false]

inductive Select (ver : Version) (A : ArenaMap) (k : LMask) (s : Simd8State) :
    Sbpf.Insn → Part → Prop where
  | alu64Imm {op d imm ops} (hd : d.toNat < 11)
      (h : alu64Sel ver op d.toNat (.const (sext32To64 imm)) true = some ops) :
      Select ver A k s (.alu64Imm op d imm) (.alu ops)
  | alu64Reg {op d r ops} (hd : d.toNat < 11) (hr : r.toNat < 11)
      (h : alu64Sel ver op d.toNat (.reg r.toNat) false = some ops) :
      Select ver A k s (.alu64Reg op d r) (.alu ops)
  | alu32Imm {op d imm ops} (hd : d.toNat < 11)
      (h : alu32Sel ver op d.toNat (.const (sext32To64 imm)) true = some ops) :
      Select ver A k s (.alu32Imm op d imm) (.alu ops)
  | alu32Reg {op d r ops} (hd : d.toNat < 11) (hr : r.toNat < 11)
      (h : alu32Sel ver op d.toNat (.reg r.toNat) false = some ops) :
      Select ver A k s (.alu32Reg op d r) (.alu ops)
  | endian {kind d} (hd : d.toNat < 11) :
      Select ver A k s (.endian kind d) (.alu (endianSel kind d.toNat))
  | lddw {d imm} (hd : d.toNat < 11) :
      Select ver A k s (.lddw d imm) (.alu [.mov d.toNat (.const imm) true])
  | ldx {line w d b off r o} (hd : d.toNat < 11) (hb : b.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.present) :
      Select ver A k s (.ldx w d b off) (access line (A.aoff r + o) false []
        (loadSel w.bytes.toNat d.toNat ((A.aoff r + o) % 8)))
  | ldxDyn {line w d b off r o} (hw : w.bytes.toNat ≠ 8) (hd : d.toNat < 11) (hb : b.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.present) :
      Select ver A k s (.ldx w d b off) (access line (A.aoff r + o) true []
        (loadDynSel w.bytes.toNat d.toNat))
  | stx {line w b src off r o} (hb : b.toNat < 11) (hs : src.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.store) :
      Select ver A k s (.stx w b src off) (access line (A.aoff r + o) false []
        (storeSel w.bytes.toNat src.toNat ((A.aoff r + o) % 8)))
  | stxDyn {line w b src off r o} (hw : w.bytes.toNat ≠ 8) (hb : b.toNat < 11) (hs : src.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.store) :
      Select ver A k s (.stx w b src off) (access line (A.aoff r + o) true []
        (storeDynSel w.bytes.toNat src.toNat))
  | stImm {line w b off imm r o} (hb : b.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.store) :
      Select ver A k s (.stImm w b off imm) (access line (A.aoff r + o) false (immPrep imm)
        (storeSel w.bytes.toNat zT5 ((A.aoff r + o) % 8)))
  | stImmDyn {line w b off imm r o} (hw : w.bytes.toNat ≠ 8) (hb : b.toNat < 11)
      (h : AccessOk A s k w b.toNat off r o s.ar.store) :
      Select ver A k s (.stImm w b off imm) (access line (A.aoff r + o) true (immPrep imm)
        (storeDynSel w.bytes.toNat zT5))

theorem Select.sound {ver : Version} {A : ArenaMap} {k : LMask} {s : Simd8State}
    {i : Sbpf.Insn} {u : Part} (h : Select ver A k s i u) (m : Mode) :
    BodyStep ver A (active m k) k i s (u.eval m k (s, k)).1 ∧ (u.eval m k (s, k)).2 = k := by
  cases h with
  | alu64Imm hd h => exact ⟨.alu64Imm hd h, rfl⟩
  | alu64Reg hd hr h => exact ⟨.alu64Reg hd hr h, rfl⟩
  | alu32Imm hd h => exact ⟨.alu32Imm hd h, rfl⟩
  | alu32Reg hd hr h => exact ⟨.alu32Reg hd hr h, rfl⟩
  | endian hd => exact ⟨.endian hd, rfl⟩
  | lddw hd => exact ⟨.lddw hd, rfl⟩
  | ldx hd hb h => exact ⟨.ldx (cnt := 0) hd hb h, rfl⟩
  | ldxDyn hw hd hb h => exact ⟨.ldxDyn hw hd hb h, rfl⟩
  | stx hb hs h => exact ⟨.stx (cnt := 0) hb hs h, rfl⟩
  | stxDyn hw hb hs h => exact ⟨.stxDyn hw hb hs h, rfl⟩
  | stImm hb h => exact ⟨.stImm (cnt := 0) hb h, rfl⟩
  | stImmDyn hw hb h => exact ⟨.stImmDyn hw hb h, rfl⟩

inductive Body (p : VerifiedProgram) (A : ArenaMap) (m : Mode) (k : LMask) :
    Nat → Nat → Simd8State → Nat → List Part → Prop where
  | nil {pc s} : Body p A m k pc 0 s pc []
  | cons {pc n i s u pc' us} (hp : pc < p.numSlots) (hi : p.insns[pc]! = some i)
      (hs : Select p.version A k s i u)
      (hr : Body p A m k (pc + i.slots) n (u.eval m k (s, k)).1 pc' us) :
      Body p A m k pc (n + 1) s pc' (u :: us)

theorem Body.sound {p : VerifiedProgram} {A : ArenaMap} {m : Mode} {k : LMask}
    {pc n pc' : Nat} {s : Simd8State} {us : List Part} (h : Body p A m k pc n s pc' us) :
    BodyRun p A (active m k) k pc n s pc' (evalParts m k (s, k) us).1 ∧
      (evalParts m k (s, k) us).2 = k := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | @cons pc n i s u pc' us hp hi hs _ ih =>
    obtain ⟨hb, he⟩ := hs.sound m
    have e : u.eval m k (s, k) = ((u.eval m k (s, k)).1, k) := Prod.ext rfl he
    unfold evalParts
    rw [List.foldl_cons, e]
    exact ⟨.cons hp hi hb ih.1, ih.2⟩


inductive Ending (p : VerifiedProgram) : Nat → Nat → List Part → Nat → Nat → Prop where
  | next {pc} : Ending p pc 0 [] pc pc
  | ja {pc off} (hp : pc < p.numSlots) (hi : p.insns[pc]! = some (.ja off)) :
      Ending p pc 1 [] (jumpTargetPc pc off) (jumpTargetPc pc off)
  | jcc64Imm {pc c d off imm} (hp : pc < p.numSlots) (hd : d.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc64Imm c d off imm)) :
      Ending p pc 1 [.jcc true c d.toNat (.const (sext32To64 imm))] (jumpTargetPc pc off) (pc + 1)
  | jcc64Reg {pc c d r off} (hp : pc < p.numSlots) (hd : d.toNat < 11) (hr : r.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc64Reg c d r off)) :
      Ending p pc 1 [.jcc true c d.toNat (.reg r.toNat)] (jumpTargetPc pc off) (pc + 1)
  | jcc32Imm {pc c d off imm} (hp : pc < p.numSlots) (hd : d.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc32Imm c d off imm)) :
      Ending p pc 1 [.jcc false c d.toNat (.const (sext32To64 imm))] (jumpTargetPc pc off) (pc + 1)
  | jcc32Reg {pc c d r off} (hp : pc < p.numSlots) (hd : d.toNat < 11) (hr : r.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc32Reg c d r off)) :
      Ending p pc 1 [.jcc false c d.toNat (.reg r.toNat)] (jumpTargetPc pc off) (pc + 1)

theorem Ending.sound {p : VerifiedProgram} {pc t tgt fall : Nat} {us : List Part}
    (h : Ending p pc t us tgt fall) (m : Mode) (k : LMask) (s : Simd8State) :
    Terminator p k pc t s (evalParts m k (s, k) us).1 (evalParts m k (s, k) us).2 tgt fall := by
  cases h with
  | next => exact .next
  | ja hp hi => exact .ja hp hi
  | jcc64Imm hp hd hi => exact .jcc64Imm (act := active m k) hp hd hi
  | jcc64Reg hp hd hr hi => exact .jcc64Reg (act := active m k) hp hd hr hi
  | jcc32Imm hp hd hi => exact .jcc32Imm (act := active m k) hp hd hi
  | jcc32Reg hp hd hr hi => exact .jcc32Reg (act := active m k) hp hd hr hi

/-- Vector slices of one visit to a block, in execution order. -/
structure Block where
  mode : Mode
  pc : Nat
  n : Nat
  pcEnd : Nat
  t : Nat
  body : List Part
  term : List Part
  target : Nat
  fall : Nat

def Block.mask (b : Block) (c : SimdBatch8) := c.pend b.pc

def Block.debit (b : Block) : Part :=
  .alu [.bin .sub 11 11 (.const (b.n + b.t).toUInt64) true]

def Block.parts (b : Block) := b.debit :: (b.body ++ b.term)

def Block.check (b : Block) := emitPred b.mode .slt 11 (.const (b.n + b.t).toUInt64)

/-- The compare and subtract use the pool entry of the block's instruction count. Here the
non-EVEX `kortestb`, conditional jump and other scalar code have been projected out. -/
def Block.emit (b : Block) : M Unit := do
  b.check
  emitParts b.mode b.parts

structure Block.Valid (b : Block) (p : VerifiedProgram) (A : ArenaMap) (c : SimdBatch8) : Prop where
  unified : b.mode.uni = true → b.mask c = c.live
  bound : b.n + b.t < 2 ^ 62
  body : Body p A b.mode (b.mask c) b.pc b.n
    (c.s.debit (active b.mode (b.mask c)) (b.n + b.t)) b.pcEnd b.body
  term : Ending p b.pcEnd b.t b.term b.target b.fall
  encodable : ∀ u ∈ b.body ++ b.term, u.Ok

def route (c : SimdBatch8) (pc tgt fall : Nat) (y : Machine) : SimdBatch8 :=
  ⟨y.1, pendNext c.pend pc tgt fall (c.pend pc) y.2, c.live⟩

def Block.result (b : Block) (c : SimdBatch8) : SimdBatch8 :=
  route c b.pc b.target b.fall (evalParts b.mode (b.mask c) (c.s, b.mask c) b.parts)

theorem Block.Valid.native {b : Block} {p : VerifiedProgram} {A : ArenaMap} {c : SimdBatch8}
    (h : b.Valid p A c) (hcu : cuShort c.s (b.mask c) (b.n + b.t) = 0#8) :
    NativeBlock p A c (b.result c) := by
  let k := b.mask c
  let a := active b.mode k
  let start := c.s.debit a (b.n + b.t)
  let y := evalParts b.mode k (start, k) b.body
  obtain ⟨hb, hy⟩ := h.body.sound
  have e : y = (y.1, k) := Prod.ext rfl hy
  have eq : evalParts b.mode k (c.s, k) b.parts = evalParts b.mode k (y.1, k) b.term := by
    change evalParts b.mode k (start, k) (b.body ++ b.term) = _
    rw [evalParts, List.foldl_append]
    exact congrArg (fun x => evalParts b.mode k x b.term) e
  rw [Block.result, eq]
  refine NativeBlock.mk (pc0 := b.pc) (act := a) ?_ ?_ h.bound hcu hb
    (h.term.sound b.mode k y.1)
  · intro i hi
    change (b.mode.uni || (c.pend b.pc).getLsbD i) = true
    simp [hi]
  · intro i hl hi
    change k.getLsbD i = false at hi
    have hm : b.mode.uni = false := by
      cases hm : b.mode.uni with
      | false => rfl
      | true => rw [show k = c.live from h.unified hm, hl] at hi; contradiction
    simp only [a, active, hm, hi]; rfl

/-! ## The byte machine at block boundaries -/

/-- No sBPF or vector operations in the input. The dispatcher supplies the current block,
its successors and the scalar context at each fetch. -/
structure Image where
  mode : Mode
  pc : Nat
  target : Nat
  fall : Nat
  contexts : List Context
  code : List UInt8
  pool : Array UInt64

def Block.image (b : Block) (s : St) : Image :=
  let out := (b.emit.run s).2
  ⟨b.mode, b.pc, b.target, b.fall, schedule b.parts, (bytes out.cb.bytes).drop s.cb.bytes.size,
    out.pool⟩

/-- Run the budget compare, then enter the prepaid block only on an empty shortfall mask.
The default successor mask is all current lanes until a compare replaces it. -/
def runBlock (img : Image) (c : SimdBatch8) (tail : List UInt8 := []) :
    Option (SimdBatch8 × List UInt8) := do
  let k := c.pend img.pc
  let read := readPool img.pool
  let ((s, short), rest) ← execute img.mode k read [.predicate] (img.code ++ tail) (c.s, k)
  if short ≠ 0#8 then none else
    let (y, rest') ← execute img.mode k read img.contexts rest (s, k)
    return (route c img.pc img.target img.fall y, rest')

theorem Block.Valid.fetch {b : Block} {p : VerifiedProgram} {A : ArenaMap} {c : SimdBatch8}
    (h : b.Valid p A c) (s : St) (hs : PoolOk s) (sz : (b.emit.run s).2.pool.size < 2 ^ 28)
    (tail : List UInt8) :
    runBlock (b.image s) c tail =
      if cuShort c.s (b.mask c) (b.n + b.t) = 0#8 then some (b.result c, tail) else none := by
  let k := b.mask c
  let s₁ := (b.check.run s).2
  let s₂ := (b.emit.run s).2
  have hc : Correct b.mode k b.check [.predicate] (c.s, k)
      (c.s, cuShort c.s k (b.n + b.t)) :=
    pred_correct b.mode k .slt 11 (.const (b.n + b.t).toUInt64) (by decide) trivial _
  have hok : ∀ u ∈ b.parts, u.Ok := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [Block.debit, Part.Ok, LOpOk]
    · exact h.encodable _ hu
  obtain ⟨h₁, _, a⟩ := hc s hs
  obtain ⟨_, he, d⟩ := parts_correct b.mode k (c.s, k) b.parts hok s₁ h₁
  obtain ⟨u, hu, eu⟩ := a (Nat.lt_of_le_of_lt he.size sz)
  obtain ⟨v, hv, ev⟩ := d sz
  have bytes_eq : (b.image s).code = u ++ v := by
    change (bytes ((emitParts b.mode b.parts).run s₁).2.cb.bytes).drop s.cb.bytes.size = _
    change bytes s₁.cb.bytes = _ at hu
    rw [hv, hu, List.append_assoc, ← bytes_length, List.drop_left]
  have read := readPool_ok s₂.pool
  have check := eu (readPool s₂.pool) (fun i w hi => read i w (he i w hi)) (v ++ tail)
  have body := ev (readPool s₂.pool) read tail
  unfold runBlock
  rw [bytes_eq, List.append_assoc]
  change (do
    let ((s', short), rest) ← execute b.mode k (readPool s₂.pool) [.predicate]
      (u ++ (v ++ tail)) (c.s, k)
    if short ≠ 0#8 then none else
      let (y, rest') ← execute b.mode k (readPool s₂.pool) (schedule b.parts) rest (s', k)
      return (route c b.pc b.target b.fall y, rest')) = _
  rw [check]
  simp only [bind, Option.bind, body]
  by_cases heq : cuShort c.s k (b.n + b.t) = 0#8
  · rw [ite_eq_right (fun h => h heq), ite_eq_left heq]; rfl
  · rw [ite_eq_left heq, ite_eq_right heq]

def runImages : List Image → SimdBatch8 → Option SimdBatch8
  | [], c => some c
  | img :: rest, c =>
    match runBlock img c with
    | some (c', []) => runImages rest c'
    | _ => none

/-- The dispatcher visits encodable, affordable blocks. Each visit starts with the emitter's
actual prefix and pool, and checks the sBPF instructions at the indicated PCs. -/
inductive Visits (p : VerifiedProgram) (A : ArenaMap) : SimdBatch8 → List Image → Prop where
  | nil {c} : Visits p A c []
  | cons {b : Block} {s : St} {c rest} (h : b.Valid p A c) (hs : PoolOk s)
      (sz : (b.emit.run s).2.pool.size < 2 ^ 28)
      (paid : cuShort c.s (b.mask c) (b.n + b.t) = 0#8)
      (next : Visits p A (b.result c) rest) : Visits p A c (b.image s :: rest)

theorem Visits.executes {p : VerifiedProgram} {A : ArenaMap} {c : SimdBatch8} {images : List Image}
    (v : Visits p A c images) : ∃ c', runImages images c = some c' ∧ NativeRun p A c c' := by
  induction v with
  | nil => exact ⟨_, rfl, .refl _⟩
  | cons h hs sz paid _ ih =>
    obtain ⟨c', hr, hn⟩ := ih
    refine ⟨c', ?_, .step (h.native paid) hn⟩
    rw [runImages, h.fetch _ hs sz, ite_eq_left paid]
    exact hr

/-- **Whole-run byte adequacy.** Fetching the emitted EVEX slices succeeds. The resulting
registers, meter, arena and pending PCs represent eight independent scalar runs, one for
each live lane, for arbitrary remaining fuel. No abstract execution is assumed. -/
theorem byte_run_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (gap : p.cfg.enableStackFrameGaps = false) {c : SimdBatch8} {images : List Image}
    (v : Visits p A c images) (vm : Fin 8 → VmState) (rel : BatchRel A c vm) :
    ∃ c' vm', runImages images c = some c' ∧ BatchRel A c' vm' ∧
      ∀ i : Fin 8, c.live.getLsbD i = true → ∃ n, ∀ fuel,
        runFuel p sys (n + fuel) (vm i) = runFuel p sys fuel (vm' i) := by
  obtain ⟨c', hex, hn⟩ := v.executes
  obtain ⟨vm', hrel, traces⟩ := native_run_sound p sys A hA gap hn vm rel
  exact ⟨c', vm', hex, hrel, traces⟩

/-- The single-instruction specialization uses the actual `stepInsn` transition. -/
theorem byte_step_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (gap : p.cfg.enableStackFrameGaps = false) (m : Mode) (k : LMask) (x : Simd8State)
    (insn : Sbpf.Insn) (u : Part) (h : Select p.version A k x insn u) (hu : u.Ok)
    (s : St) (hs : PoolOk s) (sz : ((u.emit m).run s).2.pool.size < 2 ^ 28)
    (i : Fin 8) (hi : k.getLsbD i = true) (n : Nat) (vm : VmState)
    (rel : LaneRel A x (n + 1) i vm) (cu : 0 ≤ laneCu x i) (pc : vm.pc < p.numSlots)
    (fetch : p.insns[vm.pc]! = some insn) :
    ∃ code y vm', bytes ((u.emit m).run s).2.cb.bytes = bytes s.cb.bytes ++ code ∧
      (∀ tail, execute m k (readPool ((u.emit m).run s).2.pool) u.schedule (code ++ tail)
        (x, k) = some ((y, k), tail)) ∧ stepInsn p sys vm = .cont vm' ∧ LaneRel A y n i vm' := by
  obtain ⟨_, _, he⟩ := u.correct m k (x, k) hu s hs
  obtain ⟨code, hb, hex⟩ := he sz
  obtain ⟨hst, hk⟩ := h.sound m
  have ha : active m k i = true := by rw [active, hi, Bool.or_true]
  obtain ⟨vm', hstep, hr, _⟩ := bodyStep_sound p sys A hA gap _ _ _ _ _ hst i hi ha n vm rel cu pc fetch
  refine ⟨code, _, vm', hb, fun tail => ?_, hstep, hr⟩
  rw [hex _ (readPool_ok _)]
  exact congrArg (fun z => some (z, tail)) (Prod.ext rfl hk)

/-! ## A checked link to the final patched image

A site records the EVEX ranges visited between scalar instructions. Offsets are relative
to the code section. Range selection and routing are supplied by the dispatcher. Verify the
bytes and the portion of the final pool used at emission, including any pre-existing entries.
The rest of the pool may have grown when other blocks were compiled. -/

structure Site where
  expected : Image
  ranges : List (Nat × Nat)  -- code offset and byte count, in execution order

/-- Within a single block the ranges are ordered, disjoint and end at instruction
boundaries. Never make a valid instruction by splicing together partial encodings. -/
def readSlices (blob : ByteArray) (start len : Nat) :
    Nat → List (Nat × Nat) → Option (List UInt8)
  | _, [] => some []
  | prev, (off, n) :: rest => do
    guard (prev ≤ off && 0 < n && off + n ≤ len)
    let chunk := blob.extract (start + off) (start + off + n)
    guard (decodeEvexStream chunk).isSome
    return bytes chunk ++ (← readSlices blob start len (off + n) rest)

def Site.project (site : Site) (blob : ByteArray) : Option Image := do
  guard (88 ≤ blob.size)
  let start := (readU32LE blob 8).toNat
  let len := (readU32LE blob 12).toNat
  let pos := (readU32LE blob 16).toNat
  let count := (readU32LE blob 20).toNat
  guard (readU64LE blob 0 == imageMagic && start == 88 && start + len ≤ pos &&
    pos + 8 * count ≤ blob.size && site.expected.pool.size ≤ count)
  let code ← readSlices blob start len 0 site.ranges
  let pool := ((List.range site.expected.pool.size).map fun i =>
    readU64LE blob (pos + 8 * i)).toArray
  return { site.expected with code, pool }

/-- The runtime input uses the extracted bytes. Reject even a one-byte discrepancy. -/
def Site.checked (site : Site) (blob : ByteArray) : Option Image :=
  (site.project blob).bind fun found =>
    if found.code = site.expected.code ∧ found.pool = site.expected.pool then
      some { site.expected with code := found.code, pool := found.pool }
    else none

theorem Site.checked_eq (site : Site) (blob : ByteArray) (img : Image)
    (h : site.checked blob = some img) : img = site.expected := by
  unfold Site.checked at h
  cases hp : site.project blob <;> rw [hp] at h
  case none => contradiction
  case some found =>
    simp only [Option.bind] at h
    split at h
    · rename_i he
      rw [he.1, he.2] at h
      exact (Option.some.inj h).symm
    · contradiction

def checkedImages (blob : ByteArray) : List Site → Option (List Image)
  | [] => some []
  | site :: rest => do
    let img ← site.checked blob
    return img :: (← checkedImages blob rest)

theorem checkedImages_eq (blob : ByteArray) (sites : List Site) (imgs : List Image)
    (h : checkedImages blob sites = some imgs) : imgs = sites.map Site.expected := by
  induction sites generalizing imgs with
  | nil => exact (Option.some.inj h).symm
  | cons site rest ih =>
    rw [checkedImages] at h
    cases he : site.checked blob with
    | none => simp [he] at h
    | some img =>
      cases hr : checkedImages blob rest with
      | none => simp [he, hr] at h
      | some tail =>
        simp [he, hr] at h
        rw [← h, site.checked_eq blob img he, ih tail hr, List.map_cons]

/-- **Final image corollary.** Check vector slices and constants in the actual output of
`X64Simd8Emit.compile`. A successful byte check suffices, with no execution hypothesis. -/
theorem compiled_run_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (gap : p.cfg.enableStackFrameGaps = false) {c : SimdBatch8} {sites : List Site} {imgs : List Image}
    (v : Visits p A c (sites.map Site.expected))
    (checked : checkedImages (Backend.X64Simd8Emit.compile p) sites = some imgs)
    (vm : Fin 8 → VmState) (rel : BatchRel A c vm) :
    ∃ c' vm', runImages imgs c = some c' ∧ BatchRel A c' vm' ∧
      ∀ i : Fin 8, c.live.getLsbD i = true → ∃ n, ∀ fuel,
        runFuel p sys (n + fuel) (vm i) = runFuel p sys fuel (vm' i) := by
  rw [checkedImages_eq _ _ _ checked]
  exact byte_run_sound p sys A hA gap v vm rel

/-! ## A run with all eight lanes, a split and a second visit -/

/-- The example program from `Simd8MemCtrlProofs`. The first four lanes fall through
after the first visit. Only the high four execute the second addition. -/
def exampleBlock (uni : Bool) : Block :=
  { mode := ⟨uni⟩, pc := 0, n := 1, pcEnd := 1, t := 1
    body := [.alu [.bin .add 0 0 (.const (sext32To64 1)) true]]
    term := [.jcc true .gt 0 (.const (sext32To64 4))]
    target := 0, fall := 2 }

theorem example_valid (c : SimdBatch8) (uni : Bool) (h : uni = true → c.pend 0 = c.live) :
    (exampleBlock uni).Valid witnessProg witnessMap c := by
  refine ⟨h, by change 1 + 1 < 2 ^ 62; decide, ?_, ?_, ?_⟩
  · exact .cons (i := .alu64Imm .add 0 1) (by change 0 < 2; decide) rfl
      (.alu64Imm (by decide) rfl) .nil
  · exact .jcc64Imm (p := witnessProg) (pc := 1) (c := .gt) (d := 0) (off := -2) (imm := 4)
      (by decide) (by decide) rfl
  simp [exampleBlock, Part.Ok, LOpOk, SrcOk]

def exampleImages := [(exampleBlock true).image {}, (exampleBlock false).image {}]

private def pooled (s : St) (v : UInt64) := ((poolMem v).run s).2

private theorem pooled_size (s : St) (v : UInt64) : (pooled s v).pool.size ≤ s.pool.size + 1 := by
  unfold pooled poolMem
  cases h : s.poolIx.get? v <;>
    simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, h] <;> simp

private def AddsAtMost (f : M Unit) (n : Nat) : Prop :=
  ∀ s, (f.run s).2.pool.size ≤ s.pool.size + n

private theorem AddsAtMost.seq {f g : M Unit} {n k : Nat} (a : AddsAtMost f n)
    (b : AddsAtMost g k) : AddsAtMost (do f; g) (n + k) := by
  intro s
  rw [← Nat.add_assoc]
  exact Nat.le_trans (b (f.run s).2) (Nat.add_le_add_right (a s) k)

private theorem example_bound (uni : Bool) : AddsAtMost (exampleBlock uni).emit 4 := by
  let m : Mode := ⟨uni⟩
  have a : AddsAtMost (exampleBlock uni).check 1 := fun s => pooled_size s 2
  have b : AddsAtMost ((exampleBlock uni).debit.emit m) 1 := fun s => pooled_size s 2
  have d : AddsAtMost (emitLOp m (.bin .add 0 0 (.const (sext32To64 1)) true)) 1 :=
    fun s => pooled_size s (sext32To64 1)
  have e : AddsAtMost (jccMask m true .gt 0 (.const (sext32To64 4))) 1 :=
    fun s => pooled_size s (sext32To64 4)
  exact a.seq (b.seq (d.seq e))

private theorem example_size (uni : Bool) :
    ((exampleBlock uni).emit.run {}).2.pool.size < 2 ^ 28 := by
  exact Nat.lt_of_le_of_lt (example_bound uni {}) (by decide : 4 < 2 ^ 28)

theorem example_visits : Visits witnessProg witnessMap witnessBatch exampleImages := by
  refine .cons (example_valid _ true (fun _ => rfl)) (poolOk_init _ _) (example_size true) ?_
    (.cons (example_valid _ false (by simp)) (poolOk_init _ _) (example_size false) ?_ .nil)
  all_goals decide +kernel

theorem eight_traces (sys : SyscallHandler) :
    ∃ c' vm', runImages exampleImages witnessBatch = some c' ∧ BatchRel witnessMap c' vm' ∧
      ∀ i : Fin 8, ∃ n, ∀ fuel,
        runFuel witnessProg sys (n + fuel) (witnessVm i) = runFuel witnessProg sys fuel (vm' i) := by
  obtain ⟨c', vm', hr, hb, ht⟩ := byte_run_sound witnessProg sys witnessMap witnessMap_ok rfl
    example_visits witnessVm witness_rel
  exact ⟨c', vm', hr, hb, fun i => ht i (by revert i; decide)⟩

#trjitt_verify_axioms emitLOp_mask
#trjitt_verify_axioms emitMOp_mask
#trjitt_verify_axioms execute_append
#trjitt_verify_axioms readPool_ok
#trjitt_verify_axioms lanes_correct
#trjitt_verify_axioms memories_correct
#trjitt_verify_axioms branch_correct
#trjitt_verify_axioms parts_correct
#trjitt_verify_axioms Select.sound
#trjitt_verify_axioms Body.sound
#trjitt_verify_axioms Ending.sound
#trjitt_verify_axioms Block.Valid.native
#trjitt_verify_axioms Block.Valid.fetch
#trjitt_verify_axioms Visits.executes
#trjitt_verify_axioms byte_step_sound
#trjitt_verify_axioms byte_run_sound
#trjitt_verify_axioms checkedImages_eq
#trjitt_verify_axioms compiled_run_sound
#trjitt_verify_axioms example_visits
#trjitt_verify_axioms eight_traces

end Trjitt.Avx512WholeRunSound
