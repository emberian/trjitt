-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindDirect

/-!
# What an accepted graph is worth

`certifyKind_sound` applies at a valid entry with no handover cut, an obeying syscall handler and nonnegative starting CU.
The product of graph fuel and certificate fuel must be below `2 ^ 62`, and the answer's unit word must be below `2 ^ 63`.
A graph answer in this range gives a successful program halt with the same value, units, return data, return program ID
and bytes outside stack and heap. A miss promises nothing.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims}

/-! ## A tree -/

/-- `k` steps of the machine. -/
inductive Steps (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → VmState → Prop
  | nil (p) : Steps P sys 0 p p
  | cons {k p q r} : stepInsn P sys p = .cont q → Steps P sys k q r → Steps P sys (k + 1) p r

theorem Steps.trans {j k : Nat} {p q r : VmState} (h : Steps P sys j p q) (g : Steps P sys k q r) : Steps P sys (j + k) p r := by
  induction h with
  | nil => simpa using g
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih g)

theorem Steps.run {k n : Nat} {p q : VmState} (h : Steps P sys k p q) : runFuel P sys (k + n) p = runFuel P sys n q := by
  induction h with
  | nil => simp
  | cons h _ ih => rw [Nat.add_right_comm, runFuel, h]; exact ih

/-- The machine comes from one state to the other. -/
def Reach (P : VerifiedProgram) (sys : SyscallHandler) (p q : VmState) : Prop := ∃ k, Steps P sys k p q

theorem Reach.refl (p : VmState) : Reach P sys p p := ⟨0, .nil p⟩
theorem Reach.cons {p q r : VmState} (h : stepInsn P sys p = .cont q) : Reach P sys q r → Reach P sys p r := fun ⟨k, g⟩ => ⟨k + 1, .cons h g⟩
theorem Reach.trans {p q r : VmState} : Reach P sys p q → Reach P sys q r → Reach P sys p r := fun ⟨_, h⟩ ⟨_, g⟩ => ⟨_, Steps.trans h g⟩

/-- `k` less, in 64 bits. -/
def less (u : UInt64) (k : Nat) : UInt64 := u - UInt64.ofNat k

theorem sub_two (u a b : UInt64) : u - a - b = u - (a + b) := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
theorem sub_one' (u : UInt64) : u + (0 - 1) = u - 1 := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_ofNat]; bv_omega

theorem less_zero (u : UInt64) : less u 0 = u := by simp [less]
theorem less_less (u : UInt64) (j k : Nat) : less (less u j) k = less u (j + k) := by
  simp only [less, UInt64.ofNat_add, sub_two]
theorem less_succ (u : UInt64) (k : Nat) : less u (k + 1) = less (u + (0 - 1)) k := by
  rw [Nat.add_comm, ← less_less, sub_one']; rfl
theorem less_charge (u : UInt64) (k : Nat) : less u (k + charge) = less (u + (0 - 11)) k := by
  have e : less u charge = u + (0 - 11) := by
    show u - 11 = u + (0 - 11)
    apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_ofNat]; bv_omega
  rw [Nat.add_comm, ← less_less, e]
theorem less_toNat (u : UInt64) (k : Nat) (h : k < 2 ^ 64) : (less u k).toNat = (u.toNat + (2 ^ 64 - k)) % 2 ^ 64 := by
  have : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' h
  rw [less, UInt64.toNat_sub, this, Nat.add_comm]

/-- The units a tree's result names: `k` less than at its start. -/
def Units (A : Array KSt) (u : UInt64) (k : Nat) : Res → Prop
  | .jump j ρ' _ => ∃ (τ : KSt) (v : Vl), A[j]? = some τ ∧ ρ'.size = τ.n ∧ τ.units = some v ∧ v.ok ρ'.size = true ∧ v.ev ρ' = less u k
  | .done _ v _ => v = less u k
  | .call _ _ v _ _ _ _ => 0 < k ∧ v = less u k

/-- The return data is as it was. -/
def SameData (p q : VmState) : Prop := q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId

/-- What a verified handover cut leaves in memory at `c.hoBase`: all 11 registers, all suspended
    frames' `r6..r9`, `handoverMagic` at `c.sentinelAddr`, exact agreement with `q.mem` outside
    `[c.hoBase, c.hoBase + c.bytes)`, and `q.mem` is zero across `[c.hoBase, 0x200000000 + L.stack)`. -/
structure HandoverMem (L : Lims) (c : HandoverCut) (q : VmState) (m : GuestMem) : Prop where
  psz : q.regs.size = 11
  regs : ∀ r, r < 11 → m.load .b8 (c.hoBase + (8 * r).toUInt64) = some q.regs[r]!
  flen : q.frames.size = c.frames.length
  frames : ∀ k (hk : k < c.frames.length),
    let cf := q.frames.toList.reverse[k]!
    let exp := c.frames[k]
    cf.returnPc = exp.1 ∧ cf.savedR10 = exp.2 ∧
    m.load .b8 (c.hoBase + (8 * (11 + 4 * k)).toUInt64) = some cf.savedR6 ∧
    m.load .b8 (c.hoBase + (8 * (11 + 4 * k + 1)).toUInt64) = some cf.savedR7 ∧
    m.load .b8 (c.hoBase + (8 * (11 + 4 * k + 2)).toUInt64) = some cf.savedR8 ∧
    m.load .b8 (c.hoBase + (8 * (11 + 4 * k + 3)).toUInt64) = some cf.savedR9
  sentinel : m.load .b8 c.sentinelAddr = some handoverMagic
  mem : MemRel (InStale [(c.hoBase.toNat, c.hoBase.toNat + c.bytes)]) m q.mem
  zeroAbove : ∀ a, c.hoBase.toNat ≤ a → a < 0x200000000 + L.stack → ZeroAt q.mem a

/-- What `.done r _ m'` establishes for `L`: normal program halt when `L.cut = none`, or either
    normal halt (with zero sentinel) or verified handover at `c.pc` when `L.cut = some c`. -/
def DoneAt (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (p : VmState) (k : Nat) (r : UInt64) (m' : GuestMem) : Prop :=
  match L.cut with
  | none => ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = r ∧ z.cu.toInt = p.cu.toInt - k ∧ SameData p z ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem m'
  | some c =>
    (m'.load .b8 c.sentinelAddr = some 0 ∧ ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = r ∧ z.cu.toInt = p.cu.toInt - k ∧ SameData p z ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem m') ∨
    (∃ q, Reach P sys p q ∧ q.pc = c.pc ∧ q.cu.toInt = p.cu.toInt - k ∧ SameData p q ∧ World L q.mem ∧ HandoverMem L c q m')

/-- What the program does while the graph runs a tree, for `k` units. The last instruction is the call, exit, or handover cut. -/
def Does (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (C : CallSpec) (A : Array KSt) (p : VmState) (k : Nat) : Res → Prop
  | .jump j ρ' m' => ∃ q, Reach P sys p q ∧ q.cu.toInt = p.cu.toInt - k ∧ SameData p q ∧ ∀ τ, A[j]? = some τ → KRel L τ ρ' m' q
  | .done r _ m' => DoneAt P sys L p k r m'
  | .call h rs v j args ρ' m' => ∃ q σ regs u, Reach P sys p q ∧ 0 < q.cu ∧ q.cu.toInt = p.cu.toInt - (k - 1 : Nat) ∧ SameData p q ∧ KRel L σ ρ' m' q ∧
      callOk P C A σ (.call h regs u j args) = true ∧ rs = regs.map (·.ev ρ') ∧ v = u.ev ρ'

/-- Not a jump: then the last instruction is counted. -/
def Res.ends : Res → Prop
  | .jump .. => False
  | _ => True

/-- Only `.call` requires strictly positive `k` (since `k - 1` steps precede the call). -/
def Res.isCall : Res → Prop
  | .call .. => True
  | _ => False

/-- An instruction that takes `c` units, in front. -/
theorem Does.cons {C : CallSpec} {A : Array KSt} {p q : VmState} {k c : Nat} (h : stepInsn P sys p = .cont q) (hcu : q.cu.toInt = p.cu.toInt - c) (hd : SameData p q) :
    ∀ {res : Res}, (res.isCall → 0 < k) → Does P sys L C A q k res → Does P sys L C A p (k + c) res := by
  have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans hd.1, h.2.trans hd.2⟩
  intro res
  cases res with
  | jump j ρ' m' =>
    rintro - ⟨z, h1, h2, h3, h4⟩
    exact ⟨z, .cons h h1, by omega, tr h3, h4⟩
  | done r v m' =>
    rintro - hd'
    unfold Does DoneAt at hd' ⊢
    generalize L.cut = cutOpt at hd' ⊢
    cases cutOpt with
    | none =>
      obtain ⟨z, w, h1, h2, h3, h4, h5, h6⟩ := hd'
      exact ⟨z, w, .cons h h1, h2, h3, by omega, tr h5, h6⟩
    | some cut =>
      rcases hd' with ⟨hs, z, w, h1, h2, h3, h4, h5, h6⟩ | ⟨z, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨hs, z, w, .cons h h1, h2, h3, by omega, tr h5, h6⟩
      · exact .inr ⟨z, .cons h h1, h2, by omega, tr h4, h5, h6⟩
  | call x rs v j args ρ' m' =>
    rintro hk ⟨z, σ, regs, u, h1, h2, h3, h4, h5⟩
    have := hk trivial
    exact ⟨z, σ, regs, u, .cons h h1, h2, by omega, tr h4, h5⟩

theorem kstep_notcall {σ : KSt} {t : GTree} {nxt : Next} (h : kstep P L σ t = some nxt) (x : UInt32) : P.insns[σ.pc]! ≠ some (.callSyscall x) := by
  intro e
  unfold kstep at h
  split at h
  · cases h
  · rw [e] at h; cases h

/-- Only a system call touches the return data. -/
theorem step_data {p q : VmState} (h : stepInsn P sys p = .cont q) (hi : ∀ x, P.insns[p.pc]! ≠ some (.callSyscall x)) : SameData p q := by
  unfold stepInsn at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i i hp
    dsimp only at h
    cases i <;> dsimp only at h <;>
      first
      | exact absurd hp (hi _)
      | (cases h; exact ⟨rfl, rfl⟩)
      | (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)

theorem MemRel.symm {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) : MemRel S g p :=
  ⟨h.lay.symm, fun ix i hi hn => by
    have e := h.lay.reg ix
    rw [← e.2.1] at hi; rw [← e.1] at hn
    exact (h.byte ix i hi hn).symm⟩

private theorem mapIdx_cutStores_cons (base : UInt64) (off : Nat) (x : Vl) (rest : List Vl) :
    ((x :: rest).mapIdx fun i v => GOp.store .b8 (.k (base + (8 * (off + i)).toUInt64)) v) =
      GOp.store .b8 (.k (base + (8 * off).toUInt64)) x ::
        (rest.mapIdx fun i v => GOp.store .b8 (.k (base + (8 * (off + 1 + i)).toUInt64)) v) := by
  apply List.ext_getElem?
  intro idx
  cases idx with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_mapIdx, List.getElem?_cons_succ]
    cases rest[i]? with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      rw [show off + (i + 1) = off + 1 + i by omega]

private theorem gops_cutStores {ver : Version} {base : UInt64} :
    ∀ (off : Nat) (ws : List Vl) {ρ ρ' : Vals} {m m' : GuestMem},
      base.toNat + 8 * (off + ws.length) < 2 ^ 64 →
      gops ver (ws.mapIdx fun i x => GOp.store .b8 (.k (base + (8 * (off + i)).toUInt64)) x) ρ m = some (ρ', m') →
      ρ' = ρ ∧
      MemRel (InStale [(base.toNat + 8 * off, base.toNat + 8 * (off + ws.length))]) m' m ∧
      ∀ i (hi : i < ws.length), m'.load .b8 (base + (8 * (off + i)).toUInt64) = some ((ws[i]'hi).ev ρ)
  | off, [], ρ, ρ', m, m', _, h => by
    simp only [List.mapIdx_nil, gops, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .refl _ _, fun _ hi => by simp at hi⟩
  | off, x :: rest, ρ, ρ', m, m', hlt, h => by
    rw [mapIdx_cutStores_cons] at h
    simp only [gops, gop, Vl.ev, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ρ₁, m₁⟩, ⟨m₁', hm₁, hpair⟩, hrest⟩ := h
    cases hpair
    simp only [List.length_cons] at hlt
    have hadd : (base + (8 * off).toUInt64).toNat = base.toNat + 8 * off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show 8 * off < 2 ^ 64; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨heq, hrel, hloads⟩ := gops_cutStores (off + 1) rest (by omega) hrest
    dsimp only at heq hrel hloads
    subst ρ'
    refine ⟨rfl, ?_, ?_⟩
    · have hs' : MemRel (InStale [(base.toNat + 8 * off, base.toNat + 8 * (off + (rest.length + 1)))]) m₁ m :=
        (MemRel.refl _ m).store_left hm₁ fun i hi => by
          change i < 8 at hi
          exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      have hr' : MemRel (InStale [(base.toNat + 8 * off, base.toNat + 8 * (off + (rest.length + 1)))]) m' m₁ :=
        hrel.mono fun a ⟨s, hs0, h1, h2⟩ => by
          simp only [List.mem_singleton] at hs0; subst hs0
          exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      exact hr'.trans hs'
    · intro i hi
      cases i with
      | zero =>
        have hdisj : ∀ j, j < (MemWidth.b8).bytes.toNat →
            ¬ InStale [(base.toNat + 8 * (off + 1), base.toNat + 8 * (off + 1 + rest.length))] ((base + (8 * off).toUInt64).toNat + j) := by
          intro j hj ⟨s, hs0, h1, h2⟩
          simp only [List.mem_singleton] at hs0; subst hs0
          change j < 8 at hj
          omega
        have hld := hrel.load .b8 (base + (8 * off).toUInt64) hdisj
        have hself := load_after_self hm₁
        have htop : x.ev ρ &&& top .b8 = x.ev ρ := and_top_of_le (w := .b8) (u64_hi _)
        change _ = some (x.ev ρ &&& top .b8) at hself
        rw [htop] at hself
        simpa [Nat.add_zero] using hld.trans hself
      | succ i =>
        have hi' : i < rest.length := by simp only [List.length_cons] at hi; omega
        have h1 := hloads i hi'
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

private theorem cutFrameVals_sound {ρ : Vals} :
    ∀ {kfs : List KFrame} {cfs : List (Nat × UInt64)} {fs : List Vl} {pfs : List CallFrame},
      cutFrameVals kfs cfs = some fs →
      FramesAre ρ kfs pfs →
      fs.length = 4 * cfs.length ∧
      pfs.length = cfs.length ∧
      ∀ k (hk : k < cfs.length),
        let cf := pfs[k]!
        let exp := cfs[k]
        cf.returnPc = exp.1 ∧ cf.savedR10 = exp.2 ∧
        (fs[4 * k]!).ev ρ = cf.savedR6 ∧
        (fs[4 * k + 1]!).ev ρ = cf.savedR7 ∧
        (fs[4 * k + 2]!).ev ρ = cf.savedR8 ∧
        (fs[4 * k + 3]!).ev ρ = cf.savedR9
  | [], [], fs, pfs, h, hfa => by
    cases h; cases hfa
    exact ⟨rfl, rfl, fun _ hk => by simp at hk⟩
  | _ :: _, [], _, _, h, _ | [], _ :: _, _, _, h, _ => by cases h
  | kf :: kfs, (ret, r10) :: cfs, fs, pfs, h, hfa => by
    cases hfa with
    | cons hf hrest =>
      unfold cutFrameVals at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        obtain ⟨⟨hret, hretlt⟩, hr10⟩ := hcond
        split at h
        · rename_i v6 v7 v8 v9 rest h6 h7 h8 h9 htail
          cases h
          obtain ⟨hlen, hplen, hih⟩ := cutFrameVals_sound htail hrest
          obtain ⟨⟨_, hret_ev⟩, hr6, hr7, hr8, hr9, hr10_eq⟩ := hf
          rw [hret] at hret_ev
          have hret_eq := hret_ev.trans (UInt64.toNat_ofNat_of_lt' hretlt)
          refine ⟨by simp [hlen]; omega, by simp [hplen], fun k hk => ?_⟩
          cases k with
          | zero =>
            simp only [List.getElem!_cons_zero, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
            exact ⟨hret_eq, hr10_eq.trans hr10, (hr6 v6 h6).2.symm, (hr7 v7 h7).2.symm, (hr8 v8 h8).2.symm, (hr9 v9 h9).2.symm⟩
          | succ k =>
            have hk' : k < cfs.length := by simp only [List.length_cons] at hk; omega
            have hsub := hih k hk'
            exact hsub
        · cases h
      · cases h

private theorem mapM_range_regs {σ : KSt} {rs : List Vl}
    (h : (List.range 11).mapM (fun r => σ.regs.getD r none) = some rs) :
    rs.length = 11 ∧ ∀ r, r < 11 → σ.regs.getD r none = some (rs[r]!) := by
  have go : ∀ (l : List Nat) (out : List Vl),
      l.mapM (fun r => σ.regs.getD r none) = some out →
      out.length = l.length ∧ ∀ i (hi : i < l.length), σ.regs.getD (l[i]'hi) none = some (out[i]!) := by
    intro l
    induction l with
    | nil => intro out hm; cases hm; exact ⟨rfl, fun _ hi => by simp at hi⟩
    | cons a l ih =>
      intro out hm
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
      obtain ⟨v, hv, rest, hrest, rfl⟩ := hm
      obtain ⟨hlen, hget⟩ := ih rest hrest
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hv
      | succ i => exact hget i (by simp at hi; omega)
  obtain ⟨hlen, hget⟩ := go (List.range 11) rs h
  refine ⟨by simpa using hlen, fun r hr => ?_⟩
  have := hget r (by simpa using hr)
  simpa [List.getElem_range] using this

set_option maxRecDepth 4000 in
/-- **A tree**: the program follows it to its end. -/
theorem tracks_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {A : Array KSt} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    {n : Nat} {σ : KSt} {t : GTree} (h : Tracks P L C A n σ t) : ∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t ρ m = some res → ρ.size = σ.n →
      σ.units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
  -- one instruction, and what comes behind it
  have one : ∀ {n : Nat} {σ σ' : KSt} {t t'' : GTree}, (∀ x, P.insns[σ.pc]! ≠ some (.callSyscall x)) → (∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t'' ρ m = some res →
        ρ.size = σ'.n → σ'.units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ' ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res) →
      ∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, Follow P sys L σ σ' t t'' ρ m → gtree P.version t ρ m = some res → σ.units = some v → v.ok ρ.size = true →
      ∃ k, k ≤ n + 1 ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
    intro n σ σ' t t'' hns ih ρ m res v ⟨ρ', m', f1, f2, f3, _, _, f4⟩ ht hv hu
    obtain ⟨v', u0, u1, u2⟩ := f3 v hv hu
    obtain ⟨k, h1, h2, h3⟩ := ih (f1.symm.trans ht) f2 u0 u1
    rw [u2] at h2
    have hcall : res.isCall → 0 < k := by
      intro hc
      cases res with
      | jump | done => cases hc
      | call => exact h2.1
    refine ⟨k + 1, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump j r q => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_succ]; exact a5⟩
      | done r v q => rw [Units, less_succ]; exact h2
      | call c rs v j args r q => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
    · have hpos := cu_steps hcu (Nat.succ_pos k)
      obtain ⟨p', s1, s2, s3⟩ := f4 p hpos hr
      have hcu' : p'.cu.toInt = p.cu.toInt - 1 := by rw [s2]; exact cu_pred hpos
      exact Does.cons (c := 1) s1 hcu' (step_data s1 (by rw [hr.pc]; exact hns)) hcall (h3 p' s3 (by omega))
  induction h with
  | miss => intro ρ m res v ht; simp [gtree] at ht
  | @jump n σ j args τ hτ h =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, Option.some.injEq] at ht
    subst ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hA _ τ hτ).2
    obtain ⟨g1, g2, v', g3, g4⟩ := entails_units (ρ := ρ) (hA _ τ hτ).1 h hw
    rw [hv] at g3; cases g3
    refine ⟨0, by omega, ⟨τ, w, hτ, g1, hw, g2, by rw [less_zero]; exact g4⟩, fun p hr _ => ⟨p, .refl p, by simp, ⟨rfl, rfl⟩, fun τ' hτ' => ?_⟩⟩
    rw [hτ] at hτ'; cases hτ'
    exact entails_sound (hA _ τ hτ).1 h hr
  | call h =>
    intro ρ m res v ht hn hv hu
    have hok := h
    unfold callOk at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨-, h5⟩, -⟩, -⟩ := h
      simp only [gtree, Option.some.injEq] at ht
      subst ht
      refine ⟨1, by omega, ⟨by omega, ?_⟩, fun p hr hcu => ⟨p, _, _, _, .refl p, cu_steps hcu (by omega), by simp, ⟨rfl, rfl⟩, hr, hok, rfl, rfl⟩⟩
      rw [hv] at h5
      simp only [Option.map_some, Option.some.injEq] at h5
      rw [h5, Vl.ev_plus, show 1 = 0 + 1 from rfl, less_succ, less_zero]
    · cases h
  | one hs _ ih =>
    intro ρ m res v ht hn hv hu
    rcases kstep_sound (sys := sys) (m := m) hg hs hn with g | g
    · rw [g.1] at ht; cases ht
    · exact one (kstep_notcall hs) ih g ht hv hu
  | two hs _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    rcases kstep_sound (sys := sys) (m := m) hg hs hn with g | g
    · exact one (kstep_notcall hs) ih₁ g ht hv hu
    · exact one (kstep_notcall hs) ih₂ g ht hv hu
  | ops hs _ ih =>
    intro ρ m res v ht hn hv hu
    rcases ops_sound (sys := sys) (m := m) hg hs hn _ with g | g
    · rw [g.1] at ht; cases ht
    · exact one (kstep_notcall hs) ih g ht hv hu
  | halt hs hcut =>
    intro ρ m res v ht hn hv hu
    obtain ⟨r, u, e1, e2, e3⟩ := kstep_sound (sys := sys) (m := m) hg hs hn
    rw [e1] at ht; cases ht
    refine ⟨1, by omega, by rw [Units, show 1 = 0 + 1 from rfl, less_succ, less_zero]; exact e2 v hv, fun p hr hcu => ?_⟩
    have hpos := cu_steps hcu (by omega)
    obtain ⟨q, s1, s2, s3, sd, s4, s5⟩ := e3 p hpos hr
    unfold Does DoneAt
    cases hlc : L.cut with
    | none => exact ⟨p, q, .refl p, s1, s2, by rw [s3, cu_pred hpos]; rfl, sd, s4, s5⟩
    | some c =>
      refine .inl ⟨?_, p, q, .refl p, s1, s2, by rw [s3, cu_pred hpos]; rfl, sd, s4, s5⟩
      unfold cutExitOk at hcut; rw [hlc] at hcut
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcut
      obtain ⟨⟨hstk, s, hs_mem, hs1, hs2⟩, hfr⟩ := hcut
      unfold HandoverCut.stackOk at hstk
      simp only [decide_eq_true_eq] at hstk
      have hsent : c.sentinelAddr.toNat = c.hoBase.toNat + 8 * (11 + 4 * c.frames.length) := by
        unfold HandoverCut.sentinelAddr HandoverCut.bytes HandoverCut.words at *
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show 8 * (11 + 4 * c.frames.length) < 2 ^ 64; omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hown : L.own c.sentinelAddr.toNat 8 = true := by
        unfold Lims.own HandoverCut.bytes HandoverCut.words at *
        rw [Bool.or_eq_true, decide_eq_true_eq]; exact .inl ⟨by omega, by omega⟩
      have hzero : ∀ i, i < (MemWidth.b8).bytes.toNat → ZeroAt p.mem (c.sentinelAddr.toNat + i) := fun i hi =>
        FirstAt.zero (Lims.own_addr hown (by omega) (by change i < 8 at hi; omega))
          (hr.zero _ ⟨s, hs_mem, by omega, by change i < 8 at hi; omega⟩)
      have hpm := load_blank (c := c.sentinelAddr) (w := .b8) hr.world hown hzero
      have heq := hr.mem.load .b8 c.sentinelAddr (fresh_sound hr.bnds hfr)
      rw [← heq, hpm]
  | @cut n σ c vs u hlc hcv hsu =>
    intro ρ m res v ht hn hv hu
    rw [hv] at hsu; cases hsu
    rw [gtree_wrap, Option.bind_eq_some_iff] at ht
    obtain ⟨⟨ρ', m'⟩, hgops, hdone⟩ := ht
    simp only [gtree, Option.some.injEq] at hdone
    subst hdone
    unfold cutVals at hcv
    split at hcv
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hcond
      obtain ⟨⟨⟨hpc, hst⟩, hstk⟩, hfree⟩ := hcond
      unfold HandoverCut.stackOk at hstk; simp only [decide_eq_true_eq] at hstk
      split at hcv
      · rename_i rs fs hrs hfs
        cases hcv
        obtain ⟨hrslen, hrsget⟩ := mapM_range_regs hrs
        have hlen_fs : fs.length = 4 * c.frames.length := by
          have go : ∀ kfs cfs fs, cutFrameVals kfs cfs = some fs → fs.length = 4 * cfs.length := by
            intro kfs
            induction kfs with
            | nil => intro cfs fs h; cases cfs <;> cases h; rfl
            | cons kf kfs ih =>
              intro cfs fs h
              cases cfs with
              | nil => cases h
              | cons cf cfs =>
                unfold cutFrameVals at h
                split at h
                · split at h
                  · rename_i rest ht
                    cases h
                    have := ih _ _ ht
                    simp [this]; omega
                  · cases h
                · cases h
          exact go _ _ _ hfs
        have hvslen : (rs ++ fs ++ [Vl.k handoverMagic]).length = c.words := by
          simp [HandoverCut.words, hrslen, hlen_fs]; omega
        have hlt64 : c.hoBase.toNat + 8 * (0 + (rs ++ fs ++ [Vl.k handoverMagic]).length) < 2 ^ 64 := by
          rw [Nat.zero_add, hvslen]; unfold HandoverCut.bytes at hstk; omega
        have hgops' : gops P.version ((rs ++ fs ++ [Vl.k handoverMagic]).mapIdx fun i x =>
            GOp.store .b8 (.k (c.hoBase + (8 * (0 + i)).toUInt64)) x) ρ m = some (ρ', m') := by
          simpa only [cutStores, Nat.zero_add] using hgops
        obtain ⟨heq, hrel, hloads⟩ := gops_cutStores 0 (rs ++ fs ++ [Vl.k handoverMagic]) hlt64 hgops'
        subst ρ'
        refine ⟨0, Nat.zero_le _, by rw [Units, less_zero], fun p hr _ => ?_⟩
        unfold Does DoneAt; rw [hlc]
        refine .inr ⟨p, .refl p, hr.pc.trans hpc, by simp, ⟨rfl, rfl⟩, hr.world, ?_⟩
        obtain ⟨_, hplen, hfr_spec⟩ := cutFrameVals_sound hfs hr.frames
        have hrel_p : MemRel (InStale [(c.hoBase.toNat, c.hoBase.toNat + c.bytes)]) m' p.mem := by
          have hm' : MemRel (InStale [(c.hoBase.toNat, c.hoBase.toNat + c.bytes)]) m' m := by
            simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, hvslen, HandoverCut.bytes] using hrel
          have hpm : MemRel (InStale []) m p.mem := by have hm := hr.mem; rw [hst] at hm; exact hm.symm
          exact hm'.trans (hpm.mono fun _ ⟨_, hx, _⟩ => nomatch hx)
        refine
          { psz := hr.psz
            regs := fun r hr11 => by
              have hld := hloads r (by simp [hrslen]; omega)
              have hget : (rs ++ fs ++ [Vl.k handoverMagic])[r]'(by simp [hrslen]; omega) = rs[r]'(by omega) := by
                rw [List.getElem_append_left (by simp [hrslen]; omega), List.getElem_append_left (by omega)]
              rw [Nat.zero_add, hget] at hld
              rw [hld, (hr.regs r hr11 _ (hrsget r hr11)).2, getElem!_pos rs r (by omega)]
            flen := by simpa [Array.length_toList] using hplen
            frames := fun k hk => by
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfr_spec k hk
              have idx_eq : ∀ j (_ : j < 4),
                  (rs ++ fs ++ [Vl.k handoverMagic])[11 + 4 * k + j]'(by simp [hrslen, hlen_fs]; omega) = fs[4 * k + j]! := by
                intro j hj
                rw [getElem!_pos fs _ (by omega), List.getElem_append_left (by simp [hrslen, hlen_fs]; omega),
                    List.getElem_append_right (by omega)]
                congr 1; omega
              have ld_at : ∀ j, j < 4 → m'.load .b8 (c.hoBase + (8 * (11 + 4 * k + j)).toUInt64) = some ((fs[4 * k + j]!).ev ρ) := by
                intro j hj
                have hld := hloads (11 + 4 * k + j) (by simp [hrslen, hlen_fs]; omega)
                rw [Nat.zero_add, idx_eq j hj] at hld
                exact hld
              exact ⟨h1, h2, (ld_at 0 (by decide)).trans (congrArg some h3), (ld_at 1 (by decide)).trans (congrArg some h4),
                (ld_at 2 (by decide)).trans (congrArg some h5), (ld_at 3 (by decide)).trans (congrArg some h6)⟩
            sentinel := by
              have hld := hloads (11 + 4 * c.frames.length) (by simp [hrslen, hlen_fs])
              have hget : (rs ++ fs ++ [Vl.k handoverMagic])[11 + 4 * c.frames.length]'(by simp [hrslen, hlen_fs]) = .k handoverMagic := by
                rw [List.getElem_append_right (by simp [hrslen, hlen_fs])]
                simp [hrslen, hlen_fs]
              rw [Nat.zero_add, hget] at hld
              exact hld
            mem := hrel_p
            zeroAbove := fun a ha1 ha2 => by
              unfold KSt.cutAboveFree at hfree
              simp only [List.any_eq_true, decide_eq_true_eq] at hfree
              obtain ⟨s, hs_mem, hs1, hs2⟩ := hfree
              exact FirstAt.zero (.inl ⟨by omega, ha2⟩) (hr.zero a ⟨s, hs_mem, by omega, by omega⟩) }
      · cases hcv
    · cases hcv
  | @bytes n σ ps last σ' os t hs _ ih =>
    intro ρ m res v ht hn hv hu
    rw [gtree_wrap, Option.bind_eq_some_iff] at ht
    obtain ⟨q, hq, ht⟩ := ht
    obtain ⟨g1, g2, g3, g4⟩ := direct_sound hC hs hn hq
    obtain ⟨u1, u2⟩ := g2 v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht g1 (by rw [g3, hv]; rfl) (Vl.ok_plus (0 - 11) u1)
    rw [Vl.ev_plus, u2] at h2
    have hcall : res.isCall → 0 < k := by
      intro hc
      cases res with
      | jump | done => cases hc
      | call => exact h2.1
    refine ⟨k + charge, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump j r q => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_charge]; exact a5⟩
      | done r v q => rw [Units, less_charge]; exact h2
      | call c rs v j args r q => exact ⟨by have := h2.1; omega, by rw [less_charge]; exact h2.2⟩
    · have hch : charge = 11 := rfl
      obtain ⟨p', s1, s2, s3, s4, s5⟩ := g4 p hr (by omega)
      exact Does.cons (c := charge) s1 (by omega) ⟨s3, s4⟩ hcall (h3 p' s5 (by omega))
  | @peek n σ w a t ha hf _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := ht
    have ha : a.ok ρ.size = true := by rw [hn]; exact ha
    obtain ⟨u1, u2⟩ := Grows.push ρ x v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [KSt.peek, (bound_same _ _ _ _).1]; simp [hn]) (by rw [KSt.peek, (bound_same _ _ _ _).2]; exact hv) u1
    refine ⟨k, by omega, by rw [← u2]; exact h2, fun p hr hcu => h3 p ?_ hcu⟩
    have K := hr.push x
    have ev : (Vl.v σ.n 0).ev (ρ.push x) = x := by rw [← hn]; exact Vl.ev_new ρ x
    refine KRel.bound (σ := { σ with n := σ.n + 1, cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells }) { K with cells := fun c hc => ?_ } (by simp [Vl.ok, hn]) (UInt64.zero_le) (by rw [ev]; exact load_le hx)
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨(Grows.push ρ x a ha).1, by simp [Vl.ok, hn], ?_⟩
      show p.mem.load w (a.ev (ρ.push x)) = some ((Vl.v σ.n 0).ev (ρ.push x))
      rw [Vl.ev_push ha, hr.mem.load w _ (fresh_sound hr.bnds hf), hx, ← hn, Vl.ev_new]
    · exact (hr.cells c hc).push x
  | @pay n σ w a x t ho _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨m', hm, rfl⟩, ht⟩ := ht
    obtain ⟨e1, e2⟩ := pay_same σ w a
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [e1]; exact hn) (by rw [e2]; exact hv) hu
    exact ⟨k, by omega, h2, fun p hr hcu => h3 p (hr.pay ho hm) hcu⟩
  | @ask n σ w32 c a b yes no ha hb _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    have half : ∀ (s : Bool) (t' : GTree), jccV w32 c (a.ev ρ) (b.ev ρ) = s → gtree P.version t' ρ m = some res → (∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t' ρ m = some res →
          ρ.size = (σ.side w32 c a b s).n → (σ.side w32 c a b s).units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧
            ∀ p, KRel L (σ.side w32 c a b s) ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res) →
        ∃ k, k ≤ n + 1 ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
      intro s t' hj ht' ih
      obtain ⟨v', u1, u2, u3⟩ := side_units hj hv hu
      obtain ⟨k, h1, h2, h3⟩ := ih ht' (hn.trans (side_n ..).symm) u1 u2
      exact ⟨k, by omega, by rw [← u3]; exact h2, fun p hr hcu => h3 p (hr.side (by rw [hn]; exact ha) (by rw [hn]; exact hb) hj) hcu⟩
    simp only [gtree] at ht
    split at ht
    · rename_i hj; exact half true yes hj ht ih₁
    · rename_i hj; exact half false no (by simpa using hj) ht ih₂

/-! ## The graph -/

set_option maxRecDepth 4000 in
/-- **From call to call**: the program follows the graph from node to node, to a call or its end. -/
theorem gseg_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {G : Graph} {A : Array KSt} {F : Nat} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L C A F τ (G.nodes.getD j .miss)) {res : Res} :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (τ : KSt) (v : Vl), gseg P.version G n j ρ m = some res → A[j]? = some τ → ρ.size = τ.n → τ.units = some v → v.ok ρ.size = true →
      res.ends ∧ ∃ k, k ≤ n * F ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L τ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [gseg] at h
  | n + 1, j, ρ, m, τ, v, h, hτ, hn, hv, hu => by
    unfold gseg at h
    split at h
    · rename_i j' ρ' m₁ ht
      obtain ⟨k, h1, ⟨τ', v', g1, g2, gv, g3, g4⟩, h3⟩ := tracks_sound hg hC hA (hc _ τ hτ) ht hn hv hu
      obtain ⟨he, l, i2, i3, i4⟩ := gseg_sound hg hC hA hc n j' ρ' m₁ τ' v' h g1 g2 gv g3
      refine ⟨he, k + l, by rw [Nat.succ_mul]; omega, ?_, fun p hr hcu => ?_⟩
      · cases res with
        | jump => cases he
        | done r v q => exact i3.trans (by rw [g4, less_less])
        | call c rs v j args r q => exact ⟨by have := i3.1; omega, by rw [i3.2, g4, less_less]⟩
      obtain ⟨q, s1, s2, s3, s4⟩ := h3 p hr (by omega)
      have := i4 q (s4 τ' g1) (by omega)
      have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans s3.1, h.2.trans s3.2⟩
      cases res with
      | jump => cases he
      | done r v m' =>
        unfold Does DoneAt at this ⊢
        generalize L.cut = cutOpt at this ⊢
        cases cutOpt with
        | none =>
          obtain ⟨q', z, t1, t2, t3, t4, t5, t6⟩ := this
          exact ⟨q', z, s1.trans t1, t2, t3, by omega, tr t5, t6⟩
        | some cut =>
          rcases this with ⟨hs0, q', z, t1, t2, t3, t4, t5, t6⟩ | ⟨q', t1, t2, t3, t4, t5, t6⟩
          · exact .inl ⟨hs0, q', z, s1.trans t1, t2, t3, by omega, tr t5, t6⟩
          · exact .inr ⟨q', s1.trans t1, t2, by omega, tr t4, t5, t6⟩
      | call c rs v j args r m' =>
        have hl := i3.1
        obtain ⟨q', σ, regs, u, t1, t2, t3, t4, t5⟩ := this
        exact ⟨q', σ, regs, u, s1.trans t1, t2, by omega, tr t4, t5⟩
    · rename_i hnj
      have he : res.ends := by
        cases res with
        | jump j' ρ' m' => exact absurd h (hnj j' ρ' m')
        | done => trivial
        | call => trivial
      obtain ⟨k, h1, h2, h3⟩ := tracks_sound hg hC hA (hc _ τ hτ) h hn hv hu
      exact ⟨he, k, by rw [Nat.succ_mul]; omega, h2, h3⟩

theorem toUInt64_nonneg {c : Int64} (h : 0 ≤ c.toInt) : (c.toUInt64.toNat : Int) = c.toInt := by
  have h1 : c.toUInt64.toNat = c.toBitVec.toNat := rfl
  have h2 : c.toInt = c.toBitVec.toInt := rfl
  have h3 := c.toBitVec.isLt
  have h4 := BitVec.toInt_eq_toNat_cond c.toBitVec
  rw [h1, h2]
  rw [h2] at h
  split at h4 <;> omega

theorem toInt64_nonneg {u : UInt64} (h : u.toNat < 2 ^ 63) : 0 ≤ u.toInt64.toInt := by
  have h2 : u.toInt64.toInt = u.toBitVec.toInt := rfl
  have h1 : u.toBitVec.toNat = u.toNat := rfl
  have h4 := BitVec.toInt_eq_toNat_cond u.toBitVec
  rw [h2]
  split at h4 <;> omega

/-- Units that did not go below zero were there. -/
theorem paid {c : Int64} {k : Nat} {u : UInt64} (hc : 0 ≤ c.toInt) (hk : k < 2 ^ 62) (hu : u = less c.toUInt64 k) (h : u.toNat < 2 ^ 63) : (k : Int) ≤ c.toInt ∧ (u.toNat : Int) = c.toInt - k := by
  have hx := less_toNat c.toUInt64 k (by omega)
  rw [← hu] at hx
  have hv := toUInt64_nonneg hc
  have := Int64.toInt_lt c
  omega

/-- Postcondition of `grun_sound`, parametric over `L.cut`. -/
def DoneOut (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (p : VmState) (out : Outcome) : Prop :=
  match L.cut with
  | none => ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧ z.returnProgramId = out.returnProgramId ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem out.mem
  | some c =>
    (out.mem.load .b8 c.sentinelAddr = some 0 ∧ ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧ z.returnProgramId = out.returnProgramId ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem out.mem) ∨
    (∃ q, Reach P sys p q ∧ q.pc = c.pc ∧ q.cu.toUInt64 = out.units ∧ q.returnData = out.returnData ∧ q.returnProgramId = out.returnProgramId ∧ World L q.mem ∧ HandoverMem L c q out.mem)

private theorem DoneOut.prefix {p q : VmState} {out : Outcome} (h1 : Reach P sys p q) (h2 : DoneOut P sys L q out) : DoneOut P sys L p out := by
  unfold DoneOut at h2 ⊢
  generalize L.cut = cutOpt at h2 ⊢
  cases cutOpt with
  | none => obtain ⟨q', z, u1, u2⟩ := h2; exact ⟨q', z, h1.trans u1, u2⟩
  | some c =>
    rcases h2 with ⟨hs, q', z, u1, u2⟩ | ⟨q', u1, u2⟩
    · exact .inl ⟨hs, q', z, h1.trans u1, u2⟩
    · exact .inr ⟨q', h1.trans u1, u2⟩

/-- **A graph**: the program follows it from call to call, to its end (or handover cut). -/
theorem grun_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {G : Graph} {A : Array KSt} {F f : Nat} (hf : f * F < 2 ^ 62)
    (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true) (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L C A F τ (G.nodes.getD j .miss)) {out : Outcome} (ho : out.units.toNat < 2 ^ 63) :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (p : VmState) (τ : KSt), grun P.version sys G f n j ρ m p.returnData p.returnProgramId = some out → A[j]? = some τ → KRel L τ ρ m p → 0 ≤ p.cu.toInt →
      DoneOut P sys L p out
  | 0, _, _, _, _, _, h, _, _, _ => by simp [grun] at h
  | n + 1, j, ρ, m, p, τ, h, hτ, hr, hcu => by
    unfold grun at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hA j τ hτ).2
    split at h
    · rename_i r u m' hs
      cases h
      obtain ⟨-, k, k1, k3, k4⟩ := gseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
      rw [← (hr.units v hv).2] at k3
      obtain ⟨p1, p2⟩ := paid hcu (by omega) k3 ho
      have hd := k4 p hr p1
      unfold Does DoneAt at hd
      unfold DoneOut
      cases hlc : L.cut with
      | none =>
        rw [hlc] at hd
        obtain ⟨q, z, s1, s2, s3, s4, s5, s6, s7⟩ := hd
        have hz : 0 ≤ z.cu.toInt := by omega
        have := toUInt64_nonneg hz
        exact ⟨q, z, s1, s2, s3, UInt64.toNat_inj.mp (by dsimp only at p2 ⊢; omega), s5.1, s5.2, s6, s7⟩
      | some c =>
        rw [hlc] at hd
        rcases hd with ⟨hsen, q, z, s1, s2, s3, s4, s5, s6, s7⟩ | ⟨q, s1, s2, s3, s4, s5, s6⟩
        · have hz : 0 ≤ z.cu.toInt := by omega
          have := toUInt64_nonneg hz
          exact .inl ⟨hsen, q, z, s1, s2, s3, UInt64.toNat_inj.mp (by dsimp only at p2 ⊢; omega), s5.1, s5.2, s6, s7⟩
        · have hq : 0 ≤ q.cu.toInt := by omega
          have := toUInt64_nonneg hq
          exact .inr ⟨q, s1, s2, UInt64.toNat_inj.mp (by dsimp only at p2 ⊢; omega), s4.1, s4.2, s5, s6⟩
    · rename_i c rs u j' args ρ' m' hs
      split at h
      · rename_i hu
        split at h
        · rename_i z hz
          obtain ⟨-, k, k1, ⟨k2, k3⟩, k4⟩ := gseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
          rw [← (hr.units v hv).2] at k3
          obtain ⟨p1, p2⟩ := paid hcu (by omega) k3 hu
          obtain ⟨q, σ, regs, w, s1, s2, s3, s4, s5, s6, rfl, rfl⟩ := k4 p hr p1
          rw [← s4.1, ← s4.2] at hz
          obtain ⟨p', τ', t1, t2, t3, t4, t5, t6⟩ := call_step hC (fun j τ h => (hA j τ h).1) s5 s2 s6 hz
          rw [← t4, ← t5] at h
          have hnn : 0 ≤ p'.cu.toInt := by rw [t3]; exact hC.units c _ z (toInt64_nonneg hu) hz
          have u := grun_sound hg hC hf hA hc ho n j' _ _ p' τ' h t2 t6 hnn
          exact u.prefix (s1.trans (.cons t1 (.refl _)))
        · cases h
      · cases h
    · cases h

/-! ## The program -/

/-- How the runtime starts a program. -/
structure Starts (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop where
  /-- The graph begins where the program does. -/
  whole : L.entry = none := by rfl
  pc : p.pc = P.entryPc
  size : p.regs.size = 11
  regs : p.regs[0]! = 0 ∧ p.regs[1]! = 0x400000000 ∧ (∀ r, 3 ≤ r → r < 10 → p.regs[r]! = 0) ∧ p.regs[10]! = 0x200001000
  frames : p.frames = #[]
  world : World L p.mem
  /-- The stack and the heap are zero. -/
  zero : ∀ a, OwnAddr L a → ZeroAt p.mem a
  /-- The facts hold. -/
  facts : ∀ a, L.given a 1 = true → FirstAt L p.mem a

/-- **What a host compares.** If every fact has its bytes in memory, the facts hold as `Starts` wants it. No fact is on the stack or the heap. -/
theorem facts_held {m : GuestMem} (ho : ∀ f ∈ L.facts, ∀ i, i < f.2.size → L.own (f.1 + i) 1 = false)
    (h : ∀ f ∈ L.facts, ∀ i, i < f.2.size → ∀ ix j, j < (regionAt m ix).data.size → (regionAt m ix).vaddr.toNat + j = f.1 + i → (regionAt m ix).data.get! j = f.2.get! i) :
    ∀ a, L.given a 1 = true → FirstAt L m a := by
  intro a hg ix j hj he
  unfold Lims.given at hg
  obtain ⟨g, hg1, hg2⟩ := List.any_eq_true.mp hg
  rw [decide_eq_true_eq] at hg2
  unfold Lims.byte
  cases hf : L.facts.find? fun f => decide (f.1 ≤ a ∧ a < f.1 + f.2.size) with
  | none =>
    have := List.find?_eq_none.mp hf g hg1
    simp only [decide_eq_true_eq] at this
    omega
  | some f =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [decide_eq_true_eq] at hp
    have e : f.1 + (a - f.1) = a := by omega
    have hown := ho f hm (a - f.1) (by omega)
    rw [e] at hown
    rw [ite_eq_right (by rw [hown]; decide)]
    exact h f hm (a - f.1) (by omega) ix j hj (by rw [e]; exact he)

/-- What the graph knows of the program's own start. -/
theorem start_whole (h : L.entry = none) : startSt P L =
    { pc := P.entryPc, regs := startRegs, frames := [], units := some (.v 1 0), cells := [], stale := [], bnds := [], n := 2,
      zero := (0x200000000, 0x200000000 + L.stack) :: (0x300000000, 0x300000000 + L.heap) :: L.facts.map fun f => (f.1, f.1 + f.2.size) } := by
  unfold startSt; rw [h]

theorem starts_rel {p : VmState} (h : Starts P L p) : KRel L (startSt P L) #[p.regs[2]!, p.cu.toUInt64] p.mem p where
  pc := by rw [start_whole h.whole]; exact h.pc
  vars := by rw [start_whole h.whole]; rfl
  psz := h.size
  ssz := by rw [start_whole h.whole]; rfl
  regs := by
    obtain ⟨h0, h1, hr, h10⟩ := h.regs
    rw [start_whole h.whole]
    intro r hr'
    have key : ∀ (c y : UInt64), y = c → Is #[p.regs[2]!, p.cu.toUInt64] (some (.k c)) y := by
      intro c y e; rw [e]; exact .const _ c
    match r, hr' with
    | 0, _ => exact key _ _ h0
    | 1, _ => exact key _ _ h1
    | 2, _ => intro v hv; cases hv; exact ⟨rfl, by simp [Vl.ev]⟩
    | 3, _ => exact key _ _ (hr 3 (by omega) (by omega))
    | 4, _ => exact key _ _ (hr 4 (by omega) (by omega))
    | 5, _ => exact key _ _ (hr 5 (by omega) (by omega))
    | 6, _ => exact key _ _ (hr 6 (by omega) (by omega))
    | 7, _ => exact key _ _ (hr 7 (by omega) (by omega))
    | 8, _ => exact key _ _ (hr 8 (by omega) (by omega))
    | 9, _ => exact key _ _ (hr 9 (by omega) (by omega))
    | 10, _ => exact key _ _ h10
    | n + 11, h => omega
  frames := by rw [h.frames, start_whole h.whole]; exact .nil
  units := fun v hv => by rw [start_whole h.whole] at hv; cases hv; exact ⟨rfl, by simp [Vl.ev]⟩
  cells := fun c hc => by rw [start_whole h.whole] at hc; cases hc
  mem := .refl _ _
  bnds := fun b hb => by rw [start_whole h.whole] at hb; cases hb
  world := h.world
  own := fun a ⟨s, hs, _⟩ => by rw [start_whole h.whole] at hs; cases hs
  zero := fun a ⟨s, hs, h1, h2⟩ => by
    rw [start_whole h.whole] at hs
    simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | rfl | ⟨f, hf, rfl⟩
    · exact .of_zero (.inl ⟨h1, h2⟩) (h.zero a (.inl ⟨h1, h2⟩))
    · exact .of_zero (.inr ⟨h1, h2⟩) (h.zero a (.inr ⟨h1, h2⟩))
    · refine h.facts a ?_
      unfold Lims.given
      rw [List.any_eq_true]
      exact ⟨f, hf, by rw [decide_eq_true_eq]; dsimp only at h1 h2; omega⟩

/-! ### In the middle of a run -/

/-- Whether a concrete call frame matches a certified `MidwayFrame`. -/
def MidwayFrame.holds (f : MidwayFrame) (c : CallFrame) : Bool :=
  decide (c.returnPc = f.ret) && decide (f.ret < 2 ^ 64) && decide (c.savedR10 = f.r10) &&
    (match f.pins.getD 0 none with | some v => decide (c.savedR6 = v) | none => true) &&
    (match f.pins.getD 1 none with | some v => decide (c.savedR7 = v) | none => true) &&
    (match f.pins.getD 2 none with | some v => decide (c.savedR8 = v) | none => true) &&
    (match f.pins.getD 3 none with | some v => decide (c.savedR9 = v) | none => true)

/-- **The host's test** in the middle of a run: at `E.pc`, with call frames matching `E.frames`
    (innermost first), and with all pinned registers and memory words holding. -/
def Midway.holds (E : Midway) (q : VmState) : Bool :=
  decide (q.pc = E.pc) &&
    decide (q.frames.size = E.frames.length) &&
    (E.frames.zip q.frames.toList.reverse).all (fun p => p.1.holds p.2) &&
    (List.range 11).all (fun r => match E.pins.getD r none with | some c => decide (q.regs[r]! = c) | none => true) &&
    E.words.all fun w => decide (q.mem.load w.2.1 w.1 = some w.2.2)

/-- Flattened saved `r6..r9` values for a list of concrete call frames (innermost first). -/
def frameVals (fs : List CallFrame) : List UInt64 :=
  fs.flatMap fun c => [c.savedR6, c.savedR7, c.savedR8, c.savedR9]

theorem frameVals_length : ∀ fs : List CallFrame, (frameVals fs).length = 4 * fs.length
  | [] => rfl
  | _ :: rest => by
    have ih := frameVals_length rest
    simp only [frameVals, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- The graph's variables there: the 11 registers, the units, and 4 saved registers per suspended frame. -/
def Midway.vals (q : VmState) : Vals :=
  (q.regs.push q.cu.toUInt64) ++ (frameVals q.frames.toList.reverse).toArray

theorem Midway.vals_size (q : VmState) : (Midway.vals q).size = q.regs.size + 1 + 4 * q.frames.size := by
  simp only [Midway.vals, Array.size_append, Array.size_push, List.size_toArray, frameVals_length,
    List.length_reverse, Array.length_toList]

theorem Midway.state_eq (E : Midway) : ∃ l, E.state = { E.bare with cells := l } ∧ ∀ c ∈ l, ∃ w ∈ E.words, c = ⟨.k w.1, w.2.1, .k w.2.2⟩ := by
  unfold Midway.state
  dsimp only
  split
  · exact ⟨_, rfl, fun c hc => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc; exact ⟨w, hw, rfl⟩⟩
  · exact ⟨[], rfl, fun c hc => (nomatch hc)⟩

private theorem midwayFrame_reg_is {ρ : Vals} {f : MidwayFrame} {base j : Nat} {val : UInt64}
    (hlt : base + j < ρ.size)
    (hpin : match f.pins.getD j none with | some c => val = c | none => True)
    (hget : ρ.getD (base + j) 0 = val) :
    Is ρ (f.reg base j) val := by
  intro v hv
  unfold MidwayFrame.reg at hv
  split at hv
  · cases hv
  split at hv
  · rename_i c hc
    rw [hc] at hpin
    cases hv
    exact ⟨rfl, by simpa [Vl.ev] using hpin⟩
  · cases hv
    refine ⟨by simp only [Vl.ok, decide_eq_true_eq]; exact hlt, ?_⟩
    simp only [Vl.ev, hget, UInt64.add_zero]

private theorem mapIdx_kframe_cons (mf : MidwayFrame) (rest : List MidwayFrame) (off : Nat) :
    ((mf :: rest).mapIdx fun i f => f.toKFrame (off + 4 * i)) =
      mf.toKFrame off :: rest.mapIdx fun i f => f.toKFrame ((off + 4) + 4 * i) := by
  apply List.ext_getElem?
  intro idx
  cases idx with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_mapIdx, List.getElem?_cons_succ]
    cases rest[i]? with
    | none => rfl
    | some f =>
      simp only [Option.map_some, Option.some.injEq]
      congr 1; omega

private theorem framesAre_midway : ∀ (mfs : List MidwayFrame) (cfs : List CallFrame) (pre : Vals),
    cfs.length = mfs.length →
    (mfs.zip cfs).all (fun p => p.1.holds p.2) = true →
    FramesAre (pre ++ (frameVals cfs).toArray) (mfs.mapIdx fun i f => f.toKFrame (pre.size + 4 * i)) cfs
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, hlen, _ | [], _ :: _, _, hlen, _ => by simp at hlen
  | mf :: mfs, cf :: cfs, pre, hlen, hall => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hh, hrest⟩ := hall
    unfold MidwayFrame.holds at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨⟨⟨hret, hretlt⟩, hr10⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩ := hh
    have hmap := mapIdx_kframe_cons mf mfs pre.size
    have happ : pre ++ (frameVals (cf :: cfs)).toArray =
        (pre ++ #[cf.savedR6, cf.savedR7, cf.savedR8, cf.savedR9]) ++ (frameVals cfs).toArray := by
      simp [frameVals, Array.append_assoc]
    have hsz : (pre ++ (frameVals (cf :: cfs)).toArray).size = pre.size + 4 + 4 * cfs.length := by
      simp only [happ, Array.size_append, List.size_toArray, frameVals_length, List.length_cons, List.length_nil]
    have hget : ∀ j (v : UInt64), j < 4 →
        (#[cf.savedR6, cf.savedR7, cf.savedR8, cf.savedR9][j]? = some v) →
        (pre ++ (frameVals (cf :: cfs)).toArray).getD (pre.size + j) 0 = v := by
      intro j v hj hv
      rw [happ, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simp; omega),
        Array.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, hv, Option.getD_some]
    rw [hmap]
    refine .cons ?_ ?_
    · refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, hr10⟩
      · simp only [MidwayFrame.toKFrame, Vl.ev]
        rw [hret]
        exact (UInt64.toNat_ofNat_of_lt' hretlt).symm
      · refine midwayFrame_reg_is (by omega) ?_ (hget 0 _ (by omega) rfl)
        cases h0 : mf.pins.getD 0 none <;> (rw [h0] at hp0; first | trivial | exact of_decide_eq_true hp0)
      · refine midwayFrame_reg_is (by omega) ?_ (hget 1 _ (by omega) rfl)
        cases h1 : mf.pins.getD 1 none <;> (rw [h1] at hp1; first | trivial | exact of_decide_eq_true hp1)
      · refine midwayFrame_reg_is (by omega) ?_ (hget 2 _ (by omega) rfl)
        cases h2 : mf.pins.getD 2 none <;> (rw [h2] at hp2; first | trivial | exact of_decide_eq_true hp2)
      · refine midwayFrame_reg_is (by omega) ?_ (hget 3 _ (by omega) rfl)
        cases h3 : mf.pins.getD 3 none <;> (rw [h3] at hp3; first | trivial | exact of_decide_eq_true hp3)
    · rw [happ]
      have hih := framesAre_midway mfs cfs (pre ++ #[cf.savedR6, cf.savedR7, cf.savedR8, cf.savedR9]) hlen hrest
      simpa [Array.size_append] using hih

/-- **Where the test holds, the program's state is what the graph takes it for.** -/
theorem Midway.rel {E : Midway} {q : VmState} (h : E.holds q = true) (hz : q.regs.size = 11) (hW : World L q.mem) : KRel L E.state (Midway.vals q) q.mem q := by
  unfold Midway.holds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, hflen⟩, hfr⟩, h3⟩, h4⟩ := h
  have hn : (Midway.vals q).size = E.n := by rw [Midway.vals_size, hz, hflen]; rfl
  obtain ⟨l, e, hl⟩ := E.state_eq
  rw [e]
  have key : ∀ r, r < 11 → Is (Midway.vals q) (E.reg r) q.regs[r]! := by
    intro r hr v hv
    have h3 := h3 r hr
    unfold Midway.reg at hv
    split at hv
    · cases hv
    split at hv
    · rename_i c hc
      rw [hc] at h3
      cases hv
      exact ⟨rfl, by simpa [Vl.ev] using h3⟩
    · cases hv
      refine ⟨by simp only [Vl.ok, hn, Midway.n, decide_eq_true_eq]; omega, ?_⟩
      simp only [Vl.ev, Midway.vals, Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_append_left (by simp [hz]; omega), Array.getElem?_push,
        ite_eq_right (by omega), Array.getElem?_eq_getElem (by omega), getElem!_pos q.regs r (by omega)]
      simp
  exact
    { pc := h1
      vars := hn
      psz := hz
      ssz := rfl
      regs := fun r hr => by
        match r, hr with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => exact key _ (by omega)
        | n + 11, h => omega
      frames := by
        have hpre : (q.regs.push q.cu.toUInt64).size = 12 := by simp [hz]
        have hf := framesAre_midway E.frames q.frames.toList.reverse (q.regs.push q.cu.toUInt64) (by simp [hflen]) (List.all_eq_true.mpr hfr)
        simpa only [Midway.bare, Midway.kframes, Midway.vals, hpre] using hf
      units := fun v hv => by
        cases hv
        refine ⟨by simp only [Vl.ok, hn, Midway.n, decide_eq_true_eq]; omega, ?_⟩
        have h11 : (q.regs.push q.cu.toUInt64)[11]? = some q.cu.toUInt64 := by
          rw [← hz]; simp
        simp only [Vl.ev, Midway.vals, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_append_left (by simp [hz]), h11]
        simp
      cells := fun c hc => by
        obtain ⟨w, hw, rfl⟩ := hl c hc
        exact ⟨rfl, rfl, h4 w hw⟩
      mem := .refl _ _
      bnds := fun b hb => (nomatch hb)
      world := hW
      own := fun a ⟨s, hs, _⟩ => (nomatch hs)
      zero := fun a ⟨s, hs, _⟩ => (nomatch hs) }

/-- Where a graph begins: at the program's start, or in the middle of a run where the test holds. -/
def BeginsAt (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop := match L.entry with
  | none => Starts P L p
  | some E => E.holds p = true ∧ p.regs.size = 11 ∧ World L p.mem ∧ ∀ a, L.given a 1 = true → FirstAt L p.mem a

/-- The values of the first node's parameters. -/
def startVals (L : Lims) (p : VmState) : Vals := match L.entry with | some _ => Midway.vals p | none => #[p.regs[2]!, p.cu.toUInt64]

theorem Starts.begins {p : VmState} (h : Starts P L p) : BeginsAt P L p := by unfold BeginsAt; rw [h.whole]; exact h
theorem Starts.vals {p : VmState} (h : Starts P L p) : startVals L p = #[p.regs[2]!, p.cu.toUInt64] := by unfold startVals; rw [h.whole]

theorem BeginsAt.world {p : VmState} (h : BeginsAt P L p) : World L p.mem := by
  unfold BeginsAt at h; split at h
  · exact Starts.world h
  · exact h.2.2.1
theorem BeginsAt.size {p : VmState} (h : BeginsAt P L p) : p.regs.size = 11 := by
  unfold BeginsAt at h; split at h
  · exact Starts.size h
  · exact h.2.1

theorem begins_rel {p : VmState} (h : BeginsAt P L p) : KRel L (startSt P L) (startVals L p) p.mem p := by
  cases he : L.entry with
  | none =>
    have hs : Starts P L p := by unfold BeginsAt at h; rw [he] at h; exact h
    rw [hs.vals]; exact starts_rel hs
  | some E =>
    unfold BeginsAt at h
    unfold startSt startVals
    rw [he] at h ⊢
    refine { Midway.rel h.1 h.2.1 h.2.2.1 with zero := ?_ }
    rintro a ⟨s, hs, h1, h2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    refine h.2.2.2 a ?_
    unfold Lims.given
    rw [List.any_eq_true]
    exact ⟨f, hf, by rw [decide_eq_true_eq]; dsimp only at h1 h2; omega⟩

/-- What the graph knows of the units and the registers there. -/
theorem start_mid {E : Midway} (he : L.entry = some E) : (startSt P L).units = some (.v 11 0) ∧ ∀ r, r < 11 → (startSt P L).regs.getD r none = E.reg r := by
  obtain ⟨l, e, -⟩ := E.state_eq
  unfold startSt
  rw [he]
  dsimp only
  rw [e]
  refine ⟨rfl, fun r hr => ?_⟩
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | n + 11, h => omega

theorem startVals_size {p : VmState} (h : BeginsAt P L p) : (startVals L p).size = startSize L := by
  have hz := h.size
  unfold startVals startSize
  cases he : L.entry with
  | none => rfl
  | some E =>
    unfold BeginsAt at h; rw [he] at h
    have hh := h.1
    unfold Midway.holds at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [Midway.vals_size, hz, hh.1.1.1.2]; rfl

/-- The first node's arguments are worth its parameters. -/
theorem startArgs_ev {p : VmState} (h : BeginsAt P L p) : (startArgs L).map (·.ev (startVals L p)) = startVals L p := by
  have hsz := startVals_size h
  unfold startVals startSize at hsz
  unfold startArgs startVals
  cases he : L.entry with
  | none => simp [Vl.ev]
  | some E =>
    rw [he] at hsz
    apply Array.ext
    · simp [Midway.argsOf, hsz]
    · intro i h1 h2
      simp only [Array.getElem_map, Midway.argsOf, Array.getElem_ofFn, Vl.ev,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some, UInt64.add_zero]

theorem Midway.reg_ok (E : Midway) {r : Nat} (hr : r < 12) : optOk E.n (E.reg r) = true := by
  unfold Midway.reg
  split
  · rfl
  split
  · rfl
  · exact decide_eq_true (by unfold Midway.n; omega)

theorem Midway.argsOf_getD (E : Midway) {r : Nat} (hr : r < E.n) : E.argsOf.getD r (.k 0) = .v r 0 := by
  simp [Midway.argsOf, Array.getD_eq_getD_getElem?, hr]

theorem Midway.reg_ent (E : Midway) {r : Nat} (hr : r < 12) : entReg E.argsOf (E.reg r) (E.reg r) = true := by
  unfold Midway.reg
  split
  · rfl
  split
  · simp [entReg, Vl.sub]
  · have hlt : r < E.n := by unfold Midway.n; omega
    simp [entReg, Vl.sub, E.argsOf_getD hlt, Vl.plus]

theorem MidwayFrame.reg_ok (f : MidwayFrame) {n base j : Nat} (h : base + j < n) :
    optOk n (f.reg base j) = true := by
  unfold MidwayFrame.reg
  split
  · rfl
  split
  · rfl
  · exact decide_eq_true h

theorem MidwayFrame.reg_ent (E : Midway) (f : MidwayFrame) {base j : Nat} (h : base + j < E.n) :
    entReg E.argsOf (f.reg base j) (f.reg base j) = true := by
  unfold MidwayFrame.reg
  split
  · rfl
  split
  · simp [entReg, Vl.sub]
  · simp [entReg, Vl.sub, E.argsOf_getD h, Vl.plus]

theorem Midway.kframes_ok (E : Midway) :
    E.kframes.all (fun f => f.ret.ok E.n && optOk E.n f.r6 && optOk E.n f.r7 && optOk E.n f.r8 && optOk E.n f.r9) = true := by
  have go : ∀ (mfs : List MidwayFrame) (off : Nat), off + 4 * mfs.length ≤ E.n →
      (mfs.mapIdx fun i f => f.toKFrame (off + 4 * i)).all
        (fun f => f.ret.ok E.n && optOk E.n f.r6 && optOk E.n f.r7 && optOk E.n f.r8 && optOk E.n f.r9) = true := by
    intro mfs
    induction mfs with
    | nil => intro _ _; rfl
    | cons mf rest ih =>
      intro off hle
      rw [mapIdx_kframe_cons, List.all_cons, Bool.and_eq_true]
      simp only [List.length_cons] at hle
      refine ⟨?_, ih (off + 4) (by omega)⟩
      simp only [MidwayFrame.toKFrame, Vl.ok, Bool.true_and, Bool.and_eq_true]
      exact ⟨⟨⟨mf.reg_ok (by omega), mf.reg_ok (by omega)⟩, mf.reg_ok (by omega)⟩, mf.reg_ok (by omega)⟩
  exact go E.frames 12 (by unfold Midway.n; omega)

theorem Midway.kframes_ent (E : Midway) :
    (E.kframes.zip E.kframes).all (fun q => entFrame E.argsOf q.1 q.2) = true := by
  have go : ∀ (mfs : List MidwayFrame) (off : Nat), off + 4 * mfs.length ≤ E.n →
      let ks := mfs.mapIdx fun i f => f.toKFrame (off + 4 * i)
      (ks.zip ks).all (fun q => entFrame E.argsOf q.1 q.2) = true := by
    intro mfs
    induction mfs with
    | nil => intro _ _; rfl
    | cons mf rest ih =>
      intro off hle
      dsimp only
      rw [mapIdx_kframe_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      simp only [List.length_cons] at hle
      refine ⟨?_, ih (off + 4) (by omega)⟩
      simp only [entFrame, MidwayFrame.toKFrame, Vl.sub, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
      exact ⟨⟨⟨mf.reg_ent E (by omega), mf.reg_ent E (by omega)⟩, mf.reg_ent E (by omega)⟩, mf.reg_ent E (by omega)⟩
  exact go E.frames 12 (by unfold Midway.n; omega)

/-- The accounts as the program leaves them: every region but the stack and the heap has the same bytes. -/
def SameAccounts (p g : GuestMem) : Prop :=
  SameLay p g ∧ ∀ ix, ix ≠ .flat .stack → ix ≠ .flat .heap → ∀ i, i < (regionAt p ix).data.size → (regionAt p ix).data.get! i = (regionAt g ix).data.get! i

/-- An address as a number. -/
abbrev m0 (a : UInt64) : Nat := a.toNat

theorem accounts_same {p g : GuestMem} (hW : World L p) (h : MemRel (OwnAddr L) p g) : SameAccounts p g := by
  refine ⟨h.lay, fun ix h1 h2 i hi => h.byte ix i hi fun ho => ?_⟩
  have hs : m0 p.stack.vaddr = 0x200000000 := by rw [hW.stack.1]; rfl
  have hh : m0 p.heap.vaddr = 0x300000000 := by rw [hW.heap.1]; rfl
  have b1 := hW.stack.2.1; have b2 := hW.heap.2.1
  rcases ho with ⟨a, b⟩ | ⟨a, b⟩
  · refine hW.apart ix (.flat .stack) i ((regionAt p ix).vaddr.toNat + i - 0x200000000) h1 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.stack.vaddr + _
    omega
  · refine hW.apart ix (.flat .heap) i ((regionAt p ix).vaddr.toNat + i - 0x300000000) h2 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.heap.vaddr + _
    omega

/-- **A graph that follows the program**: `A` says what is known at its nodes, `F` how many instructions a node has at most. The check is one way to
see it (`certify_follows`), and a graph that was made by following the program has it (`KindWeave.lean`). -/
structure Follows (P : VerifiedProgram) (L : Lims) (S : CallSpec) (G : Graph) (A : Array KSt) (F : Nat) : Prop where
  gaps : P.cfg.enableStackFrameGaps = false
  wf : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true
  start : ∃ σ, A[0]? = some σ ∧ entails (startSt P L) σ (startArgs L) = true
  nodes : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L S A F τ (G.nodes.getD j .miss)

/-- **What such a graph is worth** (normal graph with `L.cut = none`). -/
theorem Follows.sound {S : CallSpec} (hS : Obeys sys S) {G : Graph} {A : Array KSt} {F : Nat} (hC : Follows P L S G A F) {p : VmState} (hp : BeginsAt P L p) {f n : Nat} (hf : f * F < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : Outcome} (h : grun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out)
    (ho : out.units.toNat < 2 ^ 63) (hcut : L.cut = none := by rfl) :
    ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
      z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem := by
  obtain ⟨σ, hσ, h0⟩ := hC.start
  have e := entails_sound (hC.wf 0 σ hσ).1 h0 (begins_rel hp)
  rw [startArgs_ev hp] at e
  have hd := grun_sound hC.gaps hS hf hC.wf hC.nodes ho n 0 _ _ p σ h hσ e hcu
  unfold DoneOut at hd; rw [hcut] at hd
  obtain ⟨q, z, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7, s8⟩ := hd
  refine ⟨k + 1, z, fun e => ?_, s3, s4, s5, s6, accounts_same s7 s8⟩
  rw [Nat.add_assoc, s1.run, Nat.add_comm 1 e, runFuel, s2]

/-- **What a handover-cut graph (`G_pre`) is worth** (`L.cut = some c`): either `out.mem` leaves 0 at
    `c.sentinelAddr` and `P` halts cleanly with the same result and accounts, or `P` reaches `c.pc`
    with exact registers, frames, units, and memory recorded at `c.hoBase` (`HandoverMem`). -/
theorem Follows.sound_cut {S : CallSpec} (hS : Obeys sys S) {G : Graph} {A : Array KSt} {F : Nat} (hC : Follows P L S G A F) {c : HandoverCut} (hcut : L.cut = some c)
    {p : VmState} (hp : BeginsAt P L p) {f n : Nat} (hf : f * F < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : Outcome} (h : grun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out)
    (ho : out.units.toNat < 2 ^ 63) :
    (out.mem.load .b8 c.sentinelAddr = some 0 ∧
      ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
        z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem) ∨
    (∃ k q, Steps P sys k p q ∧ q.pc = c.pc ∧ q.cu.toUInt64 = out.units ∧ q.returnData = out.returnData ∧
      q.returnProgramId = out.returnProgramId ∧ World L q.mem ∧ HandoverMem L c q out.mem) := by
  obtain ⟨σ, hσ, h0⟩ := hC.start
  have e := entails_sound (hC.wf 0 σ hσ).1 h0 (begins_rel hp)
  rw [startArgs_ev hp] at e
  have hd := grun_sound hC.gaps hS hf hC.wf hC.nodes ho n 0 _ _ p σ h hσ e hcu
  unfold DoneOut at hd; rw [hcut] at hd
  rcases hd with ⟨hsen, q, z, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7, s8⟩ | ⟨q, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7⟩
  · refine .inl ⟨hsen, k + 1, z, fun e => ?_, s3, s4, s5, s6, accounts_same s7 s8⟩
    rw [Nat.add_assoc, s1.run, Nat.add_comm 1 e, runFuel, s2]
  · exact .inr ⟨k, q, s1, s2, s3, s4, s5, s6, s7⟩

/-- An accepted graph follows the program. -/
theorem certify_follows {S : CallSpec} {C : KCert} (hC : certifyKind P L S C = true) : Follows P L S C.graph C.states C.fuel := by
  unfold certifyKind at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨hg, hw⟩, h0⟩, hc⟩ := hC
  refine ⟨hg, fun j τ hj => ?_, ?_, fun j τ hj => ?_⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hj
    simpa using (Array.all_eq_true.mp hw) j hlt
  · split at h0
    · rename_i σ hσ; exact ⟨σ, hσ, h0⟩
    · cases h0
  · rw [List.all_eq_true] at hc
    have := hc j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hj).1)
    rw [hj] at this; exact chk_tracks _ _ _ this

/-- **What an accepted graph is worth.** -/
theorem certifyKind_sound {S : CallSpec} (hS : Obeys sys S) {C : KCert} (hC : certifyKind P L S C = true) {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * C.fuel < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : Outcome} (h : grun P.version sys C.graph f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out)
    (ho : out.units.toNat < 2 ^ 63) (hcut : L.cut = none := by rfl) :
    ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
      z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem :=
  (certify_follows hC).sound hS hp.begins hf hcu (by rw [hp.vals]; exact h) ho hcut

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.certifyKind_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.Follows.sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.Follows.sound_cut
