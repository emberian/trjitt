-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindStep
import Trjitt.Decompile.Residual

/-!
# Every instruction the check knows

`kstep_sound`: where `kstep` goes on, the machine makes one step, and what the certificate says of it stays true, or the machine stops with an
error and the graph gives nothing; where `kstep` halts, the program ends with the value and the units of the graph's end.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims}

theorem load_cfg {cfg : AgaveConfig} (h : cfg.enableStackFrameGaps = false) (m : GuestMem) (w : MemWidth) (a : UInt64) : m.loadWithCfg cfg w a = m.load w a := by
  simp [GuestMem.loadWithCfg, h]
theorem store_cfg {cfg : AgaveConfig} (h : cfg.enableStackFrameGaps = false) (m : GuestMem) (w : MemWidth) (a v : UInt64) : m.storeWithCfg cfg w a v = m.store w a v := by
  simp [GuestMem.storeWithCfg, h]

/-- The instruction is paid for, and the program counter moves. -/
theorem KRel.next {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (h : KRel L σ ρ m p) (nx : Nat) :
    KRel L (σ.next nx) ρ m { p with cu := p.cu - 1, pc := nx } where
  pc := rfl
  vars := h.vars
  psz := h.psz
  ssz := h.ssz
  regs := h.regs
  frames := h.frames
  units := fun v hv => by
    simp only [KSt.next, Option.map_eq_some_iff] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := h.units u hu
    exact ⟨Vl.ok_plus _ h1, by rw [Vl.ev_plus]; exact cu_step h2⟩
  cells := h.cells
  mem := h.mem
  bnds := h.bnds
  world := h.world
  own := h.own
  zero := h.zero

/-- One unit less, where units are known. -/
def Paid (σ σ' : KSt) (ρ ρ' : Vals) : Prop := ∀ v, σ.units = some v → v.ok ρ.size = true → ∃ v', σ'.units = some v' ∧ v'.ok ρ'.size = true ∧ v'.ev ρ' = v.ev ρ + (0 - 1)

/-- The rest of the tree gives what the tree gives, one unit is paid, and the machine follows. -/
def Follow (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (σ σ' : KSt) (t t' : GTree) (ρ : Vals) (m : GuestMem) : Prop :=
  ∃ ρ' m', gtree P.version t ρ m = gtree P.version t' ρ' m' ∧ ρ'.size = σ'.n ∧ Paid σ σ' ρ ρ' ∧ Grows ρ ρ' ∧ Stored t ρ m m' ∧
    ∀ p, 0 < p.cu → KRel L σ ρ m p → ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu = p.cu - 1 ∧ KRel L σ' ρ' m' p'

/-- The tree gives nothing, and the machine stops with an error. -/
def Fails (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (σ : KSt) (t : GTree) (ρ : Vals) (m : GuestMem) : Prop :=
  gtree P.version t ρ m = none ∧ ∀ p, 0 < p.cu → KRel L σ ρ m p → ∃ c q, stepInsn P sys p = .halt c q ∧ c ≠ .ok ∧ q.mem = p.mem

def Ends (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (σ : KSt) (t : GTree) (ρ : Vals) (m : GuestMem) : Prop :=
  ∃ r u, gtree P.version t ρ m = some (.done r u m) ∧ (∀ v, σ.units = some v → u = v.ev ρ + (0 - 1)) ∧
    ∀ p, 0 < p.cu → KRel L σ ρ m p → ∃ q, stepInsn P sys p = .halt .ok q ∧ q.getReg 0 = r ∧ q.cu = p.cu - 1 ∧ (q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId) ∧ World L q.mem ∧ MemRel (OwnAddr L) q.mem m

/-- What `kstep` says of one instruction. -/
def Good (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (σ : KSt) (t : GTree) (ρ : Vals) (m : GuestMem) : Next → Prop
  | .one σ' t' => Fails P sys L σ t ρ m ∨ Follow P sys L σ σ' t t' ρ m
  | .two σ₁ t₁ σ₂ t₂ => Follow P sys L σ σ₁ t t₁ ρ m ∨ Follow P sys L σ σ₂ t t₂ ρ m
  | .halt => Ends P sys L σ t ρ m

theorem units_next {σ σ' : KSt} {ρ ρ' : Vals} (nx : Nat) (hu : σ'.units = σ.units) (hg : Grows ρ ρ') : Paid σ (σ'.next nx) ρ ρ' := by
  intro v hv hk
  obtain ⟨h1, h2⟩ := hg _ hk
  exact ⟨v.plus (0 - 1), by rw [show (σ'.next nx).units = σ'.units.map (·.plus (0 - 1)) from rfl, hu, hv]; rfl, Vl.ok_plus _ h1, by rw [Vl.ev_plus, h2]⟩

variable {σ : KSt} {ρ : Vals} {m : GuestMem}

theorem Is.const (ρ : Vals) (c : UInt64) : Is ρ (some (.k c)) c := fun v hv => by cases hv; exact ⟨rfl, rfl⟩

theorem Is.plus {x : Option Vl} {y : UInt64} (h : Is ρ x y) (c : UInt64) : Is ρ (x.map (·.plus c)) (y + c) := by
  intro v hv
  rw [Option.map_eq_some_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := h u hu
  exact ⟨Vl.ok_plus c h1, by rw [Vl.ev_plus, h2]⟩

/-- An operation of two operands. -/
theorem alu_follow (hn : ρ.size = σ.n) {nx : Nat} {w32 imm : Bool} {op : AluOp} {d : Reg} {a b : Option Vl} {t t' : GTree} {σ' : KSt}
    (hd : d.toNat < 10) (hs : stepAlu P.version σ w32 imm op d a b t = some (σ', t')) (x y : VmState → UInt64)
    (hxy : ∀ p, KRel L σ ρ m p → Is ρ a (x p) ∧ Is ρ b (y p))
    (hi : ∀ p, 0 < p.cu → p.pc = σ.pc → (∀ v, aluV P.version w32 imm op (x p) (y p) = some v → stepInsn P sys p = .cont { p.setReg d v with cu := p.cu - 1, pc := nx }) ∧
      (aluV P.version w32 imm op (x p) (y p) = none → ∃ c q, stepInsn P sys p = .halt c q ∧ c ≠ .ok ∧ q.mem = p.mem)) :
    Good P sys L σ t ρ m (.one (σ'.next nx) t') := by
  rcases stepAlu_sound (L := L) (m := m) hd hs hn with ⟨h1, h2⟩ | ⟨ρ', h1, h2, h3, h4, h5⟩
  · refine .inl ⟨h1, fun p hc hr => ?_⟩
    obtain ⟨ha, hb⟩ := hxy p hr
    exact (hi p hc hr.pc).2 (h2 _ _ ha hb)
  · refine .inr ⟨ρ', m, h1, h2, units_next nx h3 h4, h4, .inl rfl, fun p hc hr => ?_⟩
    obtain ⟨ha, hb⟩ := hxy p hr
    obtain ⟨v, hv, hk⟩ := h5 p _ _ ha hb hr
    exact ⟨_, (hi p hc hr.pc).1 v hv, rfl, hk.next nx⟩

theorem load_follow (hn : ρ.size = σ.n) {nx : Nat} {w : MemWidth} {d : Reg} {a : Option Vl} {t t' : GTree} {σ' : KSt}
    (hd : d.toNat < 10) (hs : stepLoad L σ w d a t = some (σ', t')) (x : VmState → UInt64)
    (hx : ∀ p, KRel L σ ρ m p → Is ρ a (x p))
    (hi : ∀ p, 0 < p.cu → p.pc = σ.pc → (∀ v, p.mem.load w (x p) = some v → stepInsn P sys p = .cont { p.setReg d v with cu := p.cu - 1, pc := nx }) ∧
      (p.mem.load w (x p) = none → ∃ c q, stepInsn P sys p = .halt c q ∧ c ≠ .ok ∧ q.mem = p.mem)) :
    Good P sys L σ t ρ m (.one (σ'.next nx) t') := by
  rcases stepLoad_sound (L := L) (ver := P.version) (m := m) hd hs hn with ⟨h1, h2⟩ | ⟨ρ', h1, h2, h3, h4, h5⟩
  · exact .inl ⟨h1, fun p hc hr => (hi p hc hr.pc).2 (h2 p _ (hx p hr) hr)⟩
  · refine .inr ⟨ρ', m, h1, h2, units_next nx h3 h4, h4, .inl rfl, fun p hc hr => ?_⟩
    obtain ⟨v, hv, hk⟩ := h5 p _ (hx p hr) hr
    exact ⟨_, (hi p hc hr.pc).1 v hv, rfl, hk.next nx⟩

theorem store_follow (hn : ρ.size = σ.n) {nx : Nat} {w : MemWidth} {a b : Option Vl} {t t' : GTree} {σ' : KSt}
    (hs : stepStore L σ w a b t = some (σ', t')) (x y : VmState → UInt64)
    (hxy : ∀ p, KRel L σ ρ m p → Is ρ a (x p) ∧ Is ρ b (y p))
    (hi : ∀ p, 0 < p.cu → p.pc = σ.pc → (∀ q, p.mem.store w (x p) (y p) = some q → stepInsn P sys p = .cont { p with mem := q, cu := p.cu - 1, pc := nx }) ∧
      (p.mem.store w (x p) (y p) = none → ∃ c q, stepInsn P sys p = .halt c q ∧ c ≠ .ok ∧ q.mem = p.mem)) :
    Good P sys L σ t ρ m (.one (σ'.next nx) t') := by
  obtain ⟨a', rfl, h⟩ := stepStore_sound (ver := P.version) (ρ := ρ) (m := m) hs
  rcases h with ⟨h1, h2⟩ | ⟨m', h1, h2, h3, h4, h5⟩
  · refine .inl ⟨h1, fun p hc hr => ?_⟩
    obtain ⟨ha, hb⟩ := hxy p hr
    exact (hi p hc hr.pc).2 (h2 p _ _ ha hb hr)
  · refine .inr ⟨ρ, m', h1, by rw [hn]; exact h2.symm, units_next nx h3 (.refl ρ), .refl ρ, h4, fun p hc hr => ?_⟩
    obtain ⟨ha, hb⟩ := hxy p hr
    obtain ⟨q, hq, hk⟩ := h5 p _ _ ha hb hr
    exact ⟨_, (hi p hc hr.pc).1 q hq, rfl, hk.next nx⟩

/-- An instruction that the graph has nothing for. -/
theorem plain_follow {σ' : KSt} {nx : Nat} {t : GTree} (hn : ρ.size = σ'.n) (hu : σ'.units = σ.units)
    (hi : ∀ p, 0 < p.cu → KRel L σ ρ m p → ∃ q, q.cu = p.cu ∧ stepInsn P sys p = .cont { q with cu := q.cu - 1, pc := nx } ∧ KRel L σ' ρ m q) :
    Good P sys L σ t ρ m (.one (σ'.next nx) t) := by
  refine .inr ⟨ρ, m, rfl, hn, units_next nx hu (.refl ρ), .refl ρ, .inl rfl, fun p hc hr => ?_⟩
  obtain ⟨q, h0, h1, h2⟩ := hi p hc hr
  exact ⟨_, h1, by rw [← h0], h2.next nx⟩

theorem Vl.ev_put {i : Nat} {z : UInt64} (h : ρ.getD i 0 = z) (x : Vl) : (x.put i z).ev ρ = x.ev ρ := by
  cases x with
  | k c => rfl
  | v j c =>
    simp only [Vl.put]
    split
    · rename_i e; subst e; simp only [Vl.ev, h]
    · rfl

theorem Vl.ok_put {n i : Nat} {z : UInt64} {x : Vl} (h : x.ok n = true) : (x.put i z).ok n = true := by
  cases x with
  | k c => rfl
  | v j c => simp only [Vl.put]; split <;> first | rfl | exact h

theorem Is.put {i : Nat} {z : UInt64} (h : ρ.getD i 0 = z) {x : Option Vl} {y : UInt64} (hx : Is ρ x y) : Is ρ (x.map (.put i z)) y := by
  intro v hv
  rw [Option.map_eq_some_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := hx u hu
  exact ⟨Vl.ok_put h1, by rw [Vl.ev_put h, h2]⟩

theorem FramesAre.put {i : Nat} {z : UInt64} (h : ρ.getD i 0 = z) {l : List KFrame} {k : List CallFrame} (hF : FramesAre ρ l k) :
    FramesAre ρ (l.map (.put i z)) k := by
  induction hF with
  | nil => exact .nil
  | cons hf _ ih => exact .cons ⟨⟨Vl.ok_put hf.ret.1, by rw [show (KFrame.put i z _).ret = Vl.put i z _ from rfl, Vl.ev_put h]; exact hf.ret.2⟩, hf.r6.put h, hf.r7.put h, hf.r8.put h, hf.r9.put h, hf.r10⟩ ih

/-- What a variable is worth may be written in its place. -/
theorem KRel.learn {i : Nat} {z : UInt64} {p : VmState} (h : ρ.getD i 0 = z) (hr : KRel L σ ρ m p) : KRel L (σ.learn i z) ρ m p where
  pc := hr.pc
  vars := hr.vars
  psz := hr.psz
  ssz := by simp [KSt.learn, hr.ssz]
  regs := fun r hr' => by
    have := (hr.regs r hr').put h
    have e : (σ.learn i z).regs.getD r none = (σ.regs.getD r none).map (.put i z) := by
      simp only [KSt.learn, Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases σ.regs[r]? <;> rfl
    rw [e]; exact this
  frames := hr.frames.put h
  units := hr.units.put h
  cells := fun c hc => by
    simp only [KSt.learn, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    have := hr.cells d hd
    exact ⟨Vl.ok_put this.a, Vl.ok_put this.x, by rw [Vl.ev_put h, Vl.ev_put h]; exact this.eq⟩
  mem := hr.mem
  bnds := fun b hb => by
    simp only [KSt.learn, List.mem_map] at hb
    obtain ⟨d, hd, rfl⟩ := hb
    have := hr.bnds d hd
    exact ⟨Vl.ok_put this.a, by rw [Vl.ev_put h]; exact this.lo, by rw [Vl.ev_put h]; exact this.hi⟩
  world := hr.world
  own := hr.own
  zero := hr.zero

theorem Vl.ev_swap {i j : Nat} {z : UInt64} (h : ρ.getD i 0 = ρ.getD j 0 + z) (x : Vl) : (x.swap i j z).ev ρ = x.ev ρ := by
  cases x with
  | k c => rfl
  | v l c =>
    simp only [Vl.swap]
    split
    · rename_i e; subst e; simp only [Vl.ev, h, UInt64.add_assoc]
    · rfl

theorem Vl.ok_swap {n i j : Nat} {z : UInt64} {x : Vl} (hj : j < i) (h : x.ok n = true) : (x.swap i j z).ok n = true := by
  cases x with
  | k c => rfl
  | v l c => simp only [Vl.ok, decide_eq_true_eq] at h; simp only [Vl.swap]; split <;> simp only [Vl.ok, decide_eq_true_eq] <;> omega

theorem Is.swap {i j : Nat} {z : UInt64} (hj : j < i) (h : ρ.getD i 0 = ρ.getD j 0 + z) {x : Option Vl} {y : UInt64} (hx : Is ρ x y) : Is ρ (x.map (.swap i j z)) y := by
  intro v hv
  rw [Option.map_eq_some_iff] at hv
  obtain ⟨w, rfl, rfl⟩ := hv
  exact ⟨Vl.ok_swap hj (hx w rfl).1, by rw [Vl.ev_swap h]; exact (hx w rfl).2⟩

theorem FramesAre.swap {i j : Nat} {z : UInt64} (hj : j < i) (h : ρ.getD i 0 = ρ.getD j 0 + z) {l : List KFrame} {k : List CallFrame} (hF : FramesAre ρ l k) :
    FramesAre ρ (l.map (.swap i j z)) k := by
  induction hF with
  | nil => exact .nil
  | cons f _ ih => exact .cons ⟨⟨Vl.ok_swap hj f.ret.1, by show _ = ((Vl.swap i j z _).ev ρ).toNat; rw [Vl.ev_swap h]; exact f.ret.2⟩, f.r6.swap hj h, f.r7.swap hj h, f.r8.swap hj h, f.r9.swap hj h, f.r10⟩ ih

theorem bnds_swap {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {i j : Nat} {z : UInt64} (hj : j < i) (h : ρ.getD i 0 = ρ.getD j 0 + z) : ∀ b ∈ (σ.swap i j z).bnds, BndIs ρ b := by
  intro b hb'
  simp only [KSt.swap, List.mem_map] at hb'
  obtain ⟨d, hd, rfl⟩ := hb'
  have := hb d hd
  exact ⟨Vl.ok_swap hj this.a, by rw [Vl.ev_swap h]; exact this.lo, by rw [Vl.ev_swap h]; exact this.hi⟩

/-- A variable that is worth another one and a constant is not needed any more. -/
theorem KRel.swap {i j : Nat} {z : UInt64} {p : VmState} (hj : j < i) (h : ρ.getD i 0 = ρ.getD j 0 + z) (hr : KRel L σ ρ m p) : KRel L (σ.swap i j z) ρ m p where
  pc := hr.pc
  vars := hr.vars
  psz := hr.psz
  ssz := by simp [KSt.swap, hr.ssz]
  regs := by
    intro r hr'
    have e : (σ.swap i j z).regs.getD r none = (σ.regs.getD r none).map (.swap i j z) := by
      simp only [KSt.swap, Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases σ.regs[r]? <;> rfl
    rw [e]; exact (hr.regs r hr').swap hj h
  frames := hr.frames.swap hj h
  units := hr.units.swap hj h
  cells := by
    intro c hc
    simp only [KSt.swap, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    have := hr.cells d hd
    exact ⟨Vl.ok_swap hj this.a, Vl.ok_swap hj this.x, by rw [Vl.ev_swap h, Vl.ev_swap h]; exact this.eq⟩
  mem := hr.mem
  bnds := bnds_swap hr.bnds hj h
  world := hr.world
  own := hr.own
  zero := hr.zero

/-- What two values that are the same say of their variables. -/
theorem swap_of {i j : Nat} {c d : UInt64} (h : ρ.getD i 0 + c = ρ.getD j 0 + d) : ρ.getD i 0 = ρ.getD j 0 + (d - c) := by
  generalize ρ.getD i 0 = x at *; generalize ρ.getD j 0 = y at *
  apply UInt64.toBitVec_inj.mp
  have h := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub] at h ⊢
  bv_omega

theorem KRel.equal {a b : Vl} {p : VmState} (h : a.ev ρ = b.ev ρ) (hr : KRel L σ ρ m p) : KRel L (σ.equal a b) ρ m p := by
  unfold KSt.equal
  split
  · rename_i i c y
    refine hr.learn ?_
    simp only [Vl.ev] at h
    rw [← h, UInt64.add_sub_cancel]
  · simp only [Vl.ev] at h
    split
    · rename_i hj; exact hr.swap hj (swap_of h)
    split
    · rename_i hj; exact hr.swap hj (swap_of h.symm)
    · exact hr
  · exact hr

/-- What a side of a branch says holds there. -/
theorem KRel.side {w32 : Bool} {c : JmpCond} {a b : Vl} {yes : Bool} {p : VmState} (ha : a.ok ρ.size = true) (hb : b.ok ρ.size = true) (h : jccV w32 c (a.ev ρ) (b.ev ρ) = yes) (hr : KRel L σ ρ m p) :
    KRel L (σ.side w32 c a b yes) ρ m p := by
  unfold KSt.side
  split
  · exact hr
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split <;> simp only [jccV, Bool.false_eq_true, ↓reduceIte, evalJcc64, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_eq_false_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, ne_eq] at h
  · exact hr.equal h
  · exact hr.equal h
  · exact hr.under ha hb (UInt64.le_iff_toNat_le.mp h)
  · exact hr.under ha hb (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact hr.under hb ha (UInt64.le_iff_toNat_le.mp h)
  · exact hr.under hb ha (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact hr.under ha hb (UInt64.lt_iff_toNat_lt.mp h)
  · exact hr.under ha hb (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · exact hr.under hb ha (UInt64.lt_iff_toNat_lt.mp h)
  · exact hr.under hb ha (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · split
    · exact hr.signed ha h
    · exact hr
  · split
    · exact hr.signed ha (Int64.not_lt.mp h)
    · exact hr
  · split
    · exact hr.signed ha (Int64.le_of_lt h)
    · exact hr
  · split
    · exact hr.signed ha (Int64.le_of_lt (Int64.not_le.mp h))
    · exact hr
  · split
    · exact hr.unlike ha h
    · exact hr
  · split
    · exact hr.unlike ha h
    · exact hr
  · exact hr

theorem side_n (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : (σ.side w32 c a b yes).n = σ.n := by
  have e : ∀ a b, (σ.equal a b).n = σ.n := by intro a b; unfold KSt.equal; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  unfold KSt.side
  split
  · rfl
  · split <;> first | exact e _ _ | exact (under_same _ _ _ _).1 | (split <;> first | rfl | exact (signed_same _ _ _).1 | exact (unlike_same _ _ _).1) | rfl

/-- The units of a side are worth the same. -/
theorem side_units {w32 : Bool} {c : JmpCond} {a b : Vl} {yes : Bool} (h : jccV w32 c (a.ev ρ) (b.ev ρ) = yes) {v : Vl} (hv : σ.units = some v) (hk : v.ok ρ.size = true) :
    ∃ v', (σ.side w32 c a b yes).units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ := by
  have e : ∀ a b : Vl, a.ev ρ = b.ev ρ → ∃ v', (σ.equal a b).units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ := by
    intro a b h
    unfold KSt.equal
    split
    · rename_i i c y
      refine ⟨v.put i (y - c), by simp [KSt.learn, hv], Vl.ok_put hk, Vl.ev_put ?_ _⟩
      simp only [Vl.ev] at h
      rw [← h, UInt64.add_sub_cancel]
    · simp only [Vl.ev] at h
      split
      · rename_i hj; exact ⟨_, by simp only [KSt.swap, hv]; rfl, Vl.ok_swap hj hk, Vl.ev_swap (swap_of h) _⟩
      split
      · rename_i hj; exact ⟨_, by simp only [KSt.swap, hv]; rfl, Vl.ok_swap hj hk, Vl.ev_swap (swap_of h.symm) _⟩
      · exact ⟨v, hv, hk, rfl⟩
    · exact ⟨v, hv, hk, rfl⟩
  have b : ∀ x y d, ∃ v', (σ.under x y d).units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ := fun x y d => ⟨v, by rw [(under_same _ _ _ _).2]; exact hv, hk, rfl⟩
  have b' : ∀ a y, ∃ v', (σ.signed a y).units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ := fun a y => ⟨v, by rw [(signed_same _ _ _).2]; exact hv, hk, rfl⟩
  have b'' : ∀ a y, ∃ v', (σ.unlike a y).units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ := fun a y => ⟨v, by rw [(unlike_same _ _ _).2]; exact hv, hk, rfl⟩
  unfold KSt.side
  split
  · exact ⟨v, hv, hk, rfl⟩
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split <;> first
    | exact b _ _ _
    | (split <;> first | exact ⟨v, hv, hk, rfl⟩ | exact b' _ _ | exact b'' _ _)
    | exact ⟨v, hv, hk, rfl⟩
    | (refine e _ _ ?_; simpa [jccV, evalJcc64] using h)

/-- A branch, with what it says of its operands. -/
theorem side_follow {w32 : Bool} {c : JmpCond} {a b : Vl} {yes : Bool} {nx : Nat} {t t' : GTree} (hj : jccV w32 c (a.ev ρ) (b.ev ρ) = yes) (ht : gtree P.version t ρ m = gtree P.version t' ρ m)
    (hn : ρ.size = σ.n) (hi : ∀ p, 0 < p.cu → KRel L σ ρ m p → (a.ok ρ.size = true ∧ b.ok ρ.size = true) ∧ stepInsn P sys p = .cont { p with cu := p.cu - 1, pc := nx }) :
    Follow P sys L σ ((σ.side w32 c a b yes).next nx) t t' ρ m := by
  refine ⟨ρ, m, ht, by rw [hn]; exact (side_n σ w32 c a b yes).symm, fun v hv hk => ?_, .refl ρ, .inl rfl, fun p hc hr => ⟨_, (hi p hc hr).2, rfl, (hr.side (hi p hc hr).1.1 (hi p hc hr).1.2 hj).next nx⟩⟩
  obtain ⟨v', h1, h2, h3⟩ := side_units hj hv hk
  exact ⟨v'.plus (0 - 1), by simp [KSt.next, h1], Vl.ok_plus _ h2, by rw [Vl.ev_plus, h3]⟩

theorem jcc_ev {w32 : Bool} {c : JmpCond} {a b : Option Vl} {taken nx : Nat} {t : GTree} {nxt : Next} (hn : ρ.size = σ.n)
    (hs : kstep.branch σ w32 c a b taken nx t = some nxt) (x y : VmState → UInt64)
    (hxy : ∀ p, KRel L σ ρ m p → Is ρ a (x p) ∧ Is ρ b (y p))
    (hi : ∀ p, 0 < p.cu → p.pc = σ.pc → stepInsn P sys p = .cont { p with cu := p.cu - 1, pc := if jccV w32 c (x p) (y p) then taken else nx }) :
    Good P sys L σ t ρ m nxt := by
  unfold kstep.branch at hs
  split at hs
  · rename_i u v
    cases hs
    refine plain_follow hn rfl fun p hc hr => ⟨p, rfl, ?_, hr⟩
    obtain ⟨ha, hb⟩ := hxy p hr
    rw [hi p hc hr.pc, (ha _ rfl).2, (hb _ rfl).2]
    rfl
  · rename_i a b _
    split at hs
    · rename_i w32' c' a' b' yes no
      split at hs
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        cases hs
        cases hj : jccV w32 c (a.ev ρ) (b.ev ρ) with
        | true =>
          refine .inl (side_follow hj (by simp [gtree, hj]) hn fun p hc hr => ?_)
          obtain ⟨ha, hb⟩ := hxy p hr
          exact ⟨⟨(ha _ rfl).1, (hb _ rfl).1⟩, by rw [hi p hc hr.pc, (ha _ rfl).2, (hb _ rfl).2, ite_eq_left hj]⟩
        | false =>
          refine .inr (side_follow hj (by simp [gtree, hj]) hn fun p hc hr => ?_)
          obtain ⟨ha, hb⟩ := hxy p hr
          exact ⟨⟨(ha _ rfl).1, (hb _ rfl).1⟩, by rw [hi p hc hr.pc, (ha _ rfl).2, (hb _ rfl).2, hj]; rfl⟩
      · cases hs
    · cases hs
  · cases hs

theorem not_le_zero {c : Int64} (h : 0 < c) : ¬ c ≤ 0 := by
  intro h'; exact absurd (Int64.lt_iff_toInt_lt.mp h) (Int.not_lt.mpr (Int64.le_iff_toInt_le.mp h'))

/-- One step of the machine at a known instruction. -/
theorem step_at {p : VmState} {i : Insn} (hpc : p.pc = σ.pc) (hi : P.insns[σ.pc]! = some i) :
    stepInsn P sys p = Trjitt.Decompile.fetched P (some i) sys p := by
  rw [← Trjitt.Decompile.fetch_eq, hpc, hi]

theorem mov_any (ver : Version) (w32 imm : Bool) (x x' y : UInt64) : aluV ver w32 imm .mov x y = aluV ver w32 imm .mov x' y := by
  cases w32 <;> simp [aluV, evalAlu64, evalAlu32]

/-- The first operand as `kstep` takes it: a move has none. -/
theorem first_is (op : AluOp) (d : Reg) (p : VmState) (h : KRel L σ ρ m p) :
    Is ρ (if op = .mov then some (.k 0) else σ.reg d) (if op = .mov then 0 else p.getReg d) := by
  split
  · exact .const ρ 0
  · exact h.reg' d

theorem first_eval {ver : Version} {w32 imm : Bool} {op : AluOp} {a y : UInt64} {v : Option UInt64} (h : aluV ver w32 imm op (if op = .mov then 0 else a) y = v) :
    aluV ver w32 imm op a y = v := by
  split at h
  · rename_i e; subst e; rw [mov_any (x' := 0)]; exact h
  · exact h

theorem FramesAre.back {l : List KFrame} {f : KFrame} {fs : Array CallFrame} (h : FramesAre ρ (f :: l) fs.toList.reverse) :
    fs.size > 0 ∧ FrameIs ρ f fs.back! ∧ FramesAre ρ l fs.pop.toList.reverse := by
  generalize hr : fs.toList.reverse = r at h
  cases h with
  | cons hf hl =>
    rename_i c k
    have e : fs.toList = k.reverse ++ [c] := by
      have := congrArg List.reverse hr; simpa using this
    have hsz : fs.size = k.length + 1 := by rw [← Array.length_toList, e]; simp
    refine ⟨by omega, ?_, ?_⟩
    · have : fs.back! = c := by
        rw [Array.back!, getElem!_pos fs _ (by omega), ← Array.getElem_toList]
        simp only [e, hsz]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [this]; exact hf
    · have : fs.pop.toList.reverse = k := by
        rw [Array.toList_pop, e]; simp
      rw [this]; exact hl

theorem set5 {p : VmState} (h : KRel L σ ρ m p) {f : KFrame} {c : CallFrame} (hf : FrameIs ρ f c) :
    KRel L ((((σ.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9 |>.set 10 (some (.k f.r10))) ρ m
      (p.setReg 6 c.savedR6 |>.setReg 7 c.savedR7 |>.setReg 8 c.savedR8 |>.setReg 9 c.savedR9 |>.setReg 10 c.savedR10) :=
  ((((h.setReg (by decide) hf.r6).setReg (by decide) hf.r7).setReg (by decide) hf.r8).setReg (by decide) hf.r9).setReg (by decide)
    (by rw [hf.r10]; exact .const ρ _)

/-- A call of a function: the caller waits. -/
theorem call_follow {i : Insn} {tgt : Nat} {t : GTree} {nxt : Next} (hn : ρ.size = σ.n)
    (hs : (pushFrame σ (σ.pc + i.slots) (callFrameBump P.version P.cfg)).map (fun σ => Next.one (σ.next tgt) t) = some nxt) (hret : σ.pc + i.slots < 2 ^ 64)
    (hi : ∀ p, 0 < p.cu → KRel L σ ρ m p → p.frames.size = σ.frames.length →
      stepInsn P sys p = .cont { p.setReg 10 (p.getReg 10 + callFrameBump P.version P.cfg) with
        frames := p.frames.push ⟨p.getReg 6, p.getReg 7, p.getReg 8, p.getReg 9, p.getReg 10, σ.pc + i.slots⟩, cu := p.cu - 1, pc := tgt }) :
    Good P sys L σ t ρ m nxt := by
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨τ, hp, rfl⟩ := hs
  unfold pushFrame at hp
  split at hp
  · rename_i c hreg
    cases hp
    refine plain_follow (σ' := { σ.set 10 (some (.k (c + callFrameBump P.version P.cfg))) with frames := _ }) hn rfl fun p hc hr => ?_
    have h10 := (hr.reg' 10 _ hreg).2
    simp only [Vl.ev] at h10
    have hlen := hr.frames.length
    simp only [List.length_reverse, Array.length_toList] at hlen
    refine ⟨{ p.setReg 10 (p.getReg 10 + callFrameBump P.version P.cfg) with
        frames := p.frames.push ⟨p.getReg 6, p.getReg 7, p.getReg 8, p.getReg 9, p.getReg 10, σ.pc + i.slots⟩ }, rfl, hi p hc hr hlen.symm, ?_⟩
    have hk := hr.setReg (d := 10) (x := some (.k (c + callFrameBump P.version P.cfg))) (y := p.getReg 10 + callFrameBump P.version P.cfg) (by decide)
      (by rw [h10]; exact .const ρ _)
    exact { hk with
      frames := by
        show FramesAre ρ _ (p.frames.push _).toList.reverse
        simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        exact .cons ⟨⟨rfl, (UInt64.toNat_ofNat_of_lt' hret).symm⟩, hr.reg' 6, hr.reg' 7, hr.reg' 8, hr.reg' 9, h10⟩ hr.frames }
  · cases hp

set_option maxHeartbeats 800000 in
/-- **One instruction.** -/
theorem kstep_sound (hg : P.cfg.enableStackFrameGaps = false) {t : GTree} {nxt : Next} (hs : kstep P L σ t = some nxt)
    (hn : ρ.size = σ.n) : Good P sys L σ t ρ m nxt := by
  unfold kstep at hs
  split at hs
  · cases hs
  rename_i hlt
  split at hs
  · cases hs
  rename_i i hi
  have hcu : ∀ {p : VmState}, 0 < p.cu → ¬ p.cu ≤ 0 := fun h => not_le_zero h
  dsimp only at hs
  cases i with
  | alu64Imm op d imm =>
    dsimp only at hs
    split at hs
    · rename_i hd
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
      refine alu_follow hn hd hs (fun p => if op = .mov then 0 else p.getReg d) (fun _ => sext32To64 imm) (fun p h => ⟨first_is op d p h, .const ρ _⟩) fun p hc hpc => ⟨fun v hv => ?_, fun hv => ?_⟩
      all_goals
        have hv := first_eval hv
        simp only [aluV, Bool.false_eq_true, ↓reduceIte] at hv
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
        simp only [VmState.getReg] at hv ⊢
        rw [hv]
      · rfl
      · exact ⟨_, _, rfl, by decide, rfl⟩
    · cases hs
  | alu64Reg op d s =>
    dsimp only at hs
    split at hs
    · rename_i hd
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
      refine alu_follow hn hd hs (fun p => if op = .mov then 0 else p.getReg d) (fun p => p.getReg s) (fun p h => ⟨first_is op d p h, h.reg' s⟩) fun p hc hpc => ⟨fun v hv => ?_, fun hv => ?_⟩
      all_goals
        have hv := first_eval hv
        simp only [aluV, Bool.false_eq_true, ↓reduceIte] at hv
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
        simp only [VmState.getReg] at hv ⊢
        rw [hv]
      · rfl
      · exact ⟨_, _, rfl, by decide, rfl⟩
    · cases hs
  | alu32Imm op d imm =>
    dsimp only at hs
    split at hs
    · rename_i hd
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
      refine alu_follow hn hd hs (fun p => if op = .mov then 0 else p.getReg d) (fun _ => sext32To64 imm) (fun p h => ⟨first_is op d p h, .const ρ _⟩) fun p hc hpc => ⟨fun v hv => ?_, fun hv => ?_⟩
      all_goals
        have hv := first_eval hv
        simp only [aluV, ↓reduceIte] at hv
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
        simp only [VmState.getReg] at hv ⊢
        rw [hv]
      · rfl
      · exact ⟨_, _, rfl, by decide, rfl⟩
    · cases hs
  | alu32Reg op d s =>
    dsimp only at hs
    split at hs
    · rename_i hd
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
      refine alu_follow hn hd hs (fun p => if op = .mov then 0 else p.getReg d) (fun p => p.getReg s) (fun p h => ⟨first_is op d p h, h.reg' s⟩) fun p hc hpc => ⟨fun v hv => ?_, fun hv => ?_⟩
      all_goals
        have hv := first_eval hv
        simp only [aluV, ↓reduceIte] at hv
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
        simp only [VmState.getReg] at hv ⊢
        rw [hv]
      · rfl
      · exact ⟨_, _, rfl, by decide, rfl⟩
    · cases hs
  | endian e d =>
    dsimp only at hs
    split at hs
    · rename_i hd
      have lost : ∀ t, Good P sys L σ t ρ m (.one ((σ.set d none).next (σ.pc + (Insn.endian e d).slots)) t) := fun t => by
        refine plain_follow (σ' := σ.set d none) hn rfl fun p hc hr => ⟨p.setReg d (evalEndian e (p.getReg d)), rfl, ?_, hr.setReg (by omega) (fun _ h => nomatch h)⟩
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]; rfl
      split at hs
      · rename_i c hreg
        cases hs
        refine plain_follow (σ' := σ.set d (some (.k (evalEndian e c)))) hn rfl fun p hc hr => ⟨p.setReg d (evalEndian e c), rfl, ?_, hr.setReg (by omega) (.const ρ _)⟩
        have := (hr.reg' d _ hreg).2
        simp only [Vl.ev] at this
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
        rw [← this]; rfl
      · rename_i a e' a' t'' hreg
        split at hs
        · rename_i hce
          obtain ⟨rfl, rfl⟩ := hce
          cases hs
          refine .inr ⟨_, m, rfl, by simp [KSt.next, KSt.def, hn], units_next _ rfl (.push ρ _), .push ρ _, .inl rfl, fun p hc hr => ?_⟩
          have h2 := (hr.reg' d _ hreg).2
          refine ⟨_, ?_, rfl, (hr.defReg (d := d) (by omega) _).next _⟩
          unfold stepInsn
          rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
          rw [← h2]; rfl
        · cases hs; exact lost _
      · cases hs; exact lost _
    · cases hs
  | lddw d c =>
    dsimp only at hs
    split at hs
    · rename_i hd
      cases hs
      refine plain_follow (σ' := σ.set d (some (.k c))) hn rfl fun p hc hr => ⟨p.setReg d c, rfl, ?_, hr.setReg (by omega) (.const ρ _)⟩
      unfold stepInsn
      rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]; rfl
    · cases hs
  | ldx w d s off =>
    dsimp only at hs
    split at hs
    · rename_i hd
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
      refine load_follow hn hd hs (fun p => p.getReg s + offV off) (fun p h => (h.reg' s).plus _) fun p hc hpc => ⟨fun v hv => ?_, fun hv => ?_⟩
      all_goals
        unfold stepInsn
        rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
        simp only [VmState.getReg, offV] at hv ⊢
        rw [load_cfg hg, hv]
      · rfl
      · exact ⟨_, _, rfl, by decide, rfl⟩
    · cases hs
  | stx w d s off =>
    dsimp only at hs
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
    refine store_follow hn hs (fun p => p.getReg d + offV off) (fun p => p.getReg s) (fun p h => ⟨(h.reg' d).plus _, h.reg' s⟩) fun p hc hpc => ⟨fun q hv => ?_, fun hv => ?_⟩
    all_goals
      unfold stepInsn
      rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
      simp only [VmState.getReg, offV] at hv ⊢
      rw [store_cfg hg, hv]
    exact ⟨_, _, rfl, by decide, rfl⟩
  | stImm w d off imm =>
    dsimp only at hs
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨⟨σ', t'⟩, hs, rfl⟩ := hs
    refine store_follow hn hs (fun p => p.getReg d + offV off) (fun _ => sext32To64 imm) (fun p h => ⟨(h.reg' d).plus _, .const ρ _⟩) fun p hc hpc => ⟨fun q hv => ?_, fun hv => ?_⟩
    all_goals
      unfold stepInsn
      rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]
      simp only [VmState.getReg, offV] at hv ⊢
      rw [store_cfg hg, hv]
    exact ⟨_, _, rfl, by decide, rfl⟩
  | ja off =>
    dsimp only at hs
    cases hs
    refine plain_follow (σ' := σ) hn rfl fun p hc hr => ⟨p, rfl, ?_, hr⟩
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
  | jcc64Imm c d off imm =>
    dsimp only at hs
    refine jcc_ev hn hs (fun p => p.getReg d) (fun _ => sext32To64 imm) (fun p h => ⟨h.reg' d, .const ρ _⟩) fun p hc hpc => ?_
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]; rfl
  | jcc64Reg c d s off =>
    dsimp only at hs
    refine jcc_ev hn hs (fun p => p.getReg d) (fun p => p.getReg s) (fun p h => ⟨h.reg' d, h.reg' s⟩) fun p hc hpc => ?_
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]; rfl
  | jcc32Imm c d off imm =>
    dsimp only at hs
    refine jcc_ev hn hs (fun p => p.getReg d) (fun _ => sext32To64 imm) (fun p h => ⟨h.reg' d, .const ρ _⟩) fun p hc hpc => ?_
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]; rfl
  | jcc32Reg c d s off =>
    dsimp only at hs
    refine jcc_ev hn hs (fun p => p.getReg d) (fun p => p.getReg s) (fun p h => ⟨h.reg' d, h.reg' s⟩) fun p hc hpc => ?_
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hpc]; exact hlt), hpc, hi]; rfl
  | callImm tgt =>
    dsimp only at hs
    split at hs
    · cases hs
    rename_i hcall
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hcall
    refine call_follow hn hs (by omega) fun p hc hr hlen => ?_
    unfold stepInsn
    rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
    dsimp only
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true]; exact hcall.1.1),
      ite_eq_right (by rw [hlen]; exact hcall.1.2)]
    rfl
  | callSyscall h => cases hs
  | callReg r =>
    dsimp only at hs
    split at hs
    · rename_i a hreg
      split at hs
      · cases hs
      rename_i hcall
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcall
      refine call_follow hn hs (by omega) fun p hc hr hlen => ?_
      have ha := (hr.reg' r _ hreg).2
      simp only [Vl.ev, VmState.getReg] at ha
      unfold stepInsn
      rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
      dsimp only
      rw [ite_eq_right (by rw [hlen]; exact hcall.1.2)]
      simp only [VmState.getReg, ha]
      rw [ite_eq_right hcall.1.1.1, ite_eq_right hcall.1.1.2]
      rfl
    · cases hs
  | exit =>
    dsimp only at hs
    split at hs
    · rename_i τ ret hp
      cases hs
      unfold popFrame at hp
      split at hp
      · cases hp
      rename_i f l hf
      cases hret : f.ret with
      | v i c => rw [hret] at hp; cases hp
      | k c =>
      rw [hret] at hp
      cases hp
      refine plain_follow (σ' := { ((((σ.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).set 10 (some (.k f.r10)) with frames := l }) hn rfl fun p hc hr => ?_
      have hfr := hr.frames
      rw [hf] at hfr
      obtain ⟨h1, h2, h3⟩ := hfr.back
      refine ⟨{ (p.setReg 6 p.frames.back!.savedR6 |>.setReg 7 p.frames.back!.savedR7 |>.setReg 8 p.frames.back!.savedR8
          |>.setReg 9 p.frames.back!.savedR9 |>.setReg 10 p.frames.back!.savedR10) with frames := p.frames.pop }, rfl, ?_, { set5 hr h2 with frames := h3 }⟩
      unfold stepInsn
      rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
      dsimp only
      have hrt := h2.ret.2
      rw [hret] at hrt
      simp only [Vl.ev] at hrt
      rw [ite_eq_left h1, hrt]
      rfl
    · split at hs
      · rename_i r u
        split at hs
        · rename_i hcd
          obtain ⟨hf, hr0, hu⟩ := hcd
          cases hs
          refine ⟨_, _, rfl, fun v hv => ?_, fun p hc hr => ?_⟩
          · rw [hv] at hu
            simp only [Option.map_some, Option.some.injEq] at hu
            rw [← hu, Vl.ev_plus]
          have hfr := hr.frames
          rw [hf] at hfr
          have hl := hfr.length
          simp only [List.length_nil, List.length_reverse, Array.length_toList] at hl
          refine ⟨{ p with cu := p.cu - 1 }, ?_, (hr.reg' 0 _ hr0).2, rfl, ⟨rfl, rfl⟩, hr.world, hr.mem.mono hr.own⟩
          · unfold stepInsn
            rw [ite_eq_right (hcu hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
            dsimp only
            rw [ite_eq_right (by omega)]
        · cases hs
      · cases hs

end
end Trjitt.Decompile.Kind
