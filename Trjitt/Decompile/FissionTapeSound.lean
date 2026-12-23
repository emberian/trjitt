import Trjitt.Decompile.FissionTapeCert
import Trjitt.ArenaSlabs

/-!
# A certified tape does what the programs do

`certifyFissionTape_sound`: on every state of the accounts where the guards of an accepted tape
hold, the programs run to their ends, leave the accounts' memory the tape leaves, and take the
units the tape says; or the last of them returns the recorded error, and the tape stores nothing.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The world at another instruction -/

/-- `E` for an instruction that found the accounts' memory `m`. -/
def World.at (E : World) (m : Mem) : World := { E with M1 := m }

section
variable {E : World} {m : Mem}

theorem at_val (x : Atom) : x.val (E.at m) = x.val E := by cases x <;> rfl

theorem at_node (n : Node) : n.val (E.at m) = n.val E := by
  cases n <;> simp only [Node.val, at_val] <;> rfl

theorem at_ok {t : Tab} (h : Ok E t) : Ok (E.at m) t := fun i n hn => by rw [at_node]; exact h i n hn

theorem at_is (ws : Array Win) (b : UInt8) (c : Cell) : c.Is (E.at m) ws b = c.Is E ws b := by
  cases c <;> simp only [Cell.Is, at_val] <;> rfl

theorem at_xok {X : XEnv} {δ : Nat → Int} (h : XOk E X δ) : XOk (E.at m) X δ where
  facts := ⟨h.facts.truth, h.facts.eqc⟩
  wins := {
    ok := fun w hw => by
      have := h.wins.ok w hw
      exact ⟨by simpa only [at_val] using this.d, by simpa only [at_val] using this.disp, this.lt, this.low, this.high, this.zlo, this.zhi,
        this.slo, this.shi⟩
    rep := fun w hw => by simpa only [at_val] using h.wins.rep w hw
    apart := h.wins.apart }

theorem at_calls {X : XEnv} (h : CallsOk E X) : CallsOk (E.at m) X := by
  have e : Atom.val (E.at m) = Atom.val E := funext at_val
  unfold CallsOk
  rw [e]
  exact h

theorem at_acct {X : XEnv} {fixed : Std.HashMap Nat Cell} {moved : Std.HashMap Nat (Nat × Cell)} {Mc : Mem} :
    AcctRel (E.at m) X fixed moved Mc ↔ AcctRel E X fixed moved Mc := by
  constructor
  · intro h
    exact ⟨by simpa only [at_is] using h.fix, by simpa only [at_is, at_val] using h.mov, fun a => by have := h.rest a; simp only [at_val] at this ⊢; exact this⟩
  · intro h
    exact ⟨by simpa only [at_is] using h.fix, by simpa only [at_is, at_val] using h.mov, fun a => by have := h.rest a; simp only [at_val] at this ⊢; exact this⟩

theorem at_charge (τ : XSt) : charge (E.at m) τ = charge E τ := by simp only [charge, at_val]

end

/-! ## Into an instruction, and out of it -/

theorem pos_lay {f : Frame} (hf : f.Ok) {a j : Nat} (h : f.pos a = some j) : f.lay j = some a := by
  unfold Frame.pos at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  rw [← Array.find?_toList] at hs
  have h1 := List.find?_some hs
  simp only [decide_eq_true_eq] at h1
  rw [lay_of hf (List.mem_of_find?_eq_some hs) (by omega)]
  congr 1
  omega

theorem pos_none {f : Frame} {a : Nat} (h : f.pos a = none) (j : Nat) : f.lay j ≠ some a := by
  intro g
  obtain ⟨s, hs, h1, h2, h3⟩ := lay_span g
  unfold Frame.pos at h
  rw [Option.map_eq_none_iff, ← Array.find?_toList, List.find?_eq_none] at h
  have := h s hs
  simp only [decide_eq_true_eq] at this
  omega

theorem image_get {f : Frame} {M : Mem} {j : Nat} (hj : j < f.base.size) :
    (f.image M).get! j = match f.lay j with
      | some a => M a
      | none => f.base.get! j := by
  show (Array.ofFn (n := f.base.size) fun j => match f.lay j.val with
      | some a => M a
      | none => f.base.get! j.val)[j]! = _
  rw [getElem!_pos _ j (by simpa using hj)]
  simp

section
variable {E : World} {F : FEnv} {Mc : Mem} {c0 : Int} {τ : XSt}

/-- The checker's state as an instruction starts. -/
def startOf (f : Frame) (P : Prog) (τ : XSt) : XSt :=
  { τ with
    pc := P.p.entryPc, regs := f.regs.map (some ∘ .k), frames := #[], stack := {}, stk0 := f.stack, heap := {}, pad := {},
    used := τ.used + f.gap }

theorem start_charge : charge E (startOf F.f F.P τ) = charge E τ + F.f.gap := by
  simp only [charge, startOf]; omega

theorem entry_sim (hF : FOk F) (hA : AcctRel E F.X τ.fixed τ.moved Mc) {cu : Int64} (hcu : cu.toInt = c0 - charge E τ)
    (h0 : c0 < 2 ^ 40) (hc : (charge E (startOf F.f F.P τ) : Int) ≤ c0) :
    Sim F (E.at Mc) c0 (startOf F.f F.P τ) (F.f.entry F.P Mc (Int64.ofInt (cu.toInt - F.f.gap))) := by
  have hr : F.f.regs.size = 11 := hF.frame.2.2.1
  exact {
    pc := rfl
    nregs := hr
    nsym := by simp [startOf, hr]
    regs := fun i hi a ha => by
      simp only [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_map] at ha
      rw [Array.getElem?_eq_getElem (by omega)] at ha
      simp only [Option.map_some, Function.comp, Option.getD_some, Option.some.injEq] at ha
      subst ha
      show F.f.regs[i]! = F.f.regs[i]
      rw [getElem!_pos F.f.regs i (by omega)]
    nframes := rfl
    frames := fun i hi => by simp [startOf] at hi
    cu := by
      rw [at_charge]
      rw [start_charge] at hc ⊢
      show (Int64.ofInt (cu.toInt - F.f.gap)).toInt = _
      rw [Int64.toInt_ofInt, hcu, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
      split <;> omega
    shape := ⟨rfl, zeroByteArray_size _, rfl, rfl, zeroByteArray_size _, rfl, rfl, Array.size_ofFn, rfl, rfl, rfl, rfl⟩
    mem := ⟨Mc, {
      stack := fun j hj => by
        refine ⟨?_, ?_⟩ <;> simp only [stackCell, startOf, Std.HashMap.getElem?_empty, hj, if_true]
        · exact ArenaSlabs.zeroByteArray_get! _ _
        · trivial
      heap := fun j hj => by
        refine ⟨?_, ?_⟩ <;> simp only [startOf, Std.HashMap.getElem?_empty, Option.getD_none]
        · exact ArenaSlabs.zeroByteArray_get! _ _
        · trivial
      pad := fun j hj hl => by
        refine ⟨?_, ?_⟩ <;> simp only [startOf, Std.HashMap.getElem?_empty, Option.getD_none]
        · show (F.f.image Mc).get! j = _
          rw [image_get hj, hl]
        · trivial
      input := fun j a hl => by
        show (F.f.image Mc).get! j = _
        rw [image_get (lay_lt hF.frame hl), hl]
      acct := at_acct.mpr hA
      out := fun a _ => rfl }⟩ }

theorem back_eq (hF : FOk F) {s : VmState} {M1 Mc' : Mem} (h : MemRel F (E.at M1) τ (bytesOf s.mem) Mc') : F.f.back M1 s.mem.input.data = Mc' := by
  funext a
  unfold Frame.back
  split
  · rename_i j hp
    exact h.input j a (pos_lay hF.frame hp)
  · rename_i hp
    exact (h.out a (pos_none hp)).symm

/-- The handler `sys` keeps the contract of the system calls the checker follows, its clock is the one
the tape reads, and it derives addresses with SHA-256 and the curve. -/
def Honest (P : Prog) (M : Mem) (sys : SyscallHandler) : Prop :=
  ∃ sv, Sym.SysOkOn sysKeys P.p.cfg sv 1 {} sys ∧
    ∃ b, sv.find SYSVAR_CLOCK_ID = some b ∧ b.size = 40 ∧ ∀ j, j < 40 → b.get! j = M (clockAt + j)

/-- What running the instructions `fs` comes to, when the checker's run of them came to `r`. -/
def Ends (E : World) (X : XEnv) (sys : SysOf) (n : Nat) (code : UInt64) (c0 : Int) (i : Nat) (fs : List Frame) (Mc : Mem) (cu : Int64) (r : Bool × XSt) : Prop :=
  (r.1 = true ∧ ∃ Mf, runFrames sys X.Ps n i fs Mc cu = some (.done Mf (c0 - charge E r.2)) ∧ AcctRel E X r.2.fixed r.2.moved Mf) ∨
    (r.1 = false ∧ runFrames sys X.Ps n i fs Mc cu = some (.failed (i + fs.length - 1) code (c0 - charge E r.2)) ∧ fs ≠ [] ∧ code ≠ 0)

theorem runAll_spec {X : XEnv} {δ : Nat → Int} {sys : SysOf} (hX : XOk E X δ) (hC : CallsOk E X) (hP : E.Ps = X.Ps)
    (hS : ∀ P ∈ X.Ps, Honest P E.M (sys P)) {code : UInt64} (h0 : c0 < 2 ^ 40) {fuel n : Nat} (hn : c0 ≤ n) :
    ∀ (fs : List Frame) (τ : XSt), Spec E (runAll X code fuel fs τ) fun r => charge E τ ≤ charge E r.2 ∧ ((charge E r.2 : Int) ≤ c0 →
      ∀ (i : Nat) (Mc : Mem) (cu : Int64), AcctRel E X τ.fixed τ.moved Mc → cu.toInt = c0 - charge E τ → Ends E X sys n code c0 i fs Mc cu r) := by
  intro fs
  induction fs with
  | nil =>
    intro τ
    exact Spec.pure ⟨Nat.le_refl _, fun _ i Mc cu hA hcu => .inl ⟨rfl, Mc, by rw [runFrames, hcu], hA⟩⟩
  | cons f fs ih =>
    intro τ
    unfold runAll
    split
    · rename_i P hPs
      refine Spec.guard fun hl => ?_
      have hF : FOk { X := X, P := P, pi := f.prog, f := f, cx := ctxOf P f } := ⟨rfl, hl.1, hl.2⟩
      have hrun : Spec E (run { X := X, P := P, pi := f.prog, f := f, cx := ctxOf P f } fuel (startOf f P τ)) fun τ' =>
          charge E τ + f.gap ≤ charge E τ' ∧ ((charge E τ' : Int) ≤ c0 → ∀ (Mc : Mem) (cu : Int64), AcctRel E X τ.fixed τ.moved Mc →
            cu.toInt = c0 - charge E τ → ∃ s' Mc', runFuel P.p (sys P) n (f.entry P Mc (Int64.ofInt (cu.toInt - f.gap))) = .halt .ok s' ∧
              s'.cu.toInt = c0 - charge E τ' ∧ f.back Mc s'.mem.input.data = Mc' ∧ AcctRel E X τ'.fixed τ'.moved Mc' ∧
              ∀ x, τ'.regs.getD 0 none = some x → s'.getReg 0 = x.val E) := by
        intro t τ' t' e ok
        have hg := run_grows _ _ t τ' t' e ok
        have hsc := start_charge (E := E) (F := { X := X, P := P, pi := f.prog, f := f, cx := ctxOf P f }) (τ := τ)
        dsimp only at hsc
        refine ⟨by rw [← hsc]; exact hg, fun hc Mc cu hA hcu => ?_⟩
        have H : Hyp { X := X, P := P, pi := f.prog, f := f, cx := ctxOf P f } (E.at Mc) δ (sys P) := {
          xok := at_xok hX
          fok := hF
          calls := at_calls hC
          prog := hPs
          progs := hP
          sys := ⟨hS P (Array.mem_of_getElem? hPs)⟩ }
        obtain ⟨s', k, e1, e2, e3⟩ := run_spec H fuel _ _ (entry_sim hF hA hcu h0 (by dsimp only; omega)) t τ' t' e (at_ok ok) (by rw [at_charge]; exact hc)
        rw [at_charge, at_charge] at e3
        obtain ⟨Mc', hm⟩ := e2.mem
        refine ⟨s', Mc', ?_, by rw [← at_charge (m := Mc)]; exact e2.cu, back_eq hF hm, at_acct.mp hm.acct, fun x hx => ?_⟩
        · have := e1 (n - k)
          rwa [show k + (n - k) = n by omega] at this
        · have := e2.regs 0 (by decide) x hx
          rw [at_val] at this
          exact this
      refine Spec.bind hrun fun τ' hτ => Spec.bind (P := fun x => τ'.regs.getD 0 none = some x) ?_ fun x hx => Spec.bind Spec.table fun t ok => ?_
      · unfold XSt.reg
        split
        · rename_i x hx; exact Spec.pure hx
        · exact Spec.fail
      · split
        · rename_i v hv
          have hxv := Facts.value_sound hX.facts ok hv
          split
          · rename_i hv0
            refine (ih τ').mono fun r hr => ⟨by omega, fun hc i Mc cu hA hcu => ?_⟩
            obtain ⟨s', Mc', g1, g2, g3, g4, g5⟩ := hτ.2 (by omega) Mc cu hA hcu
            have g0 : s'.getReg 0 = 0 := by rw [g5 x hx, hxv, hv0]
            have hstep : runFrames sys X.Ps n i (f :: fs) Mc cu = runFrames sys X.Ps n (i + 1) fs Mc' s'.cu := by
              rw [runFrames, hPs]
              dsimp only
              rw [g1]
              dsimp only
              rw [if_pos g0, g3]
            rcases hr.2 hc (i + 1) Mc' s'.cu g4 g2 with ⟨b1, Mf, b2, b3⟩ | ⟨b1, b2, b3, b4⟩
            · exact .inl ⟨b1, Mf, by rw [hstep]; exact b2, b3⟩
            · refine .inr ⟨b1, ?_, by simp, b4⟩
              rw [hstep, b2]
              congr 2
              simp only [List.length_cons]
              omega
          · rename_i hv0
            refine Spec.guard fun hcode => Spec.pure ⟨by dsimp only; omega, fun hc i Mc cu hA hcu => .inr ⟨rfl, ?_, by simp, by rw [← hcode.1]; exact hv0⟩⟩
            obtain ⟨s', Mc', g1, g2, g3, g4, g5⟩ := hτ.2 hc Mc cu hA hcu
            have g0 : s'.getReg 0 = code := by rw [g5 x hx, hxv, hcode.1]
            have hfs : fs = [] := List.isEmpty_iff.mp hcode.2
            subst hfs
            rw [runFrames, hPs]
            dsimp only
            rw [g1]
            dsimp only
            rw [if_neg (by rw [g0, ← hcode.1]; exact hv0), g0, g2]
            rfl
        · exact Spec.fail
    · exact Spec.fail

end

/-! ## The stores -/

/-- Where a store goes. -/
def StoreAt.addr (E : World) (X : XEnv) (s : StoreAt) : Nat :=
  match s.win with
  | none => s.a
  | some w => atx s.a (X.wins[w]!.d.val E)

def StoreAt.Ok (X : XEnv) (s : StoreAt) : Prop :=
  ∀ w, s.win = some w → w < X.wins.size ∧ X.wins[w]!.lo ≤ s.a ∧ s.a + s.w.bytes.toNat ≤ X.wins[w]!.hi ∧ X.wins[w]!.fixedAt = false

section
variable {Ps : Array Prog} {t : FissionTape} {M : Mem} {E : World} {X : XEnv} {δ : Nat → Int}

theorem fixed_at (h : WinsOk E X.wins δ) {w a : Nat} (hw : w < X.wins.size) (h1 : X.wins[w]!.lo ≤ a) (h2 : a ≤ X.wins[w]!.hi)
    (hf : X.wins[w]!.fixedAt = true) : atx a (X.wins[w]!.d.val E) = a := by
  have hW := h.ok w hw
  have := hW.at h1 h2
  have := hW.low
  have := hW.high
  unfold Win.fixedAt at hf
  simp only [decide_eq_true_eq] at hf
  omega

theorem stores_spec {fin : TSt} (hW : WinsOk E X.wins δ) {vals : Array Atom} (hv : ∀ k, k < vals.size → (opnd vals k).val E = fin.vals.getD k 0) :
    ∀ (l : List FissionOp) (s : TSt) (ss : List StoreAt), trun Ps t M l s = some fin → s.vals.size + l.length ≤ vals.size →
      (∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s.vals.size + i) → storesOf X vals l = .ok ss →
      fin.stores = (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse ++ s.stores ∧ ∀ q ∈ ss, q.Ok X := by
  intro l
  induction l with
  | nil => intro s ss h _ _ hs; cases h; cases hs; exact ⟨rfl, fun q hq => by cases hq⟩
  | cons o l ih =>
    intro s ss h hn hr hs
    have hgets := (trun_vals _ _ _ h).2
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := tstep_vals h1
    have hsz : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    simp only [List.length_cons] at hn
    have hr1 : ∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s1.vals.size + i := fun i hi a ha => by
      have := hr (i + 1) (by simpa using hi) a (by simpa using ha)
      omega
    have val : ∀ a ∈ o.refs, s.v a = (opnd vals a).val E := fun a ha => by
      have h0 : a < s.vals.size := by simpa using hr 0 (by simp) a (by simpa using ha)
      rw [hv a (by omega), hgets a h0]
      rfl
    have go := ih s1
    cases o <;> simp only [storesOf] at hs
    case store w a at' =>
      simp only [tstep, Option.some.injEq] at h1
      cases hl : storesOf X vals l with
      | error e => rw [hl] at hs; cases hs
      | ok ss1 =>
        rw [hl] at hs
        cases hs
        obtain ⟨g1, g2⟩ := go ss1 h2 (by omega) hr1 hl
        refine ⟨?_, fun q hq => ?_⟩
        · rw [g1, ← h1, List.map_cons, List.reverse_cons, List.append_assoc]
          simp only [StoreAt.addr, val a (by simp [FissionOp.refs])]
          rfl
        · rcases List.mem_cons.mp hq with rfl | hq
          · intro w hw; cases hw
          · exact g2 q hq
    case storex w a b at' =>
      simp only [tstep, Option.some.injEq] at h1
      split at hs
      · rename_i w' hf
        have hf1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hf2 := List.find?_some hf
        simp only [decide_eq_true_eq] at hf2
        cases hl : storesOf X vals l with
        | error e => rw [hl] at hs; cases hs
        | ok ss1 =>
          rw [hl] at hs
          cases hs
          obtain ⟨g1, g2⟩ := go ss1 h2 (by omega) hr1 hl
          refine ⟨?_, fun q hq => ?_⟩
          · rw [g1, ← h1, List.map_cons, List.reverse_cons, List.append_assoc]
            congr 1
            simp only [StoreAt.addr, val a (by simp [FissionOp.refs]), val b (by simp [FissionOp.refs]), List.singleton_append]
            congr 2
            cases hfx : X.wins[w']!.fixedAt with
            | true => simp only [if_true]; rw [← hf2.1]; exact fixed_at hW hf1 hf2.2.1 (by omega) hfx
            | false => simp only [Bool.false_eq_true, if_false]; rw [hf2.1]
          · rcases List.mem_cons.mp hq with rfl | hq
            · intro w0 hw
              dsimp only at hw
              split at hw
              · cases hw
              · rename_i hfx
                cases hw
                exact ⟨hf1, hf2.2.1, hf2.2.2, by simpa using hfx⟩
            · exact g2 q hq
      · cases hs
    all_goals
      have hst : s1.stores = s.stores := by
        simp only [tstep, TSt.push] at h1
        repeat' split at h1
        all_goals first | (cases h1; done) | (cases h1; rfl)
      rw [← hst]
      exact go ss h2 (by omega) hr1 hs

/-- The units a tape gives. -/
theorem units_spec {fin : TSt} : ∀ (l : List FissionOp) (s : TSt) (u0 : Option Nat) (u : Nat), trun Ps t M l s = some fin →
    (∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s.vals.size + i) → (∀ a, u0 = some a → s.units = fin.vals.getD a 0 ∧ a < fin.vals.size) →
    unitsAt l u0 = some u → fin.units = fin.vals.getD u 0 ∧ u < fin.vals.size := by
  intro l
  induction l with
  | nil => intro s u0 u h _ h0 hu; cases h; exact h0 u hu
  | cons o l ih =>
    intro s u0 u h hr h0 hu
    obtain ⟨hsize, hgets⟩ := trun_vals _ _ _ h
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := tstep_vals h1
    have hsz : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    have hr1 : ∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s1.vals.size + i := fun i hi a ha => by
      have := hr (i + 1) (by simpa using hi) a (by simpa using ha)
      omega
    cases o <;> simp only [unitsAt] at hu
    case out a slot =>
      simp only [tstep, Option.some.injEq] at h1
      refine ih s1 _ u h2 hr1 (fun b hb => ?_) hu
      have ha : a < s.vals.size := by simpa using hr 0 (by simp) a (by simp [FissionOp.refs])
      split at hb
      · rename_i e
        cases hb
        refine ⟨?_, by omega⟩
        rw [← h1, hgets _ ha]
        simp [e, TSt.push, TSt.v]
      · rename_i e
        have := h0 b hb
        rw [← h1]
        simpa [e, TSt.push] using this
    all_goals
      have hst : s1.units = s.units := by
        simp only [tstep, TSt.push] at h1
        repeat' split at h1
        all_goals first | (cases h1; done) | (cases h1; rfl)
      exact ih s1 u0 u h2 hr1 (fun a ha => by rw [hst]; exact h0 a ha) hu

/-- A store that leaves what the programs left, in `Mf`. -/
def Matches (E : World) (X : XEnv) (Mf : Mem) (τ : XSt) (s : StoreAt) : Prop :=
  ∀ i, i < s.w.bytes.toNat → byteOf (s.x.val E) i = Mf (s.addr E X + i) ∧
    ∀ w, s.win = some w → InWin X.wins w (s.a + i) ∧ atx (s.a + i) (X.wins[w]!.d.val E) = s.addr E X + i ∧
      ∀ v c, τ.moved[s.a + i]? = some (v, c) → v = X.wins[w]!.rep

theorem storeOk_spec (hX : XOk E X δ) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) {s : StoreAt} (hs : s.Ok X) :
    Spec E (storeOk X τ s) fun b => b = true → Matches E X Mf τ s := by
  unfold storeOk
  dsimp only
  split
  · exact Spec.pure fun h => by cases h
  · rename_i hc
    rw [not_or] at hc
    obtain ⟨hunk, hclear⟩ := hc
    have h8 : s.w.bytes.toNat ≤ 8 := by rcases width_cases s.w with h | h | h | h <;> omega
    -- where the bytes are
    have place : ∀ i, i < s.w.bytes.toNat → ∀ w, s.win = some w → InWin X.wins w (s.a + i) ∧ atx (s.a + i) (X.wins[w]!.d.val E) = s.addr E X + i := fun i hi w hw => by
      obtain ⟨g1, g2, g3, g4⟩ := hs w hw
      have hW := hX.wins.ok w g1
      have e1 := hW.at (a := s.a) g2 (by omega)
      have e2 := hW.at (a := s.a + i) (by omega) (by omega)
      refine ⟨⟨g1, by omega, by omega⟩, ?_⟩
      unfold StoreAt.addr
      rw [hw]
      dsimp only
      omega
    refine Spec.bind (word_spec (F := noFrame X) hX.wins (b := fun i => Mf (s.addr E X + i)) (by simpa using h8) ?_) fun x hx => Spec.pure fun hxe => ?_
    · intro i hi
      have hi' : i < s.w.bytes.toNat := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      unfold cellOf
      cases hw : s.win with
      | none =>
        have hcl : clearOf X false (s.a + i) = true := by
          have : (List.range s.w.bytes.toNat).all (fun i => clearOf X false (s.a + i)) = true := by
            by_cases q : (List.range s.w.bytes.toNat).all (fun i => clearOf X false (s.a + i)) = true
            · exact q
            · exact absurd ⟨hw, q⟩ hclear
          exact List.all_eq_true.mp this i (List.mem_range.mpr hi')
        have := hA.read_fixed hX hcl
        simp only [StoreAt.addr, hw]
        exact this
      | some w =>
        obtain ⟨p1, p2⟩ := place i hi' w hw
        obtain ⟨g1, g2⟩ := hA.read_win hX p1 (hs w hw).2.2.2
        rw [p2] at g1 g2
        dsimp only
        split
        · rename_i v c hm
          split
          · rename_i e
            subst e
            exact g1 c hm
          · exact ⟨trivial, trivial⟩
        · rename_i hm
          refine ⟨?_, w, p1, rfl⟩
          simp only [Cell.Is, noFrame]
          rw [p1.rep_at hX, p2]
          exact g2 hm
    · have hxe : x = s.x := of_decide_eq_true hxe
      subst hxe
      intro i hi
      have := hx i (by omega)
      rw [if_pos (by simpa using hi)] at this
      refine ⟨this, fun w hw => ⟨(place i hi w hw).1, (place i hi w hw).2, fun v c hm => ?_⟩⟩
      by_cases e : v = X.wins[w]!.rep
      · exact e
      · refine absurd ?_ hunk
        refine List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
        unfold cellOf
        rw [hw]
        dsimp only
        rw [hm]
        simp only [e, if_false]

theorem storesMatch_spec (hX : XOk E X δ) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) : ∀ ss : List StoreAt, (∀ s ∈ ss, s.Ok X) →
    Spec E (storesMatch X τ ss) fun _ => ∀ s ∈ ss, Matches E X Mf τ s := by
  intro ss
  induction ss with
  | nil => intro _; exact Spec.pure fun s hs => by cases hs
  | cons s ss ih =>
    intro h
    unfold storesMatch
    refine Spec.bind (storeOk_spec hX hA (h s (by simp))) fun b hb => Spec.guard fun hbt => (ih fun q hq => h q (List.mem_cons_of_mem _ hq)).mono fun _ g q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb hbt
    · exact g q hq

/-- The bytes some store covers. -/
def coverOf (ss : List StoreAt) : Std.HashMap (Nat × Bool) Unit := ss.foldl (init := {}) fun m s =>
  (List.range s.w.bytes.toNat).foldl (fun m i => m.insert (s.a + i, s.win.isSome) ()) m

theorem coverOf_mem {ss : List StoreAt} {q : Nat × Bool} (h : (coverOf ss).contains q = true) :
    ∃ s ∈ ss, ∃ i, i < s.w.bytes.toNat ∧ (s.a + i, s.win.isSome) = q := by
  have inner : ∀ (f : Nat → Nat × Bool) (l : List Nat) (m : Std.HashMap (Nat × Bool) Unit), (l.foldl (fun m i => m.insert (f i) ()) m).contains q = true →
      m.contains q = true ∨ ∃ i ∈ l, f i = q := by
    intro f l
    induction l with
    | nil => intro m h; exact .inl h
    | cons i l ih =>
      intro m h
      rcases ih _ h with g | ⟨j, h1, h2⟩
      · rw [Std.HashMap.contains_insert, Bool.or_eq_true] at g
        rcases g with g | g
        · exact .inr ⟨i, by simp, by simpa using g⟩
        · exact .inl g
      · exact .inr ⟨j, List.mem_cons_of_mem _ h1, h2⟩
  have outer : ∀ (l : List StoreAt) (m : Std.HashMap (Nat × Bool) Unit), (l.foldl (fun m s =>
      (List.range s.w.bytes.toNat).foldl (fun m i => m.insert (s.a + i, s.win.isSome) ()) m) m).contains q = true →
      m.contains q = true ∨ ∃ s ∈ l, ∃ i, i < s.w.bytes.toNat ∧ (s.a + i, s.win.isSome) = q := by
    intro l
    induction l with
    | nil => intro m h; exact .inl h
    | cons s l ih =>
      intro m h
      rcases ih _ h with g | ⟨r, h1, h2⟩
      · rcases inner (fun i => (s.a + i, s.win.isSome)) _ _ g with g | ⟨i, h1, h2⟩
        · exact .inl g
        · exact .inr ⟨s, by simp, i, List.mem_range.mp h1, h2⟩
      · exact .inr ⟨r, List.mem_cons_of_mem _ h1, h2⟩
  rcases outer ss {} h with g | g
  · simp at g
  · exact g

theorem applyStores_spec {Mf : Mem} : ∀ l : List (Nat × MemWidth × UInt64), (∀ q ∈ l, ∀ i, i < q.2.1.bytes.toNat → byteOf q.2.2 i = Mf (q.1 + i)) →
    ∀ a, applyStores M l a = Mf a ∨ (applyStores M l a = M a ∧ ∀ q ∈ l, ¬(q.1 ≤ a ∧ a < q.1 + q.2.1.bytes.toNat)) := by
  intro l
  induction l with
  | nil => intro _ a; exact .inr ⟨rfl, fun q hq => by cases hq⟩
  | cons q l ih =>
    intro h a
    obtain ⟨b, w, v⟩ := q
    simp only [applyStores, writeM]
    split
    · rename_i hc
      left
      have := h (b, w, v) (by simp) (a - b) (by dsimp only; omega)
      rw [this]
      congr 1
      dsimp only
      omega
    · rename_i hc
      rcases ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) a with g | ⟨g1, g2⟩
      · exact .inl g
      · refine .inr ⟨g1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hc
        · exact g2 q hq

/-- The stores leave the memory the programs leave. -/
theorem stores_eq (hX : XOk E X δ) (hM : E.M = M) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) {ss : List StoreAt}
    (hm : ∀ s ∈ ss, Matches E X Mf τ s) (hall : allStored X ss τ = true) :
    applyStores M (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse = Mf := by
  funext a
  have h1 := applyStores_spec (M := M) (Mf := Mf) (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse (fun q hq i hi => by
    simp only [List.mem_reverse, List.mem_map] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    exact (hm s hs i hi).1) a
  rcases h1 with g | ⟨g1, g2⟩
  · exact g
  · rw [g1]
    have none_at : ∀ s ∈ ss, ∀ i, i < s.w.bytes.toNat → a ≠ s.addr E X + i := fun s hs i hi e => by
      refine g2 (s.addr E X, s.w, s.x.val E) (by simp only [List.mem_reverse, List.mem_map]; exact ⟨s, hs, rfl⟩) ?_
      dsimp only
      omega
    unfold allStored at hall
    rw [Bool.and_eq_true, Bool.and_eq_true, Std.HashMap.all_eq_true_iff_forall_mem_getElem, Std.HashMap.all_eq_true_iff_forall_mem_getElem] at hall
    obtain ⟨⟨c1, c2⟩, -⟩ := hall
    change ∀ a (h : a ∈ τ.fixed), decide (τ.fixed[a] = .src a ∨ (coverOf ss).contains (a, false) = true) = true at c1
    change ∀ a (h : a ∈ τ.moved), decide (τ.moved[a].2 = .srcx a τ.moved[a].1 ∨ (coverOf ss).contains (a, true) = true) = true at c2
    rcases hA.rest a with g | ⟨c, g⟩ | ⟨b, v, c, g, ga⟩
    · rw [g, hM]
    · obtain ⟨hin, e⟩ := Std.HashMap.getElem?_eq_some_iff.mp g
      rcases of_decide_eq_true (c1 a hin) with q | q
      · have := (hA.fix a c g).1
        rw [← e, q] at this
        simp only [Cell.Is] at this
        rw [this, hM]
      · obtain ⟨s, hs, i, hi, e2⟩ := coverOf_mem q
        have hn : s.win = none := by simpa using congrArg Prod.snd e2
        refine absurd ?_ (none_at s hs i hi)
        have : a = s.a + i := (congrArg Prod.fst e2).symm
        simp only [StoreAt.addr, hn]
        exact this
    · obtain ⟨hin, e⟩ := Std.HashMap.getElem?_eq_some_iff.mp g
      rcases of_decide_eq_true (c2 b hin) with q | q
      · have := (hA.mov b v c g).1
        rw [e] at q
        dsimp only at q
        rw [q] at this
        simp only [Cell.Is] at this
        rw [ga, this, hM]
      · obtain ⟨s, hs, i, hi, e2⟩ := coverOf_mem q
        have hb : s.a + i = b := congrArg Prod.fst e2
        cases hw : s.win with
        | none => rw [hw] at e2; simp at e2
        | some w =>
          obtain ⟨p1, p2, p3⟩ := (hm s hs i hi).2 w hw
          rw [hb] at p1 p2 p3
          refine absurd ?_ (none_at s hs i hi)
          rw [ga, p3 v c g, p1.rep_at hX, p2]

end

/-! ## The theorem -/

/-- What a kept path promises of the instructions `fs`, started on the accounts' memory `M` with
`start` units left of `limit`: they run to their ends and leave `M'`, or the last of them returns
the error `code` and nothing changes; `u` is what the transaction has then used of `limit`. -/
def Promise (sys : SysOf) (Ps : Array Prog) (fuel : Nat) (c : Cert) (M M' : Mem) (u : UInt64) : Prop :=
  runFrames sys Ps fuel 0 c.frames.toList M (Int64.ofInt c.start) = some (.done M' (c.limit - u.toNat)) ∨
    (runFrames sys Ps fuel 0 c.frames.toList M (Int64.ofInt c.start) = some (.failed (c.frames.size - 1) c.code (c.limit - u.toNat)) ∧ M' = M ∧ c.code ≠ 0)

/-- **A certified tape does what the programs do.** On every state of the accounts where its guards
hold, with every handler that keeps the system calls' contract, the instructions the certificate
lists run on the reference machine to the memory and the units the tape gives, or fail as recorded. -/
theorem certifyFissionTape_sound {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) {sys : SysOf} {M M' : Mem} {u : UInt64}
    (hS : ∀ P ∈ Ps, Honest P M (sys P)) (ht : evalTape Ps c.tape M = some (M', u)) {fuel : Nat} (hfuel : c.start ≤ fuel) :
    u.toNat ≤ c.limit ∧ Promise sys Ps fuel c M M' u := by
  unfold evalTape at ht
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨fin, hrun, he⟩ := ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  unfold certifyFissionTape certify? at hc
  cases hr : (certifyTM Ps c).run {} with
  | error e => rw [hr] at hc; cases hc
  | ok r =>
    obtain ⟨un, T⟩ := r
    rw [hr] at hc
    dsimp only at hc
    have hwf : T.wf = true := by
      cases h : T.wf with
      | true => rfl
      | false => rw [h] at hc; cases hc
    have okT := exists_world hwf Ps fin.vals M
    generalize hE : ({ Ps := Ps, T := fin.vals, M := M, V := nodeV Ps fin.vals M T, M1 := M } : World) = E at okT
    have eP : E.Ps = Ps := by rw [← hE]
    have eT : E.T = fin.vals := by rw [← hE]
    have eM : E.M = M := by rw [← hE]
    refine (?_ : Spec E (certifyTM Ps c) fun _ => _) {} un T hr okT
    clear hr hwf okT hc hE un T
    unfold certifyTM
    refine Spec.guard fun hform => ?_
    have hsz : fin.vals.size = c.tape.consts.size + c.tape.ops.size := by simpa using (trun_vals _ _ _ hrun).1
    have hlen : c.tape.ops.toList.length = c.tape.ops.size := by simp
    have hrefs : ∀ i, (hi : i < c.tape.ops.toList.length) → ∀ a ∈ c.tape.ops.toList[i].refs, a < c.tape.consts.size + i := fun i hi a ha => by
      have hi' : i < c.tape.ops.size := by simpa using hi
      refine refs_of hform hi' ?_
      rw [getElem!_pos c.tape.ops i hi']
      simpa using ha
    refine Spec.bind (canon_spec eP eM hform hrun eT c.tape.ops.toList 0 _ rfl (Nat.zero_le _) (by simp) fun k hk => ?_) fun vals hvals => ?_
    · have hk' : k < c.tape.consts.size := by simpa using hk
      rw [eT, (trun_vals _ _ _ hrun).2 k hk']
      simp [opnd, Array.getD_eq_getD_getElem?, hk', Atom.val]
    obtain ⟨vn, vc⟩ := hvals
    refine Spec.bind Spec.table fun tab ok => ?_
    obtain ⟨gheld, rheld⟩ := held hrun hform
    have facts : FactsOk E (factsOf tab vals c.tape.ops.toList {}) := factsOf_ok ok _ _ ⟨fun n b h => by simp at h, fun n b h => by simp at h⟩ fun a pol ha => by
      obtain ⟨g1, g2⟩ := gheld a pol ha
      rw [vc a (by omega), eT]
      exact g1
    dsimp only
    split
    · rename_i ws hws
      have hw : ∀ i, i < ws.toArray.size → WinOk E ws.toArray[i]! (deltaOf E ws.toArray[i]!) := fun i hi => by
        obtain ⟨h, -, hh⟩ := mapM_mem hws ws.toArray[i]! (by simpa using getElem!_mem' hi)
        refine winOf_ok ok (fun a b c hm => ?_) hh
        obtain ⟨g1, g2, g3, g4⟩ := rheld a b c hm
        rw [vc a (by omega), vc b (by omega), vc c (by omega), eT]
        exact g1
      refine Spec.bind (repsOf_spec facts (fun i hi => (hw i hi).d) _ _ (fun q hq => ?_) ⟨by simp, fun i hi => ?_⟩) fun reps hreps => ?_
      · obtain ⟨i, j⟩ := q
        have := mem_pairs.mp hq
        simp only [List.size_toArray]
        omega
      · have : (List.range ws.length).getD i 0 = i := by
          have : i < ws.length := by simpa using hi
          simp [List.getD_eq_getElem?_getD, this]
        rw [this]
        exact ⟨hi, rfl⟩
      have hw' : ∀ i, i < (withReps ws.toArray reps).size → WinOk E (withReps ws.toArray reps)[i]! (deltaOf E ws.toArray[i]!) := fun i hi => by
        rw [withReps_size] at hi
        rw [withReps_get hi]
        have := hw i hi
        exact ⟨this.d, this.disp, this.lt, this.low, this.high, this.zlo, this.zhi, this.slo, this.shi⟩
      refine Spec.bind (allApart_spec facts (δ := fun i => deltaOf E ws.toArray[i]!) hw' _ fun q hq => ?_) fun _ hap => ?_
      · obtain ⟨i, j⟩ := q
        have := mem_pairs.mp hq
        dsimp only
        omega
      have hW := winsOk hw hreps hap
      generalize hXd : ({ Ps := Ps, facts := factsOf tab vals c.tape.ops.toList {}, wins := withReps ws.toArray reps, calls := (callsOf c.tape vals).toArray } : XEnv) = X
      have hX : XOk E X fun i => deltaOf E ws.toArray[i]! := by rw [← hXd]; exact ⟨facts, hW⟩
      have hC : CallsOk E X := callsOk eP eM hform hrun eT vn vc (by rw [← hXd]) (by rw [← hXd])
      have hXP : X.Ps = Ps := by rw [← hXd]
      intro t a t' hcrun ok'
      revert hcrun ok'
      revert t a t'
      change Spec E _ _
      by_cases hsl : c.start < 2 ^ 40
      · refine Spec.bind (runAll_spec (c0 := c.start) (n := fuel) hX hC (by rw [eP, hXP]) (sys := sys) (by rw [hXP, eM]; exact hS) (by omega) (by omega) _ _) fun r hr => ?_
        obtain ⟨okb, τ⟩ := r
        obtain ⟨-, hr⟩ := hr
        dsimp only at hr ⊢
        refine Spec.bind Spec.table fun t1 ok1 => ?_
        split
        · rename_i un hun
          obtain ⟨u1, u2⟩ := units_spec _ _ _ _ hrun hrefs (fun a ha => by cases ha) hun
          refine Spec.guard fun hu => ?_
          have hu := unitsOk_sound ok1 hrun eT (fun g hg => ?_) hu
          · obtain ⟨b1, b2, b3, b4⟩ := hu
            have uval : (opnd vals un).val E = fin.units := by rw [vc un (by omega), eT, u1]
            rw [uval] at b4
            have hstart : (Int64.ofInt c.start).toInt = c.start := by
              rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
              split <;> omega
            have hends := hr (by omega) 0 M (Int64.ofInt c.start) ⟨fun a c h => by simp at h, fun a v c h => by simp at h, fun a => .inl (by rw [eM])⟩ (by
              rw [hstart]; simp [charge])
            have hcu : (c.start : Int) - charge E τ = c.limit - fin.units.toNat := by omega
            refine Spec.bind (Spec.except fun ss hss => hss) fun ss hss => ?_
            obtain ⟨st1, st2⟩ := stores_spec hX.wins (fun k hk => by rw [vc k hk, eT]) _ _ _ hrun (by simp; omega) hrefs hss
            simp only [List.append_nil] at st1
            unfold finish Promise
            rcases hends with ⟨d1, Mf, d2, d3⟩ | ⟨d1, d2, d3, d4⟩
            · dsimp only at d1 d2 d3
              rw [if_pos d1]
              refine Spec.bind (storesMatch_spec hX d3 ss st2) fun _ hm => Spec.ensure fun hall => ⟨by omega, .inl ?_⟩
              rw [st1, stores_eq hX eM d3 hm hall, ← hcu, ← hXP]
              exact d2
            · dsimp only at d1 d2 d4
              rw [if_neg (by rw [d1]; decide)]
              refine Spec.ensure fun hemp => ⟨by omega, .inr ⟨?_, ?_, d4⟩⟩
              · rw [← hcu, ← hXP, d2]
                simp
              · rw [st1, List.isEmpty_iff.mp hemp]
                rfl
          · unfold trueGuards at hg
            rw [List.mem_filterMap] at hg
            obtain ⟨o, ho, hg⟩ := hg
            split at hg
            · rename_i a
              cases hg
              obtain ⟨g1, g2⟩ := gheld a true ho
              rw [vc a (by omega), eT]
              simpa using g1
            · cases hg
        · exact Spec.fail
      · -- a limit this large is refused
        refine Spec.bind Spec.trivial fun r _ => ?_
        obtain ⟨okb, τ⟩ := r
        refine Spec.bind Spec.table fun t1 ok1 => ?_
        dsimp only
        split
        · refine Spec.guard fun hu => ?_
          exfalso
          unfold unitsOk at hu
          split at hu
          · cases hu
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            omega
        · exact Spec.fail
    · exact Spec.fail

/-- **What a 1 of `trjitt_certify_fission_tape` means**: the words are a certificate whose tape does
what the programs in the ELF files do. -/
theorem certifyWords_sound {elfs : Array ByteArray} {w : ByteArray} (h : certifyWords elfs w = 1) :
    ∃ Ps c, elfs.mapM progOf = .ok Ps ∧ parse w = .ok c ∧
      ∀ (sys : SysOf) (M M' : Mem) (u : UInt64), (∀ P ∈ Ps, Honest P M (sys P)) → evalTape Ps c.tape M = some (M', u) →
        ∀ fuel, c.start ≤ fuel → u.toNat ≤ c.limit ∧ Promise sys Ps fuel c M M' u := by
  unfold certifyWords at h
  split at h
  · rename_i Ps c h1 h2
    split at h
    · rename_i hc
      exact ⟨Ps, c, h1, h2, fun sys M M' u hS ht fuel hf => certifyFissionTape_sound hc hS ht hf⟩
    · cases h
  · cases h

end Trjitt.Decompile.FissionCert
