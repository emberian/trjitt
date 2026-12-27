-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCalleeMem

/-!
# One instruction of a callee and of its copy

`Runs` ties an abstract state to the re-run and to the machine that runs the copy. `astep_sound`: from related states the machine
errs, or both go on to states that one of the abstract successors describes, or both return.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- The frames, innermost first: what each saved is known alike, and the copy returns to where the notes say. `F0` lies below. -/
def FramesAre (X : Site) (F0 : List CallFrame) : List AFrame → List CallFrame → List CallFrame → Prop
  | [], [], t => t = F0
  | f :: fs, x :: xs, y :: ys => (x.returnPc = f.ret ∧ y.returnPc = f.cret ∧ x.savedR10 = f.fp ∧ y.savedR10 = X.cfp fs.length ∧
      f.r6.Is x.savedR6 y.savedR6 ∧ f.r7.Is x.savedR7 y.savedR7 ∧ f.r8.Is x.savedR8 y.savedR8 ∧ f.r9.Is x.savedR9 y.savedR9) ∧ FramesAre X F0 fs xs ys
  | _, _, _ => False

/-- Simulation invariant at replay index `k` relative to the copy's entry
state `s0`. The counter accounts for `a.due` and the return instruction.
Reaching these states by execution is a separate obligation. -/
structure Runs (X : Site) (iv : Array UInt64) (s0 : VmState) (a : ASt) (k : Nat) (r : RSt) (s : VmState) : Prop where
  sane   : Sane s
  asz    : a.regs.size = 10
  pc     : r.pc = a.pc
  cpc    : s.pc = a.cpc
  rsz    : r.regs.size = 11
  regs   : ∀ d : Reg, d.toNat < 10 → (a.av d).Is (r.reg d) (s.getReg d)
  fp     : r.reg 10 = a.fp
  cfp    : s.getReg 10 = X.cfp a.frames.length
  depth  : r.frames.size = a.frames.length
  frames : FramesAre X s0.frames.toList.reverse a.frames r.frames.toList.reverse s.frames.toList.reverse
  mems   : Mems X iv (stk s0) a.own a.outs r (stk s)
  /-- The counter is one ahead: the instruction that returns is in it from the start. -/
  cnt    : a.due ≤ k ∧ readM (stk s) (rel X.cnt) .b8 = (k + 1 - a.due).toUInt64
  room   : (k : Int) + s.cu.toInt < 2 ^ 63
  rest   : { s.mem with stack := s0.mem.stack } = s0.mem

theorem Mems.same {X : Site} {iv : Array UInt64} {S0 S : Mem} {own : List (Nat × MemWidth × AV)} {outs : List Nat} {r r' : RSt} (h : Mems X iv S0 own outs r S)
    (h1 : r'.own = r.own) (h2 : r'.out = r.out) : Mems X iv S0 own outs r' S :=
  ⟨h.high, h.apart, by rw [h1]; exact h.own, by rw [h2]; exact h.size, by rw [h2]; exact h.outv, by rw [h2]; exact h.outs, by rw [h2]; exact h.ins, h.low⟩

section
variable {X : Site} {iv : Array UInt64} {s0 s : VmState} {a : ASt} {k : Nat} {r : RSt}

theorem alu64_ver {v : Version} (h : v ≠ .v2) (op : AluOp) (i : Bool) (x y : UInt64) : evalAlu64 v op i x y = evalAlu64 .v0 op i x y := by
  cases v <;> first | rfl | exact absurd rfl h
theorem alu32_ver {v : Version} (h : v ≠ .v2) (op : AluOp) (i : Bool) (x y : UInt64) : evalAlu32 v op i x y = evalAlu32 .v0 op i x y := by
  cases v <;> first | rfl | exact absurd rfl h

theorem reg_set {r : RSt} (h : r.regs.size = 11) {d q : Reg} (hd : d.toNat < 11) (v : UInt64) : (r.set d v).reg q = if q = d then v else r.reg q := by
  unfold RSt.reg RSt.set
  split
  · rename_i e; subst e; exact getElem_bang_set_bang_self _ _ _ (by omega)
  · rename_i e
    exact getElem_bang_set_bang_ne _ _ _ _ fun h => e (UInt8.toNat_inj.mp h.symm)

theorem av_set (h : a.regs.size = 10) {d q : Reg} (hd : d.toNat < 10) (v : AV) : (a.set d v).av q = if q = d then v else a.av q := by
  unfold ASt.av ASt.set
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : q = d
  · subst e; simp [h, hd]
  · rw [ite_eq_right (fun h => e (UInt8.toNat_inj.mp h.symm)), ite_eq_right e]

theorem cu_dec {s : VmState} (h : ¬ s.cu ≤ 0) : (s.cu - 1).toInt = s.cu.toInt - 1 := by
  have h0 : 0 < s.cu.toInt := by
    have := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp h)
    simpa using this
  have h1 := s.cu.toInt_lt
  rw [Int64.toInt_sub]
  have : (1 : Int64).toInt = 1 := by decide
  rw [this]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem room_more {s : VmState} {k : Nat} (h : (k : Int) + s.cu.toInt < 2 ^ 63) (hc : ¬ s.cu ≤ 0) {c : Int64} (e : c = s.cu - 1) : ((k + 1 : Nat) : Int) + c.toInt < 2 ^ 63 := by
  rw [e, cu_dec hc]; omega

/-- What the counter says after one more instruction. -/
theorem due_more (h : a.due ≤ k) : a.due + 1 ≤ k + 1 ∧ k + 1 + 1 - (a.due + 1) = k + 1 - a.due := by omega

theorem cnt_more {d k : Nat} {x : UInt64} (h : d ≤ k ∧ x = (k + 1 - d).toUInt64) : d + 1 ≤ k + 1 ∧ x = (k + 1 + 1 - (d + 1)).toUInt64 := by
  rw [show k + 1 + 1 - (d + 1) = k + 1 - d by omega]; exact ⟨by omega, h.2⟩

/-- A register written in both. -/
theorem Runs.put (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) {d : Reg} (hd : d.toNat < 10) {v : AV} {x y : UInt64} (hv : v.Is x y) {n m : Nat} :
    Runs X iv s0 ((a.set d v).to (a.pc + n) (a.cpc + m)) (k + 1) ((r.set d x).go (r.pc + n)) (wrote s d y (s.pc + m)) where
  sane := wrote_sane h.sane
  asz := by simp [ASt.to, ASt.set, h.asz]
  pc := by show r.pc + n = a.pc + n; rw [h.pc]
  cpc := by show s.pc + m = a.cpc + m; rw [h.cpc]
  rsz := by show (r.regs.set! _ _).size = 11; rw [array_set_bang_size]; exact h.rsz
  regs := fun q hq => by
    show ((a.set d v).av q).Is ((r.set d x).reg q) _
    rw [av_set h.asz hd, reg_set h.rsz (by omega)]
    by_cases e : q = d
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, wrote_self h.sane (by omega)]; exact hv
    · rw [ite_eq_right e, ite_eq_right e, wrote_ne e]; exact h.regs q hq
  fp := by
    show (r.set d x).reg 10 = _
    rw [reg_set h.rsz (by omega), ite_eq_right (fun e => by rw [← e] at hd; exact absurd hd (by decide))]; exact h.fp
  cfp := by rw [wrote_ne (fun e => by rw [← e] at hd; exact absurd hd (by decide))]; exact h.cfp
  depth := h.depth
  frames := h.frames
  mems := h.mems.same rfl rfl
  cnt := cnt_more h.cnt
  room := room_more h.room hc rfl
  rest := h.rest

theorem Runs.jump (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) (p q : Nat) : Runs X iv s0 (a.to p q) (k + 1) (r.go p) (jumped s q) where
  sane := jumped_sane h.sane
  asz := h.asz
  pc := rfl
  cpc := rfl
  rsz := h.rsz
  regs := h.regs
  fp := h.fp
  cfp := h.cfp
  depth := h.depth
  frames := h.frames
  mems := h.mems.same rfl rfl
  cnt := cnt_more h.cnt
  room := room_more h.room hc rfl
  rest := h.rest

/-- The addresses that both compute are the ones the notes say. -/
theorem addr_sound (h : Runs X iv s0 a k r s) {d : Reg} {off : Int16} {va : UInt64} (ha : a.addr d off = some va) : r.reg d + offU off = va := by
  unfold ASt.addr at ha
  split at ha
  · rename_i e; subst e; cases ha; rw [h.fp]
  · split at ha
    · rename_i hd
      split at ha
      · rename_i x hx; cases ha
        have := h.regs d hd
        rw [hx] at this
        rw [this.1]
      · cases ha
    · cases ha

theorem caddr_sound (h : Runs X iv s0 a k r s) {d : Reg} {off : Int16} {va : UInt64} (ha : X.addr a d off = some va) : s.getReg d + offU off = va := by
  unfold Site.addr at ha
  split at ha
  · rename_i e; subst e; cases ha; rw [h.cfp]
  · split at ha
    · rename_i hd
      split at ha
      · rename_i x hx; cases ha
        have := h.regs d hd
        rw [hx] at this
        rw [this.2]
      · cases ha
    · cases ha

theorem cnt_apart (hX : Placed X) {S : Mem} {o : Nat} {w : MemWidth} {v : UInt64} (h : o + w.bytes.toNat ≤ rel X.cnt ∨ rel X.cnt + 8 ≤ o) :
    readM (writeM S o w v) (rel X.cnt) .b8 = readM S (rel X.cnt) .b8 :=
  readM_off (by
    have : MemWidth.b8.bytes.toNat = 8 := by decide
    rw [this]; omega)

/-- A store in both. -/
theorem Runs.store (hX : Placed X) (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) {b : ASt} {r' : RSt} {o : Nat} {w : MemWidth} {y : UInt64}
    (hlow : o + w.bytes.toNat ≤ rel X.cnt ∨ rel X.cnt + 8 ≤ o)
    (hf : o + w.bytes.toNat ≤ stackLen) (hm : Mems X iv (stk s0) b.own b.outs r' (writeM (stk s) o w y)) (hb : b = { a with own := b.own, outs := b.outs })
    (hr : r' = { r with own := r'.own, out := r'.out }) :
    Runs X iv s0 (b.to (a.pc + 1) (a.cpc + 1)) (k + 1) (r'.go (r.pc + 1)) (stored s o w y (s.pc + 1)) := by
  have hav : ∀ q, (b.to (a.pc + 1) (a.cpc + 1)).av q = a.av q := fun q => by rw [hb]; rfl
  have hreg : ∀ q, (r'.go (r.pc + 1)).reg q = r.reg q := fun q => by rw [hr]; rfl
  have hfr : (b.to (a.pc + 1) (a.cpc + 1)).frames = a.frames := by rw [hb]; rfl
  have hrf : (r'.go (r.pc + 1)).frames = r.frames := by rw [hr]; rfl
  exact {
    sane := stored_sane h.sane
    asz := by rw [hb]; exact h.asz
    pc := by show r.pc + 1 = a.pc + 1; rw [h.pc]
    cpc := by show s.pc + 1 = a.cpc + 1; rw [h.cpc]
    rsz := by rw [hr]; exact h.rsz
    regs := fun q hq => by rw [hav, hreg]; exact h.regs q hq
    fp := by rw [hreg, h.fp, hb]; rfl
    cfp := by rw [hfr]; exact h.cfp
    depth := by rw [hfr, hrf]; exact h.depth
    frames := by rw [hfr, hrf]; exact h.frames
    mems := by
      rw [stored_stk h.sane hf]
      exact hm.same rfl rfl
    cnt := by
      have e : (b.to (a.pc + 1) (a.cpc + 1)).due = a.due + 1 := by rw [hb]; rfl
      rw [e, stored_stk h.sane hf, cnt_apart hX hlow, (due_more h.cnt.1).2]
      exact ⟨(due_more h.cnt.1).1, h.cnt.2⟩
    room := room_more h.room hc rfl
    rest := h.rest }

theorem op_sound {f : UInt64 → UInt64 → Option UInt64} {a b v : AV} {x x' y y' z : UInt64} (ha : a.Is x x') (hb : b.Is y y') (h : AV.op f a b = some v)
    (hz : f x' y' = some z) : f x y = some z ∧ v.Is z z := by
  cases a <;> cases b <;> simp only [AV.op, reduceCtorEq, Option.some.injEq, AV.Is] at h ha hb <;>
    first
    | (subst h; rw [ha, hb]; exact ⟨hz, rfl⟩)
    | (subst h; rw [ha.1, ← ha.2, hb]; exact ⟨hz, rfl⟩)
    | (subst h; rw [ha, hb.1, ← hb.2]; exact ⟨hz, rfl⟩)
    | (rw [ha.2, hb.2] at hz; rw [ha.1, hb.1, hz]; rw [hz] at h; cases h; exact ⟨rfl, rfl, rfl⟩)

/-- What the machine loads from where a program has its data is that data. -/
def DataAt (P : Prog) (cfg : AgaveConfig) (m : GuestMem) : Prop := ∀ w va v v', roWord P va w = some v → m.loadWithCfg cfg w va = some v' → v' = v

theorem roWord_low {P : Prog} {va : UInt64} {w : MemWidth} {v : UInt64} (h : roWord P va w = some v) : va < 0x200000000 := by
  unfold roWord at h
  dsimp only at h
  generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = B at h
  split at h
  · rename_i hc; exact hc.1
  · cases h

theorem Runs.data (h : Runs X iv s0 a k r s) (hb : s0.mem.stack.vaddr = 0x200000000) (hg : X.Q.cfg.enableStackFrameGaps = false) (hd : DataAt X.P X.Q.cfg s0.mem) {w : MemWidth} {va v v' : UInt64}
    (h1 : roWord X.P va w = some v) (h2 : s.mem.loadWithCfg X.Q.cfg w va = some v') : v' = v := by
  have lo := roWord_low h1
  rw [load_beside hg (low_misses h.sane.base lo) (low_misses hb lo), h.rest] at h2
  exact hd w va v v' h1 h2

/-- What both do next. -/
def Next (X : Site) (iv : Array UInt64) (s0 : VmState) (k : Nat) (r : RSt) (s : VmState) (l : List ASt) (s' : VmState) : Prop :=
  (∃ b ∈ l, ∃ r', rstep X.P X.c iv r = some (.inl r') ∧ Runs X iv s0 b (k + 1) r' s') ∨
    (rstep X.P X.c iv r = some (.inr r) ∧ s' = returned s s.frames.back! ∧ s.frames = s0.frames ∧
      readM (stk s) (rel X.cnt) .b8 = (k + 1).toUInt64 ∧ (∀ i, i < X.c.outs.size → (r.out.getD i none).isSome = true))

theorem known_sound {f : UInt64 → UInt64 → Bool} {a b : AV} {x x' y y' : UInt64} (ha : a.Is x x') (hb : b.Is y y') {o : Option Bool} (h : known2 f a b = some o) :
    f x y = f x' y' ∧ ∀ c, o = some c → f x' y' = c := by
  cases a <;> cases b <;> simp only [known2, reduceCtorEq, Option.some.injEq, AV.Is] at h ha hb <;> subst h <;>
    first
    | (rw [ha, hb]; exact ⟨rfl, fun _ e => by cases e⟩)
    | (rw [ha.1, ha.2, hb]; exact ⟨rfl, fun _ e => by cases e⟩)
    | (rw [ha, hb.1, hb.2]; exact ⟨rfl, fun _ e => by cases e⟩)
    | (rw [ha.1, ha.2, hb.1, hb.2]; exact ⟨rfl, fun _ e => by cases e; rfl⟩)

/-- The machine is at a place where no run ends well. -/
def Lost (X : Site) (s' : VmState) : Prop := isTrap X.Q s'.pc = true ∧ Sane s'

theorem branch_sound (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) {b : Option Bool} {cut : Bool} {off off' : Int16} {l : List ASt} (hb : branch X.Q a b cut off off' = some l)
    {t : Bool} (ht : ∀ c, b = some c → t = c) (hr : (cut = true ∧ t = true) ∨ rstep X.P X.c iv r = some (.inl (r.go (if t then jumpTargetPc r.pc off else r.pc + 1)))) :
    Next X iv s0 k r s l (jumped s (if t then jumpTargetPc s.pc off' else s.pc + 1)) ∨ Lost X (jumped s (if t then jumpTargetPc s.pc off' else s.pc + 1)) := by
  have fall : t = false → a.to (a.pc + 1) (a.cpc + 1) ∈ (if b = some true then ([] : List ASt) else [a.to (a.pc + 1) (a.cpc + 1)]) := fun e => by
    rw [ite_eq_right (fun hb => by have := ht _ hb; rw [e] at this; cases this)]; simp
  unfold branch at hb
  dsimp only at hb
  generalize (if b = some true then ([] : List ASt) else [a.to (a.pc + 1) (a.cpc + 1)]) = F at hb fall
  split at hb
  · split at hb
    · rename_i htr
      cases hb
      cases t with
      | true => exact .inr ⟨by show isTrap X.Q (jumpTargetPc s.pc off') = true; rw [h.cpc]; exact htr, jumped_sane h.sane⟩
      | false =>
        rcases hr with ⟨-, hr⟩ | hr
        · cases hr
        · exact .inl (.inl ⟨_, fall rfl, _, hr, by have := h.jump hc (a.pc + 1) (a.cpc + 1); simp only [Bool.false_eq_true, ite_false, h.pc, h.cpc]; exact this⟩)
    · cases hb
  · rename_i hcut
    cases hb
    have hr := hr.resolve_left fun e => hcut e.1
    refine .inl (.inl ?_)
    cases t with
    | true =>
      have hne : b ≠ some false := fun e => by have := ht _ e; cases this
      rw [ite_eq_right hne]
      exact ⟨_, List.mem_cons_self, _, hr, by have := h.jump hc (jumpTargetPc a.pc off) (jumpTargetPc a.cpc off'); simp only [ite_true, h.pc, h.cpc]; exact this⟩
    | false =>
      refine ⟨_, ?_, _, hr, by have := h.jump hc (a.pc + 1) (a.cpc + 1); simp only [Bool.false_eq_true, ite_false, h.pc, h.cpc]; exact this⟩
      split
      · exact fall rfl
      · exact List.mem_cons_of_mem _ (fall rfl)

theorem r_step (h : Runs X iv s0 a k r s) {i : Insn} (hi : X.P.p.insns[a.pc]! = some i) (hn : a.pc < X.P.p.numSlots) : rstep X.P X.c iv r = rexec X.P X.c iv r i := by
  unfold rstep
  rw [ite_eq_right (by rw [h.pc]; omega), h.pc, hi]


theorem stored_low (hX : Placed X) {b : ASt} {va : UInt64} {w : MemWidth} {v : AV} (h : astore X a va w v = some b) {o : Nat} (ho : va.toNat = stackAt + o) :
    o + w.bytes.toNat ≤ rel X.cnt ∨ rel X.cnt + 8 ≤ o := by
  have p2 := hX.low; have p3 := hX.cnt
  unfold astore at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · rename_i hscr
      unfold Site.scratchApart at hscr
      rw [decide_eq_true_eq] at hscr
      unfold rel; omega
    · cases h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, -⟩ := h
    obtain ⟨g1, g2⟩ := cellIdx_some hi
    have hscr := hX.apart _ (mem_outs g1)
    rw [g2] at hscr
    unfold Site.scratchApart at hscr
    rw [decide_eq_true_eq] at hscr
    dsimp only at hscr
    unfold rel; omega

/-- A call in both. -/
theorem Runs.call (hX : Placed X) (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) (t t' : Nat) :
    Runs X iv s0 { a.to t t' with
        fp := a.fp + callFrameBump X.P.p.version X.P.p.cfg
        frames := { r6 := a.av 6, r7 := a.av 7, r8 := a.av 8, r9 := a.av 9, fp := a.fp, ret := a.pc + 1, cret := a.cpc + 1 } :: a.frames } (k + 1)
      { r with regs := r.regs.set! 10 (r.reg 10 + callFrameBump X.P.p.version X.P.p.cfg), frames := r.frames.push ⟨r.reg 6, r.reg 7, r.reg 8, r.reg 9, r.reg 10, r.pc + 1⟩, pc := t }
      (called s (callFrameBump X.Q.version X.Q.cfg) t') where
  sane := called_sane h.sane
  asz := h.asz
  pc := rfl
  cpc := rfl
  rsz := by show (r.regs.set! _ _).size = 11; rw [array_set_bang_size]; exact h.rsz
  regs := fun q hq => by
    have ne : q ≠ 10 := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have e1 := reg_set h.rsz (d := 10) (q := q) (by decide) (r.reg 10 + callFrameBump X.P.p.version X.P.p.cfg)
    rw [ite_eq_right ne] at e1
    have e2 : (called s (callFrameBump X.Q.version X.Q.cfg) t').getReg q = s.getReg q := vmState_getReg_setReg_ne _ _ _ _ ne
    show (a.av q).Is ((r.set 10 _).reg q) _
    rw [e1, e2]; exact h.regs q hq
  fp := by
    show (r.set 10 _).reg 10 = _
    rw [reg_set h.rsz (by decide), ite_eq_left rfl, h.fp]
  cfp := by
    have : (called s (callFrameBump X.Q.version X.Q.cfg) t').getReg 10 = s.getReg 10 + callFrameBump X.Q.version X.Q.cfg :=
      vmState_getReg_setReg_self _ _ _ (by have := h.sane.regs; unfold RegsWf at this; exact this)
    rw [this, h.cfp]
    have : callFrameBump X.Q.version X.Q.cfg = 4096 := by unfold callFrameBump; rw [hX.qver, hX.gap, hX.fsz]; decide
    rw [this]
    unfold Site.cfp
    apply UInt64.toNat.inj
    simp only [List.length_cons, UInt64.toNat_add]
    have : (4096 : UInt64).toNat = 4096 := by decide
    simp only [this, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  depth := by simp [h.depth]
  frames := by
    show FramesAre X _ _ (r.frames.push _).toList.reverse (s.frames.push _).toList.reverse
    rw [Array.toList_push, Array.toList_push, List.reverse_append, List.reverse_append]
    exact ⟨⟨by show r.pc + 1 = a.pc + 1; rw [h.pc], by show s.pc + 1 = a.cpc + 1; rw [h.cpc], h.fp, h.cfp, h.regs 6 (by decide), h.regs 7 (by decide), h.regs 8 (by decide), h.regs 9 (by decide)⟩, h.frames⟩
  mems := h.mems.same rfl rfl
  cnt := cnt_more h.cnt
  room := room_more h.room hc rfl
  rest := h.rest

theorem back_rev {α : Type} [Inhabited α] {a : Array α} {x : α} {l : List α} (h : a.toList.reverse = x :: l) : 0 < a.size ∧ a.back! = x ∧ a.pop.toList.reverse = l := by
  have h1 : a.toList = l.reverse ++ [x] := by rw [← List.reverse_reverse a.toList, h]; simp
  have h2 : a = (l.reverse ++ [x]).toArray := by rw [← h1]
  subst h2
  refine ⟨by simp, by simp [Array.back!], by simp⟩

theorem set_size {r : RSt} (d : Reg) (v : UInt64) (h : r.regs.size = 11) : (r.set d v).regs.size = 11 := by show (r.regs.set! _ _).size = 11; rw [array_set_bang_size]; exact h
theorem setReg_size {t : VmState} (d : Reg) (v : UInt64) (h : 11 ≤ t.regs.size) : 11 ≤ (t.setReg d v).regs.size := by show 11 ≤ (t.regs.set! _ _).size; rw [array_set_bang_size]; exact h
theorem av_size {a : ASt} (d : Reg) (v : AV) (h : a.regs.size = 10) : (a.set d v).regs.size = 10 := by simp [ASt.set, h]
theorem setReg_get {t : VmState} (h : 11 ≤ t.regs.size) {d q : Reg} (hd : d.toNat < 11) (v : UInt64) : (t.setReg d v).getReg q = if q = d then v else t.getReg q := by
  split
  · rename_i e; subst e; exact vmState_getReg_setReg_self _ _ _ (by omega)
  · rename_i e; exact vmState_getReg_setReg_ne _ _ _ _ e

theorem getReg_same {s t : VmState} (h : s.regs = t.regs) (q : Reg) : s.getReg q = t.getReg q := by unfold VmState.getReg; rw [h]
theorem reg_same {r t : RSt} (h : r.regs = t.regs) (q : Reg) : r.reg q = t.reg q := by unfold RSt.reg; rw [h]

/-- What a frame gives back. -/
def pick {α : Type} (q : Reg) (a b c d e f : α) : α := if q = 10 then a else if q = 9 then b else if q = 8 then c else if q = 7 then d else if q = 6 then e else f

theorem ret_reg {r : RSt} (h : r.regs.size = 11) (x : CallFrame) {F : Array CallFrame} {p : Nat} {q : Reg} (_hq : q.toNat < 11) :
    RSt.reg { r with regs := retRegs r.regs x.savedR6 x.savedR7 x.savedR8 x.savedR9 x.savedR10, frames := F, pc := p } q =
      pick q x.savedR10 x.savedR9 x.savedR8 x.savedR7 x.savedR6 (r.reg q) := by
  have h1 := set_size 6 x.savedR6 h
  have h2 := set_size 7 x.savedR7 h1
  have h3 := set_size 8 x.savedR8 h2
  have h4 := set_size 9 x.savedR9 h3
  refine (reg_same (t := (((r.set 6 x.savedR6).set 7 x.savedR7).set 8 x.savedR8).set 9 x.savedR9 |>.set 10 x.savedR10) rfl q).trans ?_
  rw [reg_set h4 (by decide), reg_set h3 (by decide), reg_set h2 (by decide), reg_set h1 (by decide), reg_set h (by decide)]; rfl

theorem returned_reg {s : VmState} (h : Sane s) (y : CallFrame) {q : Reg} : (returned s y).getReg q = pick q y.savedR10 y.savedR9 y.savedR8 y.savedR7 y.savedR6 (s.getReg q) := by
  have h0 : 11 ≤ s.regs.size := h.regs
  have h1 := setReg_size 6 y.savedR6 h0
  have h2 := setReg_size 7 y.savedR7 h1
  have h3 := setReg_size 8 y.savedR8 h2
  have h4 := setReg_size 9 y.savedR9 h3
  refine (getReg_same (t := (((s.setReg 6 y.savedR6).setReg 7 y.savedR7).setReg 8 y.savedR8).setReg 9 y.savedR9 |>.setReg 10 y.savedR10) rfl q).trans ?_
  rw [setReg_get h4 (by decide), setReg_get h3 (by decide), setReg_get h2 (by decide), setReg_get h1 (by decide), setReg_get h0 (by decide)]; rfl

theorem ret_av {a : ASt} (h : a.regs.size = 10) (f : AFrame) {q : Reg} :
    ((((a.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).av q = if q = 9 then f.r9 else if q = 8 then f.r8 else if q = 7 then f.r7 else if q = 6 then f.r6 else a.av q := by
  have h1 := av_size 6 f.r6 h
  have h2 := av_size 7 f.r7 h1
  have h3 := av_size 8 f.r8 h2
  rw [av_set h3 (by decide), av_set h2 (by decide), av_set h1 (by decide), av_set h (by decide)]

/-- A return in both, inside of the callee. -/
theorem Runs.ret (h : Runs X iv s0 a k r s) (hc : ¬ s.cu ≤ 0) {f : AFrame} {fs : List AFrame} (hf : a.frames = f :: fs) :
    0 < s.frames.size ∧ rexec X.P X.c iv r .exit = some (.inl { r with
        regs := retRegs r.regs r.frames.back!.savedR6 r.frames.back!.savedR7 r.frames.back!.savedR8 r.frames.back!.savedR9 r.frames.back!.savedR10
        frames := r.frames.pop, pc := r.frames.back!.returnPc }) ∧
      Runs X iv s0 { (((a.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9 with pc := f.ret, cpc := f.cret, fp := f.fp, frames := fs, due := a.due + 1 } (k + 1)
        { r with
          regs := retRegs r.regs r.frames.back!.savedR6 r.frames.back!.savedR7 r.frames.back!.savedR8 r.frames.back!.savedR9 r.frames.back!.savedR10
          frames := r.frames.pop, pc := r.frames.back!.returnPc } (returned s s.frames.back!) := by
  have hF := h.frames
  rw [hf] at hF
  cases hx : r.frames.toList.reverse with
  | nil => rw [hx] at hF; exact hF.elim
  | cons x xs =>
  cases hy : s.frames.toList.reverse with
  | nil => rw [hx, hy] at hF; exact hF.elim
  | cons y ys =>
  rw [hx, hy] at hF
  obtain ⟨⟨e1, e2, e3, e4, e6, e7, e8, e9⟩, hF⟩ := hF
  obtain ⟨x1, x2, x3⟩ := back_rev hx
  obtain ⟨y1, y2, y3⟩ := back_rev hy
  refine ⟨y1, by simp only [rexec, gt_iff_lt]; rw [ite_eq_left x1], ?_⟩
  rw [x2, y2]
  have rr := fun q hq => ret_reg h.rsz x (p := x.returnPc) (F := r.frames.pop) (q := q) hq
  have sr := fun q => returned_reg h.sane y (q := q)
  have ar := fun q => ret_av h.asz f (q := q)
  exact {
    sane := returned_sane h.sane
    asz := by simp [ASt.set, h.asz]
    pc := e1
    cpc := e2
    rsz := by simp only [retRegs, array_set_bang_size]; exact h.rsz
    regs := fun q hq => by
      have ne : q ≠ 10 := fun e => by rw [e] at hq; exact absurd hq (by decide)
      show ((((a.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).av q |>.Is _ _
      rw [ar, rr q (by omega), sr]
      unfold pick
      rw [ite_eq_right ne, ite_eq_right ne]
      repeat' split
      · exact e9
      · exact e8
      · exact e7
      · exact e6
      · exact h.regs q hq
    fp := by rw [rr 10 (by decide)]; exact e3
    cfp := by rw [sr]; exact e4
    depth := by have := h.depth; rw [hf] at this; simp only [List.length_cons] at this; simp [this]
    frames := by show FramesAre X _ fs r.frames.pop.toList.reverse s.frames.pop.toList.reverse; rw [x3, y3]; exact hF
    mems := h.mems.same rfl rfl
    cnt := cnt_more h.cnt
    room := room_more h.room hc rfl
    rest := h.rest }

end
end Trjitt.Decompile.TapeCode
