import Trjitt.Decompile.FissionTapeParse
import Trjitt.ArenaSlabs

/-!
# An inner call

A program runs with the calls it makes: what the checker does for a call (`cpiX`) is what the machine's
handler does (`withCalls`), when the called program is followed as `runProgram` runs it.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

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
  org := h.org
  derives := by
    have e : Atom.val (E.at m) = Atom.val E := funext at_val
    unfold DerivesOk
    rw [e]
    exact h.derives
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

theorem spec_at {E : World} {m : Mem} {α : Type} {x : TM α} {P : α → Prop} (h : Spec E x P) : Spec (E.at m) x P :=
  fun t a t' e ok => h t a t' e fun i n hn => by have := ok i n hn; rw [at_node] at this; exact this

theorem at_good {E : World} {m : Mem} {ws : Array Win} {b : UInt8} {c : Cell} : c.Good (E.at m) ws b ↔ c.Good E ws b := by
  unfold Cell.Good; rw [at_is]

/-! ## Into a program, and out of it -/

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {τ : XSt} {c0 : Int} {Mc : Mem}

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

variable {E : World} {F : FEnv} {Mc : Mem} {c0 : Int} {τ : XSt}

theorem back_eq (hF : FOk F) {s : VmState} {M1 Mc' : Mem} (h : MemRel F (E.at M1) τ (bytesOf s.mem) Mc') : F.f.back M1 s.mem.input.data = Mc' := by
  funext a
  unfold Frame.back
  split
  · rename_i j hp
    exact h.input j a (pos_lay hF.frame hp)
  · rename_i hp
    exact (h.out a (pos_none hp)).symm

theorem lay_congr {f g : Frame} (h : g.spans = f.spans) (j : Nat) : g.lay j = f.lay j := by unfold Frame.lay; rw [h]
theorem back_congr {f g : Frame} (h : g.spans = f.spans) (M : Mem) (b : ByteArray) : g.back M b = f.back M b := by
  funext a; unfold Frame.back Frame.pos; rw [h]

/-- The checker's state as a program starts. -/
def startOf (f : Frame) (P : Prog) (pad : Std.HashMap Nat Cell) (τ : XSt) : XSt :=
  { τ with
    pc := P.p.entryPc, regs := f.regs.map (some ∘ .k), frames := #[], stack := {}, stk0 := f.stack, heap := {}, ret := some [], retPid := .empty, pad := pad }

/-- The machine starts in the frame `g`, which has the places of the checker's and may hold other bytes where no
account is. -/
theorem entry_sim (hF : FOk F) {g : Frame} (hs : g.spans = F.f.spans) (hb : g.base.size = F.f.base.size) (hr : g.regs = F.f.regs) (hst : g.stack = F.f.stack) (hhp : g.heap = F.f.heap)
    {pad : Std.HashMap Nat Cell} (hpad : ∀ j, j < F.f.base.size → F.f.lay j = none → ((pad[j]?).getD (.k (F.f.base.get! j))).Good E F.X.wins (g.base.get! j))
    (hA : AcctRel E F.X τ.fixed τ.moved Mc) {cu : Int64} (hcu : cu.toInt = c0 - charge E τ) :
    Sim F (E.at Mc) c0 (startOf F.f F.P pad τ) (g.entry F.P Mc cu) := by
  have hr11 : F.f.regs.size = 11 := hF.frame.2.2.1
  exact {
    pc := rfl
    nregs := by show g.regs.size = 11; rw [hr]; exact hr11
    nsym := by simp [startOf, hr11]
    regs := fun i hi a ha => by
      simp only [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_map] at ha
      rw [Array.getElem?_eq_getElem (by omega)] at ha
      simp only [Option.map_some, Function.comp, Option.getD_some, Option.some.injEq] at ha
      subst ha
      show g.regs[i]! = F.f.regs[i]
      rw [hr, getElem!_pos F.f.regs i (by omega)]
    nframes := rfl
    frames := fun i hi => by simp [startOf] at hi
    cu := by rw [at_charge]; exact hcu
    shape := ⟨rfl, by show (zeroByteArray g.stack).size = _; rw [zeroByteArray_size, hst], rfl, rfl, by show (zeroByteArray g.heap).size = _; rw [zeroByteArray_size, hhp], rfl, rfl,
      by show (g.image Mc).size = _; rw [← hb]; exact Array.size_ofFn, rfl, rfl, rfl, rfl⟩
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
        show Cell.Good (E.at Mc) F.X.wins ((g.image Mc).get! j) _
        rw [image_get (by rw [hb]; exact hj), lay_congr hs, hl]
        exact at_good.mpr (hpad j hj hl)
      input := fun j a hl => by
        show (g.image Mc).get! j = _
        rw [image_get (by rw [hb]; exact lay_lt hF.frame hl), lay_congr hs, hl]
      acct := at_acct.mpr hA
      out := fun a _ => rfl }⟩
    ret := fun cs hc => by cases hc; exact ⟨rfl, fun i hi => absurd hi (by simp), rfl⟩ }

theorem putCells_get : ∀ (cs : List Cell) (o : Nat) (m : Std.HashMap Nat Cell) (j : Nat),
    (putCells o cs m)[j]? = if h : o ≤ j ∧ j < o + cs.length then some (cs[j - o]'(by omega)) else m[j]? := by
  intro cs
  induction cs with
  | nil =>
    intro o m j
    split
    · rename_i h; exact absurd h.2 (by have := h.1; simp only [List.length_nil]; omega)
    · exact Eq.refl _
  | cons c cs ih =>
    intro o m j
    unfold putCells
    rw [ih]
    by_cases h1 : o + 1 ≤ j ∧ j < o + 1 + cs.length
    · rw [dif_pos h1, dif_pos (by simp only [List.length_cons]; omega)]
      congr 1
      have : j - o = (j - (o + 1)) + 1 := by omega
      simp only [this, List.getElem_cons_succ]
    · rw [dif_neg h1, Std.HashMap.getElem?_insert]
      by_cases e : o = j
      · subst e
        rw [dif_pos (by simp only [List.length_cons]; omega)]
        simp
      · rw [dif_neg (by simp only [List.length_cons]; omega)]
        simp [e]

/-- The data of a call, put into the input. -/
theorem data_pad {X : XEnv} {b : ByteArray} {o : Nat} {ds : List Cell} {d : ByteArray} (hl : d.size = ds.length) (hd : DataIs E X ds d.get!) (hfit : o + ds.length ≤ b.size) (j : Nat) :
    (((padAt o ds)[j]?).getD (.k (b.get! j))).Good E X.wins ((blitBytes b o d).get! j) := by
  unfold padAt blitBytes
  rw [putCells_get, Contract.blit_get! b o d 0 d.size (by omega) (by omega)]
  by_cases h : o ≤ j ∧ j < o + ds.length
  · rw [dif_pos h, if_pos (show Contract.span o d.size j from ⟨h.1, by omega⟩), Nat.zero_add]
    exact hd _ _
  · rw [dif_neg h, if_neg (show ¬ Contract.span o d.size j from fun g => h ⟨g.1, by have := g.2; omega⟩)]
    simp only [Std.HashMap.getElem?_empty, Option.getD_none]
    exact ⟨rfl, trivial⟩

/-! ## After a call -/

theorem le64_get (v : UInt64) (i : Nat) (hi : i < 8) : (put64 (zeroByteArray 8) 0 v).get! i = byteOf v i := by
  unfold put64
  rw [Sym.writeBytesLE_get!_in _ 0 i .b8 v (Nat.zero_le _) (by rw [Nat.zero_add]; exact hi) (by rw [zeroByteArray_size]; exact hi), Nat.sub_zero, selByte_eq _ _ hi]

/-- Eight bytes written where the checker's region says. -/
theorem write8 (hF : FOk F) {m : GuestMem} (h : Shaped F m) {p : UInt64} {r : Rgn} {o : Nat} (hreg : Sym.writeRegion F.cx p 8 = some (r, o)) (v : UInt64) :
    ∃ m', writeGuestSlice F.P.p.cfg m p (put64 (zeroByteArray 8) 0 v) = some m' ∧ Shaped F m' ∧
      ∀ r' j, bytesOf m' r' j = if r' = r ∧ o ≤ j ∧ j < o + 8 then byteOf v (j - o) else bytesOf m r' j := by
  let s : VmState := { regs := Array.replicate 11 0, pc := 0, cu := 0, frames := #[], mem := m }
  obtain ⟨hro, hloc, hwr, hfit⟩ := dst_facts (s := s) hF h (by simp [s]) hreg
  have hsz : (put64 (zeroByteArray 8) 0 v).size = 8 := by unfold put64; rw [writeBytesLE_size, zeroByteArray_size]
  have hfit : o + 8 ≤ Rgn.size F r := hfit
  have hin := rgn_fit h (by decide) hfit
  have hne := rgn_ne_ext hfit (by decide)
  have hset : m.setSlice r.dst (blitBytesSlice (r.dst.region m).data o (put64 (zeroByteArray 8) 0 v) 0 8) = setRgn m r (blitBytesSlice (rgnData m r) o (put64 (zeroByteArray 8) 0 v) 0 8) := by
    cases r with
    | stack => rfl
    | heap => rfl
    | input => rfl
    | rodata => exact absurd rfl hro
    | ext i => exact absurd rfl (hne i)
  refine ⟨_, ?_, h.set hne hro (d := blitBytesSlice (rgnData m r) o (put64 (zeroByteArray 8) 0 v) 0 8) (blitBytesSlice_size _ _ _ _ _), fun r' j => ?_⟩
  · unfold writeGuestSlice blitGuestSliceFrom
    rw [hsz]
    have hloc : locateWrite F.P.p.cfg m p 8 = some (r.dst, o) := hloc
    have hwr : (r.dst.region m).writable = true := hwr
    simp only [show (8 == 0) = false from rfl, show ¬ (8 ≥ UInt64.size) by decide, show UInt64.ofNat 8 = 8 from rfl, show ((8 : UInt64) == 0) = false from rfl, hloc, hwr, if_true, if_false, Bool.false_eq_true]
    rw [show (8 : UInt64).toNat = 8 from rfl, hset]
  · rw [bytesOf_set hne hro]
    by_cases e : r' = r
    · subst e
      rw [if_pos rfl, Contract.blit_get! _ _ _ _ _ (by rw [hsz]; decide) hin]
      by_cases g : o ≤ j ∧ j < o + 8
      · rw [if_pos (show Contract.span o 8 j from g), if_pos ⟨rfl, g⟩, Nat.zero_add, le64_get _ _ (by omega)]
      · rw [if_neg (show ¬ Contract.span o 8 j from g), if_neg (fun q => g q.2)]; rfl
    · rw [if_neg e, if_neg (fun q => e q.1)]

theorem giveBackX_spec (hX : XOk E F.X δ) (hF : FOk F) {τ0 : XSt} {M' : Mem} (hA : AcctRel E F.X τ0.fixed τ0.moved M') : ∀ (l : List (Nat × UInt64)) (τ : XSt) (m : GuestMem) (Mc : Mem),
    MemRel F E τ (bytesOf m) Mc → Shaped F m →
    Spec E (giveBackX F τ0 l τ) fun τ' => SameRest τ τ' ∧ ∃ m' Mc', l.foldlM (fun g (q : Nat × UInt64) => writeGuestSlice F.P.p.cfg g q.2 (put64 (zeroByteArray 8) 0 (lenOf M' q.1).toUInt64)) m = some m' ∧
      MemRel F E τ' (bytesOf m') Mc' ∧ Shaped F m' := by
  intro l
  induction l with
  | nil => intro τ m Mc h hs; exact Spec.pure ⟨same_refl _, m, Mc, rfl, h, hs⟩
  | cons q l ih =>
    intro τ m Mc h hs
    unfold giveBackX
    refine Spec.bind (knownLen_spec hX hA q.1) fun n hn => ?_
    split
    · rename_i r o hreg
      refine Spec.bind (Spec.except (P := fun τ1 => writeCells F (.flat r o) 0 ((List.range 8).map fun i => .k (byteOf n.toUInt64 i)) τ = .ok τ1) fun _ hc => hc) fun τ1 h1 => ?_
      obtain ⟨m1, e1, s1, b1⟩ := write8 hF hs hreg n.toUInt64
      obtain ⟨⟨Mc1, r1⟩, sr⟩ := write_mem hX hF (show PlaceAt F E 8 true r o (.flat r o) from ⟨rfl, rfl⟩) (by simp) (const_cells 8 fun i => byteOf n.toUInt64 i) h h1 (B' := bytesOf m1) b1
      refine (ih τ1 m1 Mc1 r1 s1).mono fun τ2 h2 => ?_
      obtain ⟨sr2, m', Mc', e2, r2, s2⟩ := h2
      refine ⟨⟨sr2.pc.trans sr.pc, sr2.regs.trans sr.regs, sr2.frames.trans sr.frames, sr2.stk0.trans sr.stk0, sr2.used.trans sr.used, sr2.hops.trans sr.hops, sr2.calls.trans sr.calls,
        sr2.ret.1.trans sr.ret.1, sr2.ret.2.trans sr.ret.2⟩, m', Mc', ?_, r2, s2⟩
      rw [List.foldlM_cons, ← hn, e1]
      exact e2
    · exact Spec.fail

/-! ## The handler -/

/-- What is asked of the system calls of a program that are not calls: the contracts, the clock that the
tape reads, the rent of the shape, derivation with SHA-256 and the curve. -/
structure BaseOk (T : FissionCert.Shape) (M : Mem) (P : Prog) (sys : SyscallHandler) : Prop where
  ok : ∃ sv, Sym.SysOkOn sysKeys P.p.cfg sv 1 {} sys ∧ sv.find SYSVAR_RENT_ID = some T.rentVar ∧
    ∃ b, sv.find SYSVAR_CLOCK_ID = some b ∧ b.size = 40 ∧ ∀ j, j < 40 → b.get! j = M (clockAt + j)
  set : SetOk P.p.cfg sys
  get : GetOk P.p.cfg sys
  sha : ShaOk P.p.cfg sys

theorem sysOkOn_congr {keys : List UInt32} {cfg : AgaveConfig} {sv : SysvarTable} {n : Nat} {cr : Crypto} {a b : SyscallHandler}
    (h : Sym.SysOkOn keys cfg sv n cr a) (e : ∀ k ∈ keys, b k = a k) : Sym.SysOkOn keys cfg sv n cr b where
  memcpy hk := by rw [e _ hk]; exact h.memcpy hk
  memmove hk := by rw [e _ hk]; exact h.memmove hk
  memset hk := by rw [e _ hk]; exact h.memset hk
  memcmp hk := by rw [e _ hk]; exact h.memcmp hk
  log hk := by rw [e _ hk]; exact h.log hk
  typed k id size m cost ht hk := by rw [e _ hk]; exact h.typed k id size m cost ht hk
  getSysvar hk := by rw [e _ hk]; exact h.getSysvar hk
  stackHeight hk := by rw [e _ hk]; exact h.stackHeight hk
  create hk := by rw [e _ hk]; exact h.create hk
  find hk := by rw [e _ hk]; exact h.find hk
  logPubkey hk := by rw [e _ hk]; exact h.logPubkey hk
  logData hk := by rw [e _ hk]; exact h.logData hk

theorem withCalls_other (T : FissionCert.Shape) (K : Mem) (L : Lay) (g : Frame) (cfg : AgaveConfig) (M0 : Mem) (n : Nat) (base : SyscallHandler) (run : Call → ByteArray → Mem → Int → Option Ended)
    (k : UInt32) (s : VmState) (h1 : ¬ (k = INVOKE_RUST ∨ k = INVOKE_C)) (h2 : k ≠ SYS_SOL_SET_RETURN_DATA) (h3 : k ≠ SYS_SOL_GET_STACK_HEIGHT) : withCalls T K L g cfg M0 n base run k s = base k s := by
  delta withCalls
  rewrite [if_neg h1, if_neg h2, if_neg h3]
  exact Eq.refl _

theorem withCalls_set (T : FissionCert.Shape) (K : Mem) (L : Lay) (g : Frame) (cfg : AgaveConfig) (M0 : Mem) (n : Nat) (base : SyscallHandler) (run : Call → ByteArray → Mem → Int → Option Ended)
    (s : VmState) : withCalls T K L g cfg M0 n base run SYS_SOL_SET_RETURN_DATA s =
      match base SYS_SOL_SET_RETURN_DATA s with | .cont s' => .cont { s' with returnProgramId := (T.acct L.pid).key.getD .empty } | o => o := by
  delta withCalls
  rewrite [if_neg (by decide), if_pos (Eq.refl _)]
  exact Eq.refl _

theorem withCalls_height (T : FissionCert.Shape) (K : Mem) (L : Lay) (g : Frame) (cfg : AgaveConfig) (M0 : Mem) (n : Nat) (base : SyscallHandler) (run : Call → ByteArray → Mem → Int → Option Ended)
    (s : VmState) (h : (100 : Int) ≤ s.cu.toInt) : withCalls T K L g cfg M0 n base run SYS_SOL_GET_STACK_HEIGHT s =
      .cont { s with regs := s.regs.set! 0 n.toUInt64, cu := Int64.ofInt (s.cu.toInt - 100) } := by
  delta withCalls
  rewrite [if_neg (by decide), if_neg (by decide), if_pos (Eq.refl _), if_neg (by omega)]
  exact Eq.refl _

/-- The model's `sol_get_stack_height` is the one of the runtime's own handler for that depth. -/
theorem withCalls_height_builtin (T : FissionCert.Shape) (K : Mem) (L : Lay) (g : Frame) (M0 : Mem) (base : SyscallHandler) (run : Call → ByteArray → Mem → Int → Option Ended) (c : SyscallCfg)
    (hal : c.checkAligned = true) (s : VmState) (hs : Contract.Clean s) (h : (100 : Int) ≤ s.cu.toInt) :
    ∃ t t', withCalls T K L g c.vm M0 c.stackHeight base run SYS_SOL_GET_STACK_HEIGHT s = .cont t ∧ solanaBuiltinSyscallHandler c SYS_SOL_GET_STACK_HEIGHT s = .cont t' ∧
      t.regs = t'.regs ∧ t.mem = t'.mem ∧ t.cu.toInt = t'.cu.toInt := by
  have hc := (Sym.sys_ok_builtin c hal).stackHeight (by decide) s hs h
  obtain ⟨t', e, h1, h2⟩ := hc
  refine ⟨_, t', withCalls_height T K L g c.vm M0 c.stackHeight base run s h, e, by rw [h1], by rw [h1], ?_⟩
  rw [h2]
  have := s.cu.toInt_lt
  show (Int64.ofInt (s.cu.toInt - 100)).toInt = _
  rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
  split <;> omega

theorem sysFor_of {base w : SyscallHandler} (hB : BaseOk F.X.T E.M F.P base) (keys : ∀ k ∈ sysKeys, w k = base k)
    (setEq : ∀ s, w SYS_SOL_SET_RETURN_DATA s = match base SYS_SOL_SET_RETURN_DATA s with | .cont s' => .cont { s' with returnProgramId := F.self } | o => o)
    (getEq : w SYS_SOL_GET_RETURN_DATA = base SYS_SOL_GET_RETURN_DATA) (shaEq : w SYS_SOL_SHA256 = base SYS_SOL_SHA256)
    (hgt : ∀ s : VmState, (100 : Int) ≤ s.cu.toInt → w SYS_SOL_GET_STACK_HEIGHT s = .cont { s with regs := s.regs.set! 0 F.height.toUInt64, cu := Int64.ofInt (s.cu.toInt - 100) }) : SysFor F E.M w := by
  obtain ⟨sv, hok, hr, hc⟩ := hB.ok
  exact {
    ok := ⟨sv, sysOkOn_congr hok keys, hc⟩
    rent := ⟨sv, sysOkOn_congr hok keys, hr, hc⟩
    set := fun t h1 h2 h3 b h4 => by
      obtain ⟨t', e1, e2, e3⟩ := hB.set t h1 h2 h3 b h4
      refine ⟨{ t' with returnProgramId := F.self }, by rw [setEq, e1], ?_, e3⟩
      rw [e2]
    self := fun t t' h => by
      rw [setEq] at h
      split at h
      · cases h; exact Eq.refl _
      · rename_i hne; exact absurd h (hne t')
    get := by
      unfold GetOk
      rw [getEq]
      exact hB.get
    sha := by
      unfold ShaOk
      rw [shaEq]
      exact hB.sha
    height := fun t h => by
      refine ⟨_, hgt t h, rfl, ?_⟩
      have := t.cu.toInt_lt
      show (Int64.ofInt (t.cu.toInt - 100)).toInt = _
      rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
      split <;> omega }

theorem sysKeys_plain : ∀ k ∈ sysKeys, k ≠ INVOKE_RUST ∧ k ≠ INVOKE_C ∧ k ≠ SYS_SOL_SET_RETURN_DATA ∧ k ≠ SYS_SOL_GET_STACK_HEIGHT := fun k hk => by
  have : (sysKeys.all fun k => k != INVOKE_RUST && k != INVOKE_C && k != SYS_SOL_SET_RETURN_DATA && k != SYS_SOL_GET_STACK_HEIGHT) = true := by decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp this k hk

theorem sysFor_withCalls {T : FissionCert.Shape} {K : Mem} {L : Lay} {g : Frame} {M0 : Mem} {n : Nat} {base : SyscallHandler} {run : Call → ByteArray → Mem → Int → Option Ended}
    (hB : BaseOk F.X.T E.M F.P base) (hself : F.self = (T.acct L.pid).key.getD .empty) (hn : F.height = n) : SysFor F E.M (withCalls T K L g F.P.p.cfg M0 n base run) := by
  have h1 := withCalls_other T K L g F.P.p.cfg M0 n base run
  have h3 := withCalls_height T K L g F.P.p.cfg M0 n base run
  have h2 := withCalls_set T K L g F.P.p.cfg M0 n base run
  generalize withCalls T K L g F.P.p.cfg M0 n base run = w at h1 h2 h3 ⊢
  rewrite [← hself] at h2
  rewrite [← hn] at h3
  refine sysFor_of hB (fun k hk => ?_) h2 ?_ ?_ h3
  · funext s
    have := sysKeys_plain k hk
    exact h1 k s (fun e => e.elim this.1 this.2.1) this.2.2.1 this.2.2.2
  · funext s
    exact h1 _ s (by decide) (by decide) (by decide)
  · funext s
    exact h1 _ s (by decide) (by decide) (by decide)

end

end Trjitt.Decompile.FissionCert
