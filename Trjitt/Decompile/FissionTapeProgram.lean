import Trjitt.Decompile.FissionTapeCpi

/-!
# Programs and the programs they call

`program` follows what `runProgram` runs, to any depth of calls.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- What is known of the return data, without a machine. -/
def RetVal (E : World) (ws : Array Win) (τ : XSt) (r : ByteArray × ByteArray) : Prop :=
  ∀ cs, τ.ret = some cs → r.1.size = cs.length ∧ (∀ i, (h : i < cs.length) → cs[i].Good E ws (r.1.get! i)) ∧ r.2 = τ.retPid

/-- What a called program does, when the checker follows it. -/
def Follows (E : World) (X : XEnv) (c0 : Int) (run : Runner) (lim : Nat → Nat) (pid : Nat) (uses : List Use) (mrun : ByteArray → Mem → Int → Option Ended) : Prop :=
  ∀ (ds : List Cell) (d : ByteArray) (τ : XSt) (Mc : Mem), d.size = ds.length → DataIs E X ds d.get! → AcctRel E X τ.fixed τ.moved Mc →
    Spec E (run lim pid uses ds τ) fun r => charge E τ ≤ charge E r.2 ∧ ((charge E r.2 : Int) ≤ c0 → r.1 = 0 →
      ∃ M' rt, mrun d Mc (c0 - charge E τ) = some (.ok M' (c0 - charge E r.2) rt) ∧ AcctRel E X r.2.fixed r.2.moved M' ∧ RetVal E X.wins r.2 rt ∧
        Touches (Seen X.T lim uses) Mc M') ∧
      ((charge E r.2 : Int) ≤ c0 → r.1 ≠ 0 → mrun d Mc (c0 - charge E τ) = some (.err r.1 (c0 - charge E r.2)))

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ : XSt} {s : VmState}

theorem withCalls_call {T : FissionCert.Shape} {K : Mem} {L : Lay} {g : Frame} {cfg : AgaveConfig} {M0 : Mem} {n : Nat} {base : SyscallHandler} {run : Call → ByteArray → Mem → Int → Option Ended}
    {k : UInt32} (hk : k = INVOKE_RUST ∨ k = INVOKE_C) {c : Call} {d : ByteArray} {M' : Mem} {cu : Int} {ret : ByteArray × ByteArray} {m' : GuestMem}
    (hp : parseCall (machineLook T K L cfg (g.back M0 s.mem.input.data) s.mem) T L (k = INVOKE_RUST) (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5) = some c)
    (hd : readGuestSlice cfg s.mem c.data c.dataLen = some d) (hc : ¬ s.cu.toInt < c.cost)
    (hr : run c d (g.back M0 s.mem.input.data) (s.cu.toInt - c.cost) = some (.ok M' cu ret)) (hg : giveBack g cfg M' c.back s.mem = some m') :
    withCalls T K L g cfg M0 n base run k s = .cont { s with regs := s.regs.set! 0 0, cu := Int64.ofInt cu, mem := m', returnData := ret.1, returnProgramId := ret.2 } := by
  delta withCalls
  rewrite [if_pos hk]
  dsimp only
  rewrite [hp]
  dsimp only
  rewrite [hd]
  dsimp only
  rewrite [if_neg hc, hr]
  dsimp only
  rewrite [hg]
  exact Eq.refl _

theorem withCalls_err {T : FissionCert.Shape} {K : Mem} {L : Lay} {g : Frame} {cfg : AgaveConfig} {M0 : Mem} {n : Nat} {base : SyscallHandler} {run : Call → ByteArray → Mem → Int → Option Ended}
    {k : UInt32} (hk : k = INVOKE_RUST ∨ k = INVOKE_C) {s : VmState} {c : Call} {d : ByteArray} {r0 : UInt64} {cu : Int}
    (h1 : parseCall (machineLook T K L cfg (g.back M0 s.mem.input.data) s.mem) T L (k = INVOKE_RUST) (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5) = some c)
    (h2 : readGuestSlice cfg s.mem c.data c.dataLen = some d) (h3 : (c.cost : Int) ≤ s.cu.toInt)
    (h4 : run c d (g.back M0 s.mem.input.data) (s.cu.toInt - c.cost) = some (.err r0 cu)) :
    withCalls T K L g cfg M0 n base run k s = .halt .ok { s with regs := s.regs.set! 0 r0, cu := Int64.ofInt cu } := by
  delta withCalls
  rewrite [if_pos hk]
  dsimp only
  rewrite [h1]
  dsimp only
  rewrite [h2]
  dsimp only
  rewrite [if_neg (by omega), h4]
  exact Eq.refl _

theorem callData_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (p n : UInt64) :
    Spec E (callData F τ p n) fun ds => ∃ d, readGuestSlice F.P.p.cfg s.mem p n = some d ∧ d.size = ds.length ∧ ds.length = n.toNat ∧ DataIs E F.X ds d.get! := by
  unfold callData
  refine Spec.ite (fun hz => Spec.pure ?_) fun hz => ?_
  · subst hz
    exact ⟨.empty, by simp [readGuestSlice, resolveReadSlice], rfl, rfl, fun i hi => absurd hi (by simp)⟩
  · split
    · rename_i r o hr
      obtain ⟨hfit, d, hd, hsz, hget⟩ := slice_is hF h.shape h.nregs hr hz
      refine Spec.except fun ds hds => ⟨d, hd, ?_⟩
      obtain ⟨Mc, m⟩ := h.mem
      obtain ⟨g1, g2⟩ := readCells_sound (len := n.toNat) (wr := false) hX m h.shape.roBytes (show PlaceAt F E n.toNat false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 ds (by omega) hds
      refine ⟨by rw [hsz, g1], g1, fun i hi => ?_⟩
      rw [hget i (by omega)]
      simpa [bytesOf] using g2 i hi
    · exact Spec.fail

/-- The caller's input after a call: where it shows accounts, what the call left there. -/
theorem image_after (hF : FOk F) {g : Frame} (hgs : g.spans = F.f.spans) {ρ : XSt} {Mc M' : Mem} (h : MemRel F E τ (bytesOf s.mem) Mc) (hs : Shaped F s.mem)
    (hA : AcctRel E F.X ρ.fixed ρ.moved M') (hout : ∀ a, (∀ j, F.f.lay j ≠ some a) → M' a = Mc a) (τ1 : XSt) (h1 : τ1 = τ.after ρ) :
    let m1 : GuestMem := { s.mem with input := { s.mem.input with data := ⟨Array.ofFn (n := s.mem.input.data.size) fun j => match g.lay j.val with
      | some a => M' a
      | none => s.mem.input.data.get! j.val⟩ } }
    MemRel F E τ1 (bytesOf m1) M' ∧ Shaped F m1 := by
  have hb : ∀ j, j < F.f.base.size → bytesOf { s.mem with input := { s.mem.input with data := ⟨Array.ofFn (n := s.mem.input.data.size) fun j => match g.lay j.val with
      | some a => M' a
      | none => s.mem.input.data.get! j.val⟩ } } .input j = match F.f.lay j with | some a => M' a | none => bytesOf s.mem .input j := fun j hj => by
    have hj' : j < s.mem.input.data.size := by rw [hs.inputN]; exact hj
    show (ByteArray.mk (Array.ofFn _)).get! j = _
    rw [Contract.get!_eq]
    simp only [Array.getElem?_ofFn, hj', dif_pos, Option.getD_some, lay_congr hgs]
    rfl
  subst h1
  refine ⟨?_, ?_⟩
  · exact {
      stack := h.stack
      heap := h.heap
      pad := fun j hj hl => by rw [hb j hj, hl]; exact h.pad j hj hl
      input := fun j a hl => by rw [hb j (lay_lt hF.frame hl), hl]
      acct := hA
      out := fun a ha => (hout a ha).trans (h.out a ha) }
  · exact { hs with inputN := by show (Array.ofFn _).size = _; rw [Array.size_ofFn]; exact hs.inputN }

theorem after_charge (τ ρ : XSt) : charge E (τ.after ρ) = charge E ρ := rfl

/-- A piece of a called account that the caller's frame shows. -/
theorem covered {T : FissionCert.Shape} {f : Frame} (hf : f.Ok) {lim : Nat → Nat} {uses : List Use}
    (hcov : (uses.all fun u => (piecesOf T lim u.t).all fun p => f.spans.toList.any fun s => within p (s.at', s.len)) = true)
    {a : Nat} (ha : Seen T lim uses a) : ∃ j, f.lay j = some a := by
  obtain ⟨u, hu, p, hp, h1, h2⟩ := ha
  have := List.all_eq_true.mp (List.all_eq_true.mp hcov u hu) p hp
  obtain ⟨sp, hsp, hw⟩ := List.any_eq_true.mp this
  unfold within at hw
  simp only [decide_eq_true_eq] at hw
  refine ⟨sp.off + (a - sp.at'), ?_⟩
  rw [lay_of hf hsp (by omega)]
  congr 1
  omega

theorem giveBackX_charge (τ0 : XSt) : ∀ (l : List (Nat × UInt64)) (τ : XSt), Spec E (giveBackX F τ0 l τ) fun τ' => charge E τ' = charge E τ := by
  intro l
  induction l with
  | nil => intro τ; exact Spec.pure (Eq.refl _)
  | cons q l ih =>
    intro τ
    unfold giveBackX
    refine Spec.bind Spec.trivial fun n _ => ?_
    split
    · refine Spec.bind (Spec.except (P := fun τ1 => charge E τ1 = charge E τ) fun τ1 h1 => ?_) fun τ1 h1 => (ih τ1).mono fun τ2 h2 => h2.trans h1
      have sr := writeCells_same _ _ _ h1
      simp only [charge, sr.used, sr.hops, sr.calls]
    · exact Spec.fail

theorem cpiX_spec (hX : XOk E F.X δ) (hF : FOk F) (hD : Distinct F.X.T E.M) (h0 : c0 < 2 ^ 40) {L : Lay} {g : Frame} (hgs : g.spans = F.f.spans) {n : Nat} {base : SyscallHandler}
    {run : Runner} {mrun : Call → ByteArray → Mem → Int → Option Ended} (hrun : ∀ c : Call, Follows E F.X c0 run L.roomOf c.pid c.uses (mrun c))
    (h : Sim F E c0 τ s) {k : UInt32} (hi : At F s (.callSyscall k)) (hk : k = INVOKE_RUST ∨ k = INVOKE_C) :
    Spec E (cpiX F L run τ (k = INVOKE_RUST)) (Lands F E (withCalls F.X.T E.M L g F.P.p.cfg E.M1 n base mrun) c0 τ s) := by
  unfold cpiX
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc =>
    Spec.bind (pin_spec hX hc.2.1 4) fun d hd => Spec.bind (pin_spec hX hd.2.1 5) fun e he => ?_
  have h5 := he.2.1
  have hch5 : charge E e.2 = charge E τ := by rw [he.2.2.1, hd.2.2.1, hc.2.2.1, hb.2.2.1, ha.2.2.1]
  obtain ⟨Mc, m⟩ := h5.mem
  have hback : g.back E.M1 s.mem.input.data = Mc := by rw [back_congr hgs]; exact back_eq hF m
  refine Spec.bind (parseCall_ag (checkLook_ok hX hF h5 hD L m.acct) F.X.T L (decide (k = INVOKE_RUST)) a.1 b.1 c.1 d.1 e.1) fun q hq => ?_
  refine Spec.bind (callData_spec hX hF h5 q.data q.dataLen) fun ds hds => Spec.guard fun hcov => ?_
  obtain ⟨dB, hdB, hdl, -, hdg⟩ := hds
  refine Spec.bind (hrun q ds dB { e.2 with used := e.2.used + 1 + q.cost } Mc hdl hdg m.acct) fun r hr => Spec.ite (fun hr0 => ?_) fun hr0 => Spec.pure fun hch => ?_
  case refine_2 =>
    have hchs : charge E { e.2 with used := e.2.used + 1 + q.cost } = charge E τ + 1 + q.cost := by rw [← hch5]; simp only [charge]; omega
    rw [hchs] at hr
    have hcf : charge E (e.2.endedBy r.2 r.1) = charge E r.2 := rfl
    rw [hcf] at hch
    have hrun' := hr.2.2 hch hr0
    have htick := h.tick (by omega)
    have hcu := h.cu
    have hacu : (Contract.args s).cu.toInt = s.cu.toInt - 1 := htick.2
    have hcall := withCalls_err (T := F.X.T) (K := E.M) (L := L) (g := g) (cfg := F.P.p.cfg) (M0 := E.M1) (n := n) (base := base) (run := mrun) hk (s := Contract.args s) (c := q) (d := dB) (r0 := r.1) (cu := c0 - charge E r.2)
      (by
        rw [show (Contract.args s).mem = s.mem from rfl, hback]
        rw [show (Contract.args s).getReg 1 = a.1 from ha.1, show (Contract.args s).getReg 2 = b.1 from hb.1, show (Contract.args s).getReg 3 = c.1 from hc.1,
          show (Contract.args s).getReg 4 = d.1 from hd.1, show (Contract.args s).getReg 5 = e.1 from he.1]
        exact hq) hdB (by rw [hacu]; omega)
      (by
        rw [show (Contract.args s).mem = s.mem from rfl, hback, hacu]
        rw [show s.cu.toInt - 1 - q.cost = c0 - (charge E τ + 1 + q.cost : Nat) by omega]
        exact hrun')
    refine ⟨{ s with regs := s.regs.set! 0 r.1, cu := Int64.ofInt (c0 - charge E r.2) }, ?_, ?_, by rw [hcf]; omega⟩
    · rw [Contract.step_syscall ⟨hi.lt, hi.insn⟩ htick.1]
      unfold Contract.invoke
      rw [show ({ s with pc := s.pc + 1, cu := s.cu - 1 } : VmState) = Contract.args s from rfl, hcall]
      rfl
    · have hregs := h5.rr.set 0 (x := some (.k r.1)) (v := r.1) fun a ha => by cases ha; rfl
      exact {
        pc := h5.pc
        nregs := hregs.2.1
        nsym := hregs.1
        regs := hregs.2.2
        nframes := h5.nframes
        frames := h5.frames
        cu := by
          rw [hcf]
          show (Int64.ofInt (c0 - charge E r.2)).toInt = _
          rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
          split <;> omega
        shape := h5.shape
        mem := ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
        ret := h5.ret }
  have hchs : charge E { e.2 with used := e.2.used + 1 + q.cost } = charge E τ + 1 + q.cost := by rw [← hch5]; simp only [charge]; omega
  rw [hchs] at hr
  by_cases hle : (charge E r.2 : Int) ≤ c0
  · obtain ⟨M', rt, hrun', hA', hret, htouch⟩ := hr.2.1 hle hr0
    have hout : ∀ a, (∀ j, F.f.lay j ≠ some a) → M' a = Mc a := fun x hx => by
      by_cases hne : M' x = Mc x
      · exact hne
      · obtain ⟨j, hj⟩ := covered hF.frame hcov (htouch x hne)
        exact absurd hj (hx j)
    obtain ⟨hm1, hs1⟩ := image_after hF hgs (ρ := r.2) m h5.shape hA' hout _ rfl
    refine Spec.bind (giveBackX_spec hX hF hA' q.back _ _ _ hm1 hs1) fun τ1 hτ1 => Spec.pure fun hch => ?_
    obtain ⟨sr, m', Mf, hfold, hmf, hsf⟩ := hτ1
    have hcf : charge E (τ1.put 0 (.k 0)) = charge E r.2 := by simp only [charge, XSt.put, sr.used, sr.hops, sr.calls, XSt.after]
    have htick := h.tick (by omega)
    have hcu := h.cu
    have hacu : (Contract.args s).cu.toInt = s.cu.toInt - 1 := htick.2
    refine Goes.call hi htick.1 (withCalls_call hk (s := Contract.args s) (c := q) (d := dB) (M' := M') (cu := c0 - charge E r.2) (ret := rt) (m' := m') ?_ hdB (by rw [hacu]; omega) ?_ ?_) ?_ (by rw [hcf]; omega)
    · rw [show (Contract.args s).mem = s.mem from rfl, hback]
      rw [show (Contract.args s).getReg 1 = a.1 from ha.1, show (Contract.args s).getReg 2 = b.1 from hb.1, show (Contract.args s).getReg 3 = c.1 from hc.1,
        show (Contract.args s).getReg 4 = d.1 from hd.1, show (Contract.args s).getReg 5 = e.1 from he.1]
      exact hq
    · rw [show (Contract.args s).mem = s.mem from rfl, hback, hacu]
      rw [show s.cu.toInt - 1 - q.cost = c0 - (charge E τ + 1 + q.cost : Nat) by omega]
      exact hrun'
    · exact hfold
    · have hregs := h5.rr.set 0 (x := some (.k 0)) (v := 0) fun a ha => by cases ha; rfl
      exact {
        pc := by show s.pc + 1 = τ1.pc; rw [sr.pc, h5.pc]; rfl
        nregs := hregs.2.1
        nsym := by simp only [XSt.put, sr.regs]; exact hregs.1
        regs := fun i hi => by simp only [XSt.put, sr.regs]; exact hregs.2.2 i hi
        nframes := by simp only [XSt.put, sr.frames]; exact h5.nframes
        frames := fun i hi => by simp only [XSt.put, sr.frames] at hi ⊢; exact h5.frames i hi
        cu := by
          rw [hcf]
          show (Int64.ofInt (c0 - charge E r.2)).toInt = _
          rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
          split <;> omega
        shape := hsf
        mem := ⟨Mf, hmf.stack, hmf.heap, hmf.pad, hmf.input, hmf.acct, hmf.out⟩
        ret := fun cs hcs => by
          have hcs : τ1.ret = some cs := hcs
          rw [sr.ret.1] at hcs
          show rt.1.size = _ ∧ _ ∧ rt.2 = τ1.retPid
          rw [sr.ret.2]
          exact hret cs hcs }
  · refine Spec.bind (giveBackX_charge r.2 q.back _) fun τ1 h1 => Spec.pure fun hch => absurd ?_ hle
    have : charge E (τ1.put 0 (.k 0)) = charge E τ1 := rfl
    rw [this, h1] at hch
    exact hch

/-! ## Programs -/

/-- What `runProgram` does with a program of the machine. -/
theorem runProgram_prog {T : FissionCert.Shape} {K : Mem} {Ps : Array Prog} {base : Handlers} {fuel left : Nat} {lim : Nat → Nat} {pid : Nat} {uses : List Use} {mk : Lay → Frame} {d : Nat → UInt8} {n : Nat}
    {M : Mem} {cu : Int} {i : Nat} {P : Prog} (h1 : (T.acct pid).prog = some i) (h2 : Ps[i]? = some P) {L : Lay} (hL : layOut T (lenOf M) lim uses pid i P.p.version n = L) :
    runProgram T K Ps base fuel (left + 1) lim pid uses mk d n M cu =
      match runFuel P.p (withCalls T K L (mk L) P.p.cfg M (9 - left) (base P (9 - left)) fun c d M cu => runProgram T K Ps base fuel left L.roomOf c.pid c.uses (·.withData d) d.get! d.size M cu)
        fuel ((mk L).entry P M (Int64.ofInt cu)) with
      | .halt .ok s =>
        if s.getReg 0 = 0 then (settle L ((mk L).back M s.mem.input.data)).map fun M => .ok M s.cu.toInt (s.returnData, s.returnProgramId)
        else some (.err (s.getReg 0) s.cu.toInt)
      | _ => none := by
  subst hL
  rewrite [runProgram]
  rewrite [h1]
  dsimp only
  rewrite [h2]
  exact Eq.refl _

theorem placeUses_congr {f g : Nat → Nat} : ∀ (us : List Use) (o : Nat) (d : List Slot), (∀ u ∈ us, f u.t = g u.t) → placeUses f us o d = placeUses g us o d := by
  intro us
  induction us with
  | nil => intro o d _; rfl
  | cons u us ih =>
    intro o d h
    unfold placeUses
    have ih' := fun o d => ih o d fun v hv => h v (List.mem_cons_of_mem _ hv)
    split
    · exact ih' _ _
    · rw [h u (List.mem_cons_self ..)]; exact ih' _ _

theorem layOut_congr {T : FissionCert.Shape} {f g lim : Nat → Nat} {uses : List Use} {pid i : Nat} {v : Version} {n : Nat} (h : ∀ u ∈ uses, f u.t = g u.t) :
    layOut T f lim uses pid i v n = layOut T g lim uses pid i v n := by
  unfold layOut
  rw [placeUses_congr uses 8 [] h]

theorem runProgram_builtin {T : FissionCert.Shape} {K : Mem} {Ps : Array Prog} {base : Handlers} {fuel left : Nat} {lim : Nat → Nat} {pid : Nat} {uses : List Use} {mk : Lay → Frame} {d : Nat → UInt8} {n : Nat}
    {M : Mem} {cu : Int} (h1 : (T.acct pid).prog = none) :
    runProgram T K Ps base fuel left lim pid uses mk d n M cu =
      if cu < 150 then none
      else if (T.acct pid).key = some BUDGET then some (.ok M (cu - 150) (.empty, .empty))
      else if (T.acct pid).key = some SYSTEM then
        match system uses d n M with
        | some M => some (.ok M (cu - 150) (.empty, .empty))
        | none => if overdrawn uses d n M then some (.err 1 (cu - 150)) else none
      else none := by
  rewrite [runProgram]
  rewrite [h1]
  exact Eq.refl _

/-! ### What is charged never shrinks -/

theorem setAcct_only {X : XEnv} (τ : XSt) (a : Nat) (cs : List Cell) : Spec E (setAcct X τ a cs) fun τ' => OnlyFixed τ τ' := by
  unfold setAcct; exact Spec.guard fun _ => Spec.pure rfl

theorem setWord_only {X : XEnv} (τ : XSt) (a : Nat) (x : Atom) : Spec E (setWord X τ a x) fun τ' => OnlyFixed τ τ' := by
  unfold setWord; exact Spec.bind Spec.trivial fun _ _ => setAcct_only _ _ _

theorem moveLamports_only {X : XEnv} (τ : XSt) (a b : Nat) (n : Atom) : Spec E (moveLamports X τ a b n) fun τ' => OnlyFixed τ τ' := by
  unfold moveLamports
  exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
    Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
    Spec.ite (fun _ => Spec.pure .rfl) fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind (setWord_only _ _ _) fun _ h1 => (setWord_only _ _ _).mono fun _ h2 => h1.trans h2

theorem newData_only {X : XEnv} (lim : Nat → Nat) (τ : XSt) (t : Nat) (n : UInt64) : Spec E (newData X lim τ t n) fun τ' => OnlyFixed τ τ' := by
  unfold newData
  exact Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => Spec.bind (setAcct_only _ _ _) fun _ h1 => (setAcct_only _ _ _).mono fun _ h2 => h1.trans h2

theorem systemX_only {X : XEnv} (lim : Nat → Nat) (τ : XSt) (uses : List Use) (ds : List Cell) : Spec E (systemX X lim τ uses ds) fun τ' => OnlyFixed τ τ' := by
  unfold systemX
  split
  · refine Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.fail
    · split
      · exact Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind (moveLamports_only _ _ _ _) fun _ h1 =>
          Spec.bind Spec.trivial fun _ _ => Spec.bind (newData_only _ _ _ _) fun _ h2 => Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ =>
          (setAcct_only _ _ _).mono fun _ h3 => (h1.trans h2).trans h3
      · exact Spec.fail
    · split
      · exact Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => moveLamports_only _ _ _ _
      · exact Spec.fail
  · exact Spec.fail

theorem settleX_only {X : XEnv} (lim : Nat → Nat) (uses : List Use) (L : Lay) (τ : XSt) : Spec E (settleX X lim uses L τ) fun τ' => OnlyFixed τ τ' := by
  unfold settleX
  exact Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => Spec.guard fun _ => Spec.guard fun _ => Spec.pure rfl

theorem OnlyFixed.charge {τ τ' : XSt} (h : OnlyFixed τ τ') : FissionCert.charge E τ' = FissionCert.charge E τ := by unfold OnlyFixed at h; rw [h]; rfl

theorem cpiX_grows {L : Lay} {run : Runner} (hr : ∀ lim pid uses ds τ, Spec E (run lim pid uses ds τ) fun r => charge E τ ≤ charge E r.2) (τ : XSt) (rust : Bool) :
    Spec E (cpiX F L run τ rust) fun n => charge E τ ≤ charge E n.st := by
  unfold cpiX
  refine Spec.bind (pin_keeps 1) fun a h1 => Spec.bind (pin_keeps 2) fun b h2 => Spec.bind (pin_keeps 3) fun c h3 => Spec.bind (pin_keeps 4) fun d h4 => Spec.bind (pin_keeps 5) fun e h5 => ?_
  have hk := ((((h1.trans h2).trans h3).trans h4).trans h5).charge (E := E)
  refine Spec.bind Spec.trivial fun q _ => Spec.bind Spec.trivial fun ds _ => Spec.guard fun _ => Spec.bind (hr _ _ _ _ _) fun r hr1 => Spec.ite (fun _ =>
    Spec.bind (giveBackX_charge _ _ _) fun τ1 h6 => Spec.pure ?_) fun _ => Spec.pure ?_
  case refine_2 =>
    have h9 : charge E { e.2 with used := e.2.used + 1 + q.cost } = charge E e.2 + 1 + q.cost := by simp only [charge]; omega
    show _ ≤ charge E r.2
    omega
  show _ ≤ charge E (τ1.put 0 (.k 0))
  have h7 : charge E (τ1.put 0 (.k 0)) = charge E τ1 := rfl
  have h8 : charge E (e.2.after r.2) = charge E r.2 := rfl
  have h9 : charge E { e.2 with used := e.2.used + 1 + q.cost } = charge E e.2 + 1 + q.cost := by simp only [charge]; omega
  omega

theorem program_grows {X : XEnv} {fuel : Nat} : ∀ (left : Nat) (top : Option (Lay → Frame)) (lim : Nat → Nat) (pid : Nat) (uses : List Use) (ds : List Cell) (τ : XSt),
    Spec E (program X fuel left top lim pid uses ds τ) fun r => charge E τ ≤ charge E r.2 := by
  have bud : ∀ τ : XSt, charge E (budgetX τ) = charge E τ + 150 := fun τ => by simp only [charge, budgetX]; omega
  have built : ∀ left top lim pid uses ds τ, (X.T.acct pid).prog = none → Spec E (program X fuel left top lim pid uses ds τ) fun r => charge E τ ≤ charge E r.2 := fun left top lim pid uses ds τ h => by
    unfold program
    rw [h]
    dsimp only
    refine Spec.ite (fun _ => Spec.pure (by rw [bud]; omega)) fun _ => Spec.ite (fun _ => Spec.bind Spec.trivial fun _ _ =>
      Spec.ite (fun _ => Spec.pure (by rw [bud]; omega)) fun _ => Spec.bind (systemX_only _ _ _ _) fun τ1 h1 => Spec.pure ?_) fun _ => Spec.fail
    show _ ≤ charge E τ1
    rw [h1.charge, bud]; omega
  intro left
  induction left with
  | zero =>
    intro top lim pid uses ds τ
    cases h : (X.T.acct pid).prog with
    | none => exact built _ _ _ _ _ _ _ h
    | some i => unfold program; rw [h]; dsimp only; split <;> first | exact Spec.fail | (rename_i e; cases e)
  | succ left ih =>
    intro top lim pid uses ds τ
    cases h : (X.T.acct pid).prog with
    | none => exact built _ _ _ _ _ _ _ h
    | some i =>
      unfold program
      rw [h]
      dsimp only
      cases X.Ps[i]? with
      | none => exact Spec.fail
      | some P =>
        dsimp only
        refine Spec.bind Spec.trivial fun ls _ => Spec.guard fun _ => ?_
        refine Spec.bind (run_grows (fun τ r => cpiX_grows (fun lim pid uses ds τ => ih none lim pid uses ds τ) τ r) _ _) fun t ht => Spec.bind Spec.trivial fun r _ => Spec.bind Spec.trivial fun tb _ => ?_
        have ht : charge E τ ≤ charge E t := ht
        split
        · exact Spec.ite (fun _ => Spec.bind (settleX_only _ _ _ _) fun τ1 h1 => Spec.pure (by show _ ≤ charge E τ1; rw [h1.charge]; exact ht)) fun _ => Spec.pure ht
        · exact Spec.fail

/-! ### The simulation does not depend on what a call does -/

theorem Sim.cast {F G : FEnv} {τ : XSt} {s : VmState} (h : Sim F E c0 τ s) (h1 : G.X = F.X) (h2 : G.P = F.P) (h3 : G.f = F.f) : Sim G E c0 τ s := by
  obtain ⟨Mc, m⟩ := h.mem
  have hs := h.shape
  exact {
    pc := h.pc, nregs := h.nregs, nsym := h.nsym, regs := h.regs, nframes := h.nframes, frames := h.frames, cu := h.cu
    shape := ⟨hs.stackV, by rw [h3]; exact hs.stackN, hs.stackW, hs.heapV, by rw [h3]; exact hs.heapN, hs.heapW, hs.inputV, by rw [h3]; exact hs.inputN, hs.inputW,
      by rw [h2]; exact hs.roV, by rw [h2]; exact hs.ro, hs.ext⟩
    mem := ⟨Mc, {
      stack := by rw [h3, h1]; exact m.stack
      heap := by rw [h3, h1]; exact m.heap
      pad := by rw [h3, h1]; exact m.pad
      input := by rw [h3]; exact m.input
      acct := by rw [h1]; exact m.acct
      out := by rw [h3]; exact m.out }⟩
    ret := by rw [h1]; exact h.ret }

theorem Goes.cast {F G : FEnv} {sys : SyscallHandler} {τ τ' : XSt} {s : VmState} (h : Goes F E sys c0 τ τ' s) (h1 : G.X = F.X) (h2 : G.P = F.P) (h3 : G.f = F.f) : Goes G E sys c0 τ τ' s := by
  obtain ⟨s', k, e1, e2, e3⟩ := h
  exact ⟨s', k, by rw [h2]; exact e1, e2.cast h1 h2 h3, e3⟩

theorem Lands.cast {F G : FEnv} {sys : SyscallHandler} {τ : XSt} {n : Next} {s : VmState} (h : Lands F E sys c0 τ s n) (h1 : G.X = F.X) (h2 : G.P = F.P) (h3 : G.f = F.f) : Lands G E sys c0 τ s n := by
  cases n with
  | go τ' => exact fun hc => (h hc).cast h1 h2 h3
  | done τ' =>
    intro hc
    obtain ⟨s', e1, e2, e3⟩ := h hc
    exact ⟨s', by rw [h2]; exact e1, e2.cast h1 h2 h3, e3⟩

theorem at_retVal {m : Mem} {ws : Array Win} {τ : XSt} {s : VmState} (h : RetIs (E.at m) ws τ s) : RetVal E ws τ (s.returnData, s.returnProgramId) := fun cs hc => by
  obtain ⟨h1, h2, h3⟩ := h cs hc
  exact ⟨h1, fun i hi => at_good.mp (h2 i hi), h3⟩

/-- What a program's end is worth. -/
def Ends (E : World) (X : XEnv) (c0 : Int) (inner : Bool) (lim : Nat → Nat) (uses : List Use) (Mc : Mem) (o : Option Ended) (r : UInt64 × XSt) : Prop :=
  (r.1 = 0 → ∃ M' rt, o = some (.ok M' (c0 - charge E r.2) rt) ∧ AcctRel E X r.2.fixed r.2.moved M' ∧ RetVal E X.wins r.2 rt ∧ (inner = true → Touches (Seen X.T lim uses) Mc M')) ∧
    (r.1 ≠ 0 → o = some (.err r.1 (c0 - charge E r.2)))

theorem program_spec {X : XEnv} (hX : XOk E X δ) (hC : CallsOk E X) (hP : E.Ps = X.Ps) (hD : Distinct X.T E.M) (h0 : c0 < 2 ^ 40) {base : Handlers}
    (hB : ∀ P ∈ X.Ps, ∀ n, BaseOk X.T E.M P (base P n)) {n : Nat} (hn : c0 ≤ n) {fuel : Nat} :
    ∀ (left : Nat) (top : Option (Lay → Frame)) (lim : Nat → Nat) (pid : Nat) (uses : List Use) (ds : List Cell) (τ : XSt) (Mc : Mem) (mk : Lay → Frame) (d : Nat → UInt8),
    (top = some mk ∨ (top = none ∧ ∃ dB : ByteArray, dB.size = ds.length ∧ d = dB.get! ∧ mk = (·.withData dB))) → DataIs E X ds d → AcctRel E X τ.fixed τ.moved Mc →
    Spec E (program X fuel left top lim pid uses ds τ) fun r => (charge E r.2 : Int) ≤ c0 →
      Ends E X c0 top.isNone lim uses Mc (runProgram X.T E.M X.Ps base n left lim pid uses mk d ds.length Mc (c0 - charge E τ)) r := by
  have bud : ∀ τ : XSt, charge E (budgetX τ) = charge E τ + 150 := fun τ => by simp only [charge, budgetX]; omega
  have built : ∀ left top lim pid uses ds τ Mc (mk : Lay → Frame) d, DataIs E X ds d → AcctRel E X τ.fixed τ.moved Mc → (X.T.acct pid).prog = none →
      Spec E (program X fuel left top lim pid uses ds τ) fun r => (charge E r.2 : Int) ≤ c0 →
        Ends E X c0 top.isNone lim uses Mc (runProgram X.T E.M X.Ps base n left lim pid uses mk d ds.length Mc (c0 - charge E τ)) r := fun left top lim pid uses ds τ Mc mk d hd hA h => by
    unfold program
    rw [h, runProgram_builtin h]
    dsimp only
    have retb : ∀ τ1 : XSt, OnlyFixed (budgetX τ) τ1 → RetVal E X.wins τ1 (.empty, .empty) := fun τ1 h1 cs hc => by
      unfold OnlyFixed at h1; rw [h1] at hc ⊢; cases hc; exact ⟨Eq.refl _, fun i hi => absurd hi (by simp), Eq.refl _⟩
    refine Spec.ite (fun hb => Spec.pure fun hc => ⟨fun _ => ⟨Mc, (.empty, .empty), ?_, hA, retb _ .rfl, fun _ => .refl _⟩, fun hne => absurd (Eq.refl _) hne⟩) fun hb =>
      Spec.ite (fun hs => Spec.bind (overdrawnX_spec hX (τ := budgetX τ) hA uses ds hd) fun o ho => Spec.ite (fun hot => Spec.pure fun hc => ?_) fun _ =>
        Spec.bind (systemX_spec hX (τ := budgetX τ) hA lim uses ds hd) fun τ1 h1 => Spec.pure fun hc => ?_) fun _ => Spec.fail
    · have hc : (charge E (budgetX τ) : Int) ≤ c0 := hc
      rw [bud] at hc
      rw [if_neg (by omega), if_pos hb]
      show _ = some (Ended.ok Mc (c0 - charge E (budgetX τ)) _)
      rw [bud]
      congr 2
      omega
    · have hc : (charge E (budgetX τ) : Int) ≤ c0 := hc
      rw [bud] at hc
      have hov := ho hot
      refine ⟨fun hz => absurd hz (show (1 : UInt64) ≠ 0 by decide), fun _ => ?_⟩
      rw [if_neg (by omega), if_neg hb, if_pos hs, overdrawn_none hov]
      dsimp only
      rw [if_pos hov]
      show _ = some (Ended.err 1 (c0 - charge E (budgetX τ)))
      rw [bud]
      congr 2
      omega
    · obtain ⟨o1, M', e1, r1, t1⟩ := h1
      have hc : (charge E τ1 : Int) ≤ c0 := hc
      rw [o1.charge, bud] at hc
      refine ⟨fun _ => ⟨M', (.empty, .empty), ?_, r1, retb _ o1, fun _ => t1⟩, fun hne => absurd (Eq.refl _) hne⟩
      rw [if_neg (by omega), if_neg hb, if_pos hs, e1]
      show some (Ended.ok M' _ _) = some (Ended.ok M' (c0 - charge E τ1) _)
      rw [o1.charge, bud]
      congr 2
      omega
  intro left
  induction left with
  | zero =>
    intro top lim pid uses ds τ Mc mk d hm hd hA
    cases h : (X.T.acct pid).prog with
    | none => exact built _ _ _ _ _ _ _ _ _ _ hd hA h
    | some i => unfold program; rw [h]; dsimp only; split <;> first | exact Spec.fail | (rename_i e; cases e)
  | succ left ih =>
    intro top lim pid uses ds τ Mc mk d hm hd hA
    cases h : (X.T.acct pid).prog with
    | none => exact built _ _ _ _ _ _ _ _ _ _ hd hA h
    | some i =>
      by_cases hle : (charge E τ : Int) ≤ c0
      case neg => exact (program_grows _ _ _ _ _ _ _).mono fun r hr hc => absurd (by omega) hle
      unfold program
      rw [h]
      dsimp only
      cases hPs : X.Ps[i]? with
      | none => exact Spec.fail
      | some P =>
        dsimp only
        refine Spec.bind (lensOf_spec hX hA _ [] fun t n h => by simp at h) fun ls hls => ?_
        have hL : layOut X.T (lenIn ls) lim uses pid i P.p.version ds.length = layOut X.T (lenOf Mc) lim uses pid i P.p.version ds.length :=
          layOut_congr fun u hu => lenIn_of hls.1 (hls.2.2 u.t (List.mem_map_of_mem hu))
        rw [hL, runProgram_prog h hPs (Eq.refl _)]
        have hpid : (layOut X.T (lenOf Mc) lim uses pid i P.p.version ds.length).pid = pid := Eq.refl _
        generalize layOut X.T (lenOf Mc) lim uses pid i P.p.version ds.length = L at hpid ⊢
        generalize hf : frameFor top L = f
        refine Spec.guard fun hok => ?_
        obtain ⟨⟨hfok, hfwin, hfin⟩, hfit⟩ := hok
        -- the machine's frame is the checker's, with the data in it
        have hg : (mk L).spans = f.spans ∧ (mk L).base.size = f.base.size ∧ (mk L).regs = f.regs ∧ (mk L).stack = f.stack ∧ (mk L).heap = f.heap ∧
            ∀ j, j < f.base.size → f.lay j = none →
              ((((if top.isSome = true then ({} : Std.HashMap Nat Cell) else padAt L.dataOff ds))[j]?).getD (.k (f.base.get! j))).Good E X.wins ((mk L).base.get! j) := by
          rcases hm with rfl | ⟨rfl, dB, hs, rfl, rfl⟩
          · subst hf
            refine ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, fun j hj hl => ?_⟩
            simp only [Option.isSome_some, if_true, Std.HashMap.getElem?_empty, Option.getD_none]
            exact ⟨Eq.refl _, trivial⟩
          · subst hf
            refine ⟨Eq.refl _, blitBytes_size _ _ _, Eq.refl _, Eq.refl _, Eq.refl _, fun j hj hl => ?_⟩
            exact data_pad hs hd hfit j
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
        generalize (if top.isSome = true then ({} : Std.HashMap Nat Cell) else padAt L.dataOff ds) = pad at g6 ⊢
        have hcu : (Int64.ofInt (c0 - charge E τ)).toInt = c0 - charge E τ := by
          rw [Int64.toInt_ofInt, Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]
          split <;> omega
        generalize hF0 : ({ X := X, P := P, pi := i, f := f, cx := ctxOf P f, cpi := fun _ _ => fail "no calls", self := (X.T.acct pid).key.getD .empty, height := 9 - left } : FEnv) = F0
        have a1 : F0.X = X := by rw [← hF0]
        have a2 : F0.P = P := by rw [← hF0]
        have a3 : F0.f = f := by rw [← hF0]
        have a4 : F0.cx = ctxOf P f := by rw [← hF0]
        have a5 : F0.pi = i := by rw [← hF0]
        have a6 : F0.self = (X.T.acct pid).key.getD .empty := by rw [← hF0]
        generalize hF : ({ X := X, P := P, pi := i, f := f, cx := ctxOf P f, cpi := cpiX F0 L (program X fuel left none), self := (X.T.acct pid).key.getD .empty, height := 9 - left } : FEnv) = F
        have b1 : F.X = X := by rw [← hF]
        have b2 : F.P = P := by rw [← hF]
        have b3 : F.f = f := by rw [← hF]
        have b4 : F.cx = ctxOf P f := by rw [← hF]
        have b5 : F.pi = i := by rw [← hF]
        have b6 : F.self = (X.T.acct pid).key.getD .empty := by rw [← hF]
        have b7 : F.cpi = cpiX F0 L (program X fuel left none) := by rw [← hF]
        have b8 : F.height = 9 - left := by rw [← hF]
        clear hF hF0
        have hPm : P ∈ X.Ps := Array.mem_of_getElem? hPs
        have fok0 : FOk F0 := ⟨by rw [a4, a2, a3], by rw [a3]; exact hfok, by rw [a1, a3]; exact hfwin⟩
        have fok : FOk F := ⟨by rw [b4, b2, b3], by rw [b3]; exact hfok, by rw [b1, b3]; exact hfwin⟩
        generalize hsys : (withCalls X.T E.M L (mk L) P.p.cfg Mc (9 - left) (base P (9 - left)) fun c d M cu => runProgram X.T E.M X.Ps base n left L.roomOf c.pid c.uses (·.withData d) d.get! d.size M cu) = sys
        have H : Hyp F (E.at Mc) δ sys c0 := {
          xok := by rw [b1]; exact at_xok hX
          fok := fok
          calls := by rw [b1]; exact at_calls hC
          prog := by rw [b1, b5, b2]; exact hPs
          progs := by rw [b1]; exact hP
          grows := fun τ r => by rw [b7]; exact cpiX_grows (fun lim pid uses ds τ => program_grows left none lim pid uses ds τ) τ r
          cpi := fun τ s k hs hi hk => by
            rw [b7]
            have hfol : ∀ c : Call, Follows (E.at Mc) F0.X c0 (program X fuel left none) L.roomOf c.pid c.uses
                (fun d M cu => runProgram X.T E.M X.Ps base n left L.roomOf c.pid c.uses (·.withData d) d.get! d.size M cu) := fun c ds' dB τ1 M1 hs1 hd1 hA1 => by
              rw [a1] at hd1 hA1 ⊢
              have h2 := ih none L.roomOf c.pid c.uses ds' τ1 M1 (·.withData dB) dB.get! (.inr ⟨Eq.refl _, dB, hs1, Eq.refl _, Eq.refl _⟩) (fun j hj => at_good.mp (hd1 j hj)) (at_acct.mp hA1)
              intro t a t' e ok
              refine ⟨program_grows left none L.roomOf c.pid c.uses ds' τ1 t a t' e ok, fun hc hz => ?_, fun hc hz => ?_⟩
              case refine_2 =>
                rw [at_charge] at hc
                rw [at_charge, at_charge]
                show runProgram X.T E.M X.Ps base n left L.roomOf c.pid c.uses (·.withData dB) dB.get! dB.size M1 _ = _
                rw [hs1]
                exact (spec_at h2 t a t' e ok hc).2 hz
              rw [at_charge] at hc
              obtain ⟨M', rt, e1, e2, e3, e4⟩ := (spec_at h2 t a t' e ok hc).1 hz
              refine ⟨M', rt, ?_, at_acct.mpr e2, fun cs hcs => ?_, e4 (Eq.refl _)⟩
              · rw [at_charge, at_charge]
                show runProgram X.T E.M X.Ps base n left L.roomOf c.pid c.uses (·.withData dB) dB.get! dB.size M1 _ = _
                rw [hs1]; exact e1
              · obtain ⟨q1, q2, q3⟩ := e3 cs hcs
                exact ⟨q1, fun j hj => at_good.mpr (q2 j hj), q3⟩
            have := cpiX_spec (F := F0) (E := E.at Mc) (c0 := c0) (by rw [a1]; exact at_xok hX) fok0 (by rw [a1]; exact hD) h0 (L := L) (g := mk L) (by rw [a3]; exact g1) (n := 9 - left) (base := base P (9 - left)) hfol
              (hs.cast (by rw [a1, b1]) (by rw [a2, b2]) (by rw [a3, b3])) (k := k) ⟨by rw [a2, ← b2]; exact hi.lt, by rw [a2, ← b2]; exact hi.insn⟩ hk
            rw [a1, a2] at this
            rw [← hsys]
            exact this.mono fun n h => h.cast (by rw [a1, b1]) (by rw [a2, b2]) (by rw [a3, b3])
          sys := by
            rw [← hsys, ← b2]
            exact sysFor_withCalls (by rw [b1, b2]; exact hB P hPm _) (by rw [b6, hpid]) b8 }
        have hent := entry_sim (F := F) (E := E) (τ := τ) (c0 := c0) (Mc := Mc) (g := mk L) (pad := pad) fok (by rw [b3]; exact g1) (by rw [b3]; exact g2) (by rw [b3]; exact g3) (by rw [b3]; exact g4) (by rw [b3]; exact g5)
          (by rw [b3, b1]; exact g6) (by rw [b1]; exact hA) hcu
        rw [b2, b3] at hent
        have hrun := run_spec H fuel _ _ hent
        have hgr := run_grows (E := E.at Mc) H.grows fuel (startOf f P pad τ)
        have hboth : Spec E (run F fuel (startOf f P pad τ)) fun t => (charge E t : Int) ≤ c0 →
            ∃ s' Mc', runFuel P.p sys n ((mk L).entry P Mc (Int64.ofInt (c0 - charge E τ))) = .halt .ok s' ∧ s'.cu.toInt = c0 - charge E t ∧
              (mk L).back Mc s'.mem.input.data = Mc' ∧ AcctRel E X t.fixed t.moved Mc' ∧ RetVal E X.wins t (s'.returnData, s'.returnProgramId) ∧
              (∀ x, t.regs.getD 0 none = some x → s'.getReg 0 = x.val E) ∧ ∀ a, (∀ j, f.lay j ≠ some a) → Mc' a = Mc a := by
          intro t a t' e ok hc
          obtain ⟨s', k, e1, e2, e3⟩ := hrun t a t' e (fun i n hn => by rw [at_node]; exact ok i n hn) (by rw [at_charge]; exact hc)
          rw [at_charge, at_charge] at e3
          obtain ⟨Mc', m⟩ := e2.mem
          have hback := back_eq fok m
          refine ⟨s', Mc', ?_, by have := e2.cu; rw [at_charge] at this; exact this, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
          · have := e1 (n - k)
            rw [b2] at this
            rwa [show k + (n - k) = n by omega] at this
          · rw [back_congr g1, ← b3]; exact hback
          · have := at_acct.mp m.acct; rwa [b1] at this
          · have := at_retVal e2.ret; rwa [b1] at this
          · have := e2.regs 0 (by decide) x hx
            rw [at_val] at this
            exact this
          · exact m.out x (by rw [b3]; exact hx)
        refine Spec.bind hboth fun t ht => Spec.bind (reg_spec _ _) fun x hx => Spec.bind Spec.table fun tb ok => ?_
        split
        · rename_i v hv
          have hxv := Facts.value_sound hX.facts ok hv
          refine Spec.ite (fun hv0 => ?_) fun hv0 => Spec.pure fun hc => ?_
          · by_cases hc : (charge E t : Int) ≤ c0
            · obtain ⟨s', Mc', q1, q2, q3, q4, q5, q6, q7⟩ := ht hc
              refine Spec.bind (settleX_spec hX q4 lim uses L) fun τ1 h1 => Spec.pure fun hc1 => ?_
              obtain ⟨o1, M', e1, r1, t1⟩ := h1
              refine ⟨fun _ => ⟨M', (s'.returnData, s'.returnProgramId), ?_, r1, ?_, fun hin => ?_⟩, fun hne => absurd (Eq.refl _) hne⟩
              · rw [q1]
                dsimp only
                rw [if_pos (by rw [q6 x hx, hxv, hv0]), q3, e1, Option.map_some, q2]
                show some (Ended.ok M' (c0 - charge E t) _) = some (Ended.ok M' (c0 - charge E τ1) _)
                rw [o1.charge]
              · intro cs hcs
                have hcs : τ1.ret = some cs := hcs
                unfold OnlyFixed at o1
                rw [o1] at hcs
                show _ ∧ _ ∧ _ = τ1.retPid
                rw [o1]
                exact q5 cs hcs
              · refine Touches.trans (B := Mc') (fun a hne => ?_) t1
                by_cases hl : ∃ j, f.lay j = some a
                · obtain ⟨j, hj⟩ := hl
                  obtain ⟨sp, hsp, c1, c2, c3⟩ := lay_span hj
                  obtain ⟨u, hu, hany⟩ := List.any_eq_true.mp (hfin hin sp hsp)
                  obtain ⟨p, hp, hw⟩ := List.any_eq_true.mp hany
                  unfold within at hw
                  simp only [decide_eq_true_eq] at hw
                  exact mem_pieces hu p hp ⟨by omega, by omega⟩
                · exact absurd (q7 a fun j hj => hl ⟨j, hj⟩) hne
            · refine Spec.bind (settleX_only _ _ _ _) fun τ1 h1 => Spec.pure fun hc1 => absurd ?_ hc
              have hc1 : (charge E τ1 : Int) ≤ c0 := hc1
              rwa [h1.charge] at hc1
          · obtain ⟨s', Mc', q1, q2, q3, q4, q5, q6, q7⟩ := ht hc
            refine ⟨fun hz => absurd hz hv0, fun _ => ?_⟩
            rw [q1]
            dsimp only
            rw [if_neg (by rw [q6 x hx, hxv]; exact hv0), q6 x hx, hxv, q2]
        · exact Spec.fail

end

end Trjitt.Decompile.FissionCert
