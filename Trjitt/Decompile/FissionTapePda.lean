import Trjitt.Decompile.FissionTapeSys

/-!
# Address derivation

The seeds, the program and the places of the results are constants under the tape's guards. So is
the address, which the checker derives as the handler does.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem bytes_ext {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rw [Contract.get!_eq, Contract.get!_eq, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  exact this

theorem readU64LE_congr {a b : ByteArray} {i j : Nat} (h : ∀ k, k < 8 → a.get! (i + k) = b.get! (j + k)) :
    Sbpf.readU64LE a i = Sbpf.readU64LE b j := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Sbpf.readU64LE, Sbpf.readU32LE, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

theorem list_get! (l : List UInt8) (i : Nat) : (⟨l.toArray⟩ : ByteArray).get! i = l.getD i 0 := by
  rw [Contract.get!_eq]; simp [List.getD_eq_getElem?_getD]

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ τ' : XSt} {s s' : VmState} {sys : SyscallHandler}

theorem writeCell_same {p : Place} {i : Nat} {c : Cell} (h : writeCell F τ p i c = .ok τ') : SameRest τ τ' := by
  cases p with
  | flat r o =>
    cases r <;> simp only [writeCell, Except.ok.injEq, reduceCtorEq] at h
    · subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | win w a =>
    simp only [writeCell] at h
    split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeCells_same {p : Place} : ∀ (cs : List Cell) (i : Nat) (τ : XSt), writeCells F p i cs τ = .ok τ' → SameRest τ τ' := by
  intro cs
  induction cs with
  | nil => intro i τ h; cases h; exact same_refl _
  | cons c cs ih =>
    intro i τ h
    simp only [writeCells, bind, Except.bind] at h
    cases h1 : writeCell F τ p i c with
    | error e => rw [h1] at h; cases h
    | ok τ1 =>
      rw [h1] at h
      have a := writeCell_same h1
      have b := ih _ _ h
      exact ⟨b.pc.trans a.pc, b.regs.trans a.regs, b.frames.trans a.frames, b.stk0.trans a.stk0, b.used.trans a.used, b.hops.trans a.hops,
        b.calls.trans a.calls, b.ret.1.trans a.ret.1, b.ret.2.trans a.ret.2⟩

theorem knownBytes_spec (hX : XOk E F.X δ) (h : Sim F E c0 τ s) {r : Rgn} {o len : Nat} (hfit : o + len ≤ Rgn.size F r) :
    Spec E (knownBytes F τ (.flat r o) len) fun bs => bs.length = len ∧ ∀ i, i < len → (rgnData s.mem r).get! (o + i) = bs.getD i 0 := by
  unfold knownBytes
  obtain ⟨Mc, m⟩ := h.mem
  refine Spec.bind (Spec.except (P := fun cs => readCells F τ (.flat r o) 0 len = .ok cs) fun cs hcs => hcs) fun cs hcs => ?_
  obtain ⟨g1, g2⟩ := readCells_sound (len := len) (wr := false) hX m h.shape.roBytes (show PlaceAt F E len false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
  refine Spec.bind (concCells_spec hX (A := fun i => (rgnData s.mem r).get! (o + i)) (len + 1) 0 cs fun i hi => ?_) fun ks hk => ?_
  · have := g2 i hi
    simpa [bytesOf] using this
  · split
    · rename_i bs hb
      obtain ⟨b1, b2⟩ := constBytes_spec ks bs hb
      refine Spec.pure ⟨by rw [b1, hk.1, g1], fun i hi => ?_⟩
      have hi' : i < ks.length := by rw [hk.1, g1]; exact hi
      have := (hk.2 i hi').1
      rw [b2 i hi'] at this
      simpa [Cell.Is] using this
    · exact Spec.fail

/-- A slice in a region is in the region's data. -/
theorem rgn_fit {m : GuestMem} (h : Shaped F m) {r : Rgn} {o n : Nat} (hp : 0 < n) (hf : o + n ≤ Rgn.size F r) : o + n ≤ (rgnData m r).size := by
  cases r with
  | stack => have := h.stackN; show _ ≤ m.stack.data.size; rw [this]; exact hf
  | heap => have := h.heapN; show _ ≤ m.heap.data.size; rw [this]; exact hf
  | input => have := h.inputN; show _ ≤ m.input.data.size; rw [this]; exact hf
  | rodata => show _ ≤ m.rodata.data.size; rw [h.ro]; exact hf
  | ext i => have : o + n ≤ 0 := hf; omega

theorem knownSlice_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (ptr len : UInt64) :
    Spec E (knownSlice F τ ptr len) fun bs => bs.length = len.toNat ∧ readGuestSlice F.P.p.cfg s.mem ptr len = some ⟨bs.toArray⟩ := by
  unfold knownSlice
  split
  · rename_i hz
    subst hz
    exact Spec.pure ⟨rfl, by simp [readGuestSlice, resolveReadSlice]; rfl⟩
  · rename_i hz
    split
    · rename_i r o hr
      obtain ⟨h1, h2⟩ := src_facts hF h.shape h.nregs hr hz
      refine (knownBytes_spec hX h h2).mono fun bs hb => ⟨hb.1, ?_⟩
      unfold readGuestSlice
      rw [h1]
      simp only [beq_iff_eq, hz, if_false]
      congr 1
      have hsz : Rgn.size F r = (rgnData s.mem r).size ∨ len.toNat = 0 := by
        cases r with
        | stack => exact .inl h.shape.stackN.symm
        | heap => exact .inl h.shape.heapN.symm
        | input => exact .inl h.shape.inputN.symm
        | rodata => left; show F.P.ro.size = s.mem.rodata.data.size; rw [h.shape.ro]
        | ext i => right; have : o + len.toNat ≤ 0 := h2; omega
      have hp := ne_zero_pos hz
      have hsz : Rgn.size F r = (rgnData s.mem r).size := by rcases hsz with g | g; exact g; omega
      have hes : ((rgnData s.mem r).extract o (o + len.toNat)).size = len.toNat := by rw [ByteArray.size_extract]; omega
      refine bytes_ext (by rw [hes]; exact hb.1.symm) fun i hi => ?_
      rw [hes] at hi
      rw [Sym.svExtract_get! (by omega) hi, hb.2 i hi, list_get!]
    · exact Spec.fail

theorem knownDescs_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (sp n : UInt64) :
    Spec E (knownDescs F τ sp n) fun D => (n * 16 ≠ 0 → ∃ off, fixedHostOffset F.P.p.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) ∧
      ∃ buf o, resolveReadSlice F.P.p.cfg s.mem sp (n * 16) = some (buf, o) ∧ ∀ i, i < (n * 16).toNat → buf.get! (o + i) = (⟨D.toArray⟩ : ByteArray).get! i := by
  unfold knownDescs
  split
  · rename_i hz
    refine Spec.pure ⟨fun g => absurd hz g, _, _, by rw [hz]; rfl, fun i hi => ?_⟩
    rw [hz] at hi
    exact absurd hi (by simp)
  · rename_i hz
    refine Spec.bind (Spec.except (P := fun q => Sym.descArray F.cx sp n = .ok q) fun q hq => hq) fun q hq => ?_
    obtain ⟨r, o⟩ := q
    dsimp only
    obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
    obtain ⟨g1, g2, g3⟩ := Sym.descArray_sound hG hz hq
    rw [cfg_eq hF] at g1 g3
    rw [shape_size hF] at g2
    refine (knownBytes_spec hX h g2).mono fun D hD => ⟨fun _ => g3, _, _, g1, fun i hi => ?_⟩
    rw [hD.2 i hi, list_get!]

theorem knownSeeds_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) {buf D : ByteArray} {o n : Nat}
    (hD : ∀ i, i < n * 16 → buf.get! (o + i) = D.get! i) : ∀ (k idx : Nat) (acc : ByteArray), idx + k ≤ n →
    Spec E (knownSeeds F τ D k idx acc) fun sd => pdaSeedBytes F.P.p.cfg s.mem buf o k idx acc = some sd := by
  intro k
  induction k with
  | zero => intro idx acc _; exact Spec.pure rfl
  | succ k ih =>
    intro idx acc hk
    have e1 : Sbpf.readU64LE buf (o + idx * 16) = Sbpf.readU64LE D (idx * 16) :=
      readU64LE_congr fun j hj => by rw [Nat.add_assoc]; exact hD _ (by omega)
    have e2 : Sbpf.readU64LE buf (o + idx * 16 + 8) = Sbpf.readU64LE D (idx * 16 + 8) :=
      readU64LE_congr fun j hj => by rw [show o + idx * 16 + 8 + j = o + (idx * 16 + 8 + j) by omega]; exact hD _ (by omega)
    unfold knownSeeds
    refine Spec.guard fun hl => Spec.bind (knownSlice_spec hX hF h _ _) fun b hb => (ih (idx + 1) _ (by omega)).mono fun sd hs => ?_
    rw [pdaSeedBytes]
    simp only [e1, e2]
    rw [if_neg (UInt64.not_lt.mpr hl), hb.2]
    exact hs

/-- What the derivation reads. -/
theorem pdaRead_of {cfg : AgaveConfig} {t : VmState} {n : UInt64} {sd : ByteArray} {pid : List UInt8} {mx : UInt64} (hn : t.getReg 2 = n) (hm : n ≤ mx)
    {buf : ByteArray} {o : Nat} (h1 : resolveReadSlice cfg t.mem (t.getReg 1) (n * 16) = some (buf, o))
    (h2 : pdaSeedBytes cfg t.mem buf o n.toNat 0 ByteArray.empty = some sd) (h3 : readGuestSlice cfg t.mem (t.getReg 3) 32 = some ⟨pid.toArray⟩) :
    pdaRead cfg t mx = some (sd, ⟨pid.toArray⟩) := by
  unfold pdaRead
  rw [hn, if_neg (UInt64.not_lt.mpr hm), h1]
  simp only [h2, h3]
  rfl

theorem desc_ne {n : UInt64} (hn : n ≤ 64) (h : n ≠ 0) : n * 16 ≠ 0 := fun e => by
  have h1 := UInt64.le_iff_toNat_le.mp hn
  have h2 := congrArg UInt64.toNat e
  rw [UInt64.toNat_mul] at h2
  have h3 := ne_zero_pos h
  simp at h1 h2
  omega

theorem desc_len {n : UInt64} (hn : n ≤ 64) : (n * 16).toNat = n.toNat * 16 := by
  have h1 := UInt64.le_iff_toNat_le.mp hn
  rw [UInt64.toNat_mul]
  simp at h1 ⊢
  omega

theorem known_cells {F : FEnv} (h : ByteArray) : ∀ i, (hi : i < ((List.range 32).map fun j => Cell.k (h.get! j)).length) →
    (((List.range 32).map fun j => Cell.k (h.get! j))[i]).Good E F.X.wins (h.get! i) := fun i hi => by
  simp only [List.getElem_map, List.getElem_range]
  exact ⟨rfl, trivial⟩

/-- `SysOkOn.find` with its search named. -/
theorem find_ok {sv : SysvarTable} {cfg : AgaveConfig} (hok : Sym.SysOkOn sysKeys cfg sv 1 {} sys) {t : VmState} (h1 : Contract.Clean t)
    (h2 : Sym.DescsOk cfg t) {sd pid : ByteArray} (h3 : pdaRead cfg t 15 = some (sd, pid)) {k : Nat} {h : ByteArray} (h4 : findAddress sd pid = some (k, h)) (h5 : h.size = 32)
    {u : Nat} (hu : pdaUnits.toNat = u) (h6 : ((u * (k + 1) : Nat) : Int) ≤ t.cu.toInt)
    (h7 : ∃ d off, locateWrite cfg t.mem (t.getReg 4) 32 = some (d, off) ∧ (d.region t.mem).writable = true)
    (h8 : ∃ d off, locateWrite cfg t.mem (t.getReg 5) 1 = some (d, off) ∧ (d.region t.mem).writable = true)
    (h9 : pdaOutsApart cfg t.mem (t.getReg 4) (t.getReg 5) = true) :
    ∃ t', sys SYS_SOL_TRY_FIND_PROGRAM_ADDRESS t = .cont t' ∧ Sym.FindRes cfg t t' (u * (k + 1)) h (255 - k).toUInt8 := by
  subst hu
  unfold findAddress at h4
  exact hok.find (by decide) t h1 h2 sd pid h3 k h h4 h5 h6 h7 h8 h9

/-- `SysOkOn.create` with its hash named. -/
theorem create_ok {sv : SysvarTable} {cfg : AgaveConfig} (hok : Sym.SysOkOn sysKeys cfg sv 1 {} sys) {t : VmState} (h1 : Contract.Clean t)
    {u : Nat} (hu : pdaUnits.toNat = u) (h0 : (u : Int) ≤ t.cu.toInt) (h2 : Sym.DescsOk cfg t) {sd pid : ByteArray} (h3 : pdaRead cfg t 16 = some (sd, pid)) {h : ByteArray}
    (h4 : addressHash sd pid = h) (h5 : h.size = 32) (h6 : ed25519OnCurve h = false)
    (h7 : ∃ d off, locateWrite cfg t.mem (t.getReg 4) 32 = some (d, off) ∧ (d.region t.mem).writable = true) :
    ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧ Sym.SvRes cfg t t' u (t.getReg 4) h 0 ∧
      Contract.Within (Contract.writes cfg t (t.getReg 4) 32) t t' := by
  subst hu
  have e1 : ∀ x, ({} : Crypto).sha256 x = sha256 x := fun _ => by with_reducible rfl
  have e2 : ∀ x, ({} : Crypto).onCurve x = ed25519OnCurve x := fun _ => by with_reducible rfl
  have := hok.create (by decide) t h1 h0 h2 sd pid h3
  simp only [e1, e2] at this
  unfold addressHash at h4
  rw [h4] at this
  exact (this h5).2 h6 h7

/-- ... where it is a point of the curve, and no address. -/
theorem create_no {sv : SysvarTable} {cfg : AgaveConfig} (hok : Sym.SysOkOn sysKeys cfg sv 1 {} sys) {t : VmState} (h1 : Contract.Clean t)
    {u : Nat} (hu : pdaUnits.toNat = u) (h0 : (u : Int) ≤ t.cu.toInt) (h2 : Sym.DescsOk cfg t) {sd pid : ByteArray} (h3 : pdaRead cfg t 16 = some (sd, pid)) {h : ByteArray}
    (h4 : addressHash sd pid = h) (h5 : h.size = 32) (h6 : ed25519OnCurve h = true) :
    ∃ t', sys SYS_SOL_CREATE_PROGRAM_ADDRESS t = .cont t' ∧ Sym.SvRes cfg t t' u (t.getReg 4) ByteArray.empty 1 ∧
      Contract.Within (Contract.writes cfg t (t.getReg 4) 0) t t' := by
  subst hu
  have e1 : ∀ x, ({} : Crypto).sha256 x = sha256 x := fun _ => by with_reducible rfl
  have e2 : ∀ x, ({} : Crypto).onCurve x = ed25519OnCurve x := fun _ => by with_reducible rfl
  have := hok.create (by decide) t h1 h0 h2 sd pid h3
  simp only [e1, e2] at this
  unfold addressHash at h4
  rw [h4] at this
  exact (this h5).1 h6

theorem findAt_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ5 : XSt} (h : Sim F E c0 τ5 s) (hch : charge E τ5 = charge E τ) {sp : UInt64} {n : UInt64} {pp : UInt64} {out : UInt64} {bp : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hr5 : s.getReg 5 = bp) (hi : At F s (.callSyscall SYS_SOL_TRY_FIND_PROGRAM_ADDRESS)) :
    Spec E (findAt F τ5 sp n pp out bp) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have h5 := h
  unfold findAt
  generalize hu : pdaUnits.toNat = u
  refine Spec.guard fun hn => ?_
  have hn16 : n ≤ 16 := UInt64.le_trans hn (by decide)
  refine Spec.bind (knownDescs_spec hX hF h5 sp n) fun D hD => ?_
  obtain ⟨hal, buf, o0, hres, hDb⟩ := hD
  rw [desc_len (UInt64.le_trans hn16 (by decide))] at hDb
  refine Spec.bind (knownSeeds_spec hX hF h5 hDb n.toNat 0 _ (by omega)) fun sd hsd => ?_
  refine Spec.bind (knownSlice_spec hX hF h5 pp 32) fun pid hpid => ?_
  generalize hfind : findAddress sd ⟨pid.toArray⟩ = fr
  split
  · rename_i k hh
    split
    · rename_i r o hreg
      split
      · rename_i r' o' hreg'
        refine Spec.guard fun hov => ?_
        obtain ⟨hsz, hap⟩ := hov
        refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 ((List.range 32).map fun j => .k (hh.get! j)) (τ5.charged (u * (k + 1))) = .ok τ6)
          fun _ hcs => hcs) fun τ6 hτ6 => ?_
        refine Spec.bind (Spec.except (P := fun τ7 => writeCells F (.flat r' o') 0 [.k (255 - k).toUInt8] τ6 = .ok τ7) fun _ hcs => hcs) fun τ7 hτ7 => Spec.pure fun hch => ?_
        obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
        obtain ⟨hdr', hloc', hwr', hfitD'⟩ := dst_facts hF h.shape h.nregs hreg'
        obtain ⟨Mc, m⟩ := h5.mem
        have m0 : MemRel F E (τ5.charged (u * (k + 1))) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
        have hpd : PlaceAt F E 32 true r o (.flat r o) := ⟨rfl, rfl⟩
        have hpd' : PlaceAt F E 1 true r' o' (.flat r' o') := ⟨rfl, rfl⟩
        have hbcell : ∀ i, (hi : i < [Cell.k (255 - k).toUInt8].length) → ([Cell.k (255 - k).toUInt8][i]).Good E F.X.wins ((255 - k).toUInt8) := fun i hi => by
          have : i = 0 := by simpa using hi
          subst this; exact ⟨rfl, trivial⟩
        have sr1 := writeCells_same _ _ _ hτ6
        have sr2 := writeCells_same _ _ _ hτ7
        have sr : SameRest (τ5.charged (u * (k + 1))) τ7 := ⟨sr2.pc.trans sr1.pc, sr2.regs.trans sr1.regs, sr2.frames.trans sr1.frames, sr2.stk0.trans sr1.stk0,
          sr2.used.trans sr1.used, sr2.hops.trans sr1.hops, sr2.calls.trans sr1.calls, sr2.ret.1.trans sr1.ret.1, sr2.ret.2.trans sr1.ret.2⟩
        rw [charge_sys sr] at hch
        obtain ⟨hpos, hroom, hclean⟩ := room h5 hch
        have e1 : (Contract.args s).getReg 1 = sp := hr1
        have e2 : (Contract.args s).getReg 2 = n := hr2
        have e3 : (Contract.args s).getReg 3 = pp := hr3
        have e4 : (Contract.args s).getReg 4 = out := hr4
        have e5 : (Contract.args s).getReg 5 = bp := hr5
        obtain ⟨t', hcall, heq, hcu, tm, htm, hw1, ⟨d1, f1, hl1, hb1⟩, hw2, ⟨d2, f2, hl2, hb2⟩⟩ := find_ok hok (t := Contract.args s) hclean
          (fun g => by rw [e1, e2]; rw [e2] at g; exact hal (desc_ne (UInt64.le_trans hn16 (by decide)) g))
          (pdaRead_of e2 hn (by rw [e1]; exact hres) hsd (by rw [e3]; exact hpid.2)) hfind hsz hu hroom
          (by rw [e4]; exact ⟨_, _, hloc, hwr⟩) (by rw [e5]; exact ⟨_, _, hloc', hwr'⟩)
          (by
            rw [e4, e5]
            unfold pdaOutsApart
            rw [show (Contract.args s).mem = s.mem from rfl, hloc, hloc']
            simpa using hap)
        rw [e4] at hw1 hl1
        rw [e5] at hw2 hl2
        rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hl1
        cases hl1
        have hstm : Shaped F tm.mem := Shaped.within (t := Contract.args s) h.shape hw1
        obtain ⟨-, hloc2, -, -⟩ := dst_facts (s := tm) hF hstm (by rw [htm]; exact h.nregs) hreg'
        rw [hloc2] at hl2
        cases hl2
        obtain ⟨⟨Mc1, m1⟩, -⟩ := write_mem hX hF hpd (by simp) (known_cells hh) m0 hτ6 (B' := bytesOf tm.mem) (fun r2 j => by
          have := written (t := Contract.args s) (b := fun i => hh.get! i) hw1 hdr hloc (fun j hj => hb1 j hj) r2 j
          rw [show (32 : UInt64).toNat = 32 from rfl] at this
          exact this)
        obtain ⟨m2, -⟩ := write_mem hX hF hpd' (by simp) hbcell m1 hτ7 (B' := bytesOf t'.mem) (fun r2 j => by
          have := written (b := fun _ => (255 - k).toUInt8) hw2 hdr' hloc2 (fun j hj => by
            have : j = 0 := by have : j < 1 := hj; omega
            subst this; exact hb2) r2 j
          rw [show (1 : UInt64).toNat = 1 from rfl] at this
          exact this)
        exact Goes.call hi hpos hcall (sys_sim h5 (by omega) heq hcu (hstm.within hw2) sr m2) (by rw [charge_sys sr]; omega)
      · exact Spec.fail
    · exact Spec.fail
  · exact Spec.fail

theorem sysFind_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_TRY_FIND_PROGRAM_ADDRESS)) :
    Spec E (sysFind F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysFind
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc =>
    Spec.bind (pin_spec hX hc.2.1 4) fun d hd => Spec.bind (pin_spec hX hd.2.1 5) fun e he => ?_
  exact findAt_spec hX hF hS he.2.1 (by rw [he.2.2.1, hd.2.2.1, hc.2.2.1, hb.2.2.1, ha.2.2.1]) ha.1 hb.1 hc.1 hd.1 he.1 hi

theorem onCurve32_spec {h : ByteArray} (hc : onCurve32 h = true) : h.size = 32 ∧ ed25519OnCurve h = true := by
  unfold onCurve32 at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc

theorem createTo_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ4 : XSt} (h : Sim F E c0 τ4 s) (hch : charge E τ4 = charge E τ) {sp n pp out : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS))
    (hn : n ≤ 16) (hal : n * 16 ≠ 0 → ∃ off, fixedHostOffset F.P.p.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) {buf : ByteArray} {o0 : Nat}
    (hres : resolveReadSlice F.P.p.cfg s.mem sp (n * 16) = some (buf, o0)) {sd : ByteArray} (hsd : pdaSeedBytes F.P.p.cfg s.mem buf o0 n.toNat 0 ByteArray.empty = some sd)
    {pid : List UInt8} (hpid : readGuestSlice F.P.p.cfg s.mem pp 32 = some ⟨pid.toArray⟩) {hh : ByteArray} (hhh : addressHash sd ⟨pid.toArray⟩ = hh) :
    Spec E (createTo F τ4 hh out) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have h4 := h
  unfold createTo
  generalize hu : pdaUnits.toNat = u
  cases hcv : onCurve32 hh with
  | true =>
    rw [if_pos rfl]
    have hno := onCurve32_spec hcv
    refine Spec.pure fun hch => ?_
    have hch : ((charge E τ4 + 1 + u : Nat) : Int) ≤ c0 := by rw [← charge_sys (cost := u) (same_refl _)]; exact hch
    obtain ⟨hpos, hroom, hclean⟩ := room h4 hch
    have e1 : (Contract.args s).getReg 1 = sp := hr1
    have e2 : (Contract.args s).getReg 2 = n := hr2
    have e3 : (Contract.args s).getReg 3 = pp := hr3
    obtain ⟨t', hcall, ⟨heq, hcu, -⟩, hw⟩ := create_no hok (t := Contract.args s) hclean hu hroom
      (fun g => by rw [e1, e2]; rw [e2] at g; exact hal (desc_ne (UInt64.le_trans hn (by decide)) g))
      (pdaRead_of e2 hn (by rw [e1]; exact hres) hsd (by rw [e3]; exact hpid)) hhh hno.1 hno.2
    have hb : bytesOf t'.mem = bytesOf s.mem := by
      funext r j
      by_cases hr : r = .rodata
      · subst hr; simp only [bytesOf, rgnData, hw.rodata]; rfl
      · exact Sym.within_frame (dr := .stack) (dO := 0) hw (fun hn => absurd rfl hn) (by decide) hr j (.inl rfl)
    have hce : charge E ((τ4.charged u).put 0 (.k 1)) = charge E τ4 + 1 + u := charge_sys (same_refl _)
    refine Goes.call hi hpos hcall ?_ (by rw [hce]; omega)
    exact sys_simR h4 (by omega) (by rw [heq]) hcu (Shaped.within (t := Contract.args s) h.shape hw) (same_refl _) (by rw [hb]; exact memRel_charged h4)
      (rt := τ4.ret) (rp := τ4.retPid) (by rw [heq]; exact fun cs hc => (RetIs.same (τ := τ4.charged u) h4.ret (same_refl _)) cs hc)
  | false =>
  rw [if_neg Bool.false_ne_true]
  split
  · rename_i r o hreg
    refine Spec.guard fun hov => ?_
    obtain ⟨hsz, hcv⟩ := hov
    refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 ((List.range 32).map fun j => .k (hh.get! j)) (τ4.charged u) = .ok τ6)
      fun _ hcs => hcs) fun τ6 hτ6 => Spec.pure fun hch => ?_
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
    obtain ⟨Mc, m⟩ := h4.mem
    have m0 : MemRel F E (τ4.charged u) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    have hpd : PlaceAt F E 32 true r o (.flat r o) := ⟨rfl, rfl⟩
    have sr := writeCells_same _ _ _ hτ6
    rw [charge_sys sr] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h4 hch
    have e1 : (Contract.args s).getReg 1 = sp := hr1
    have e2 : (Contract.args s).getReg 2 = n := hr2
    have e3 : (Contract.args s).getReg 3 = pp := hr3
    have e4 : (Contract.args s).getReg 4 = out := hr4
    obtain ⟨t', hcall, ⟨heq, hcu, hset⟩, hw⟩ := create_ok hok (t := Contract.args s) hclean hu hroom
      (fun g => by rw [e1, e2]; rw [e2] at g; exact hal (desc_ne (UInt64.le_trans hn (by decide)) g))
      (pdaRead_of e2 hn (by rw [e1]; exact hres) hsd (by rw [e3]; exact hpid)) hhh hsz hcv
      (by rw [e4]; exact ⟨_, _, hloc, hwr⟩)
    obtain ⟨rid, off, hloc', hbytes⟩ := hset (by rw [hsz]; decide)
    rw [hsz] at hloc' hbytes
    rw [e4] at hloc' hw
    rw [show (Contract.args s).mem = s.mem from rfl, show ((32 : Nat).toUInt64) = 32 from rfl, hloc] at hloc'
    cases hloc'
    obtain ⟨m1, -⟩ := write_mem hX hF hpd (by simp) (known_cells hh) m0 hτ6 (B' := bytesOf t'.mem) (fun r2 j => by
      have := written (t := Contract.args s) (b := fun i => hh.get! i) hw hdr hloc (fun j hj => hbytes j hj) r2 j
      rw [show (32 : UInt64).toNat = 32 from rfl] at this
      exact this)
    exact Goes.call hi hpos hcall (sys_sim h4 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)
  · exact Spec.fail

theorem createAt_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ4 : XSt} (h : Sim F E c0 τ4 s) (hch : charge E τ4 = charge E τ) {sp : UInt64} {n : UInt64} {pp : UInt64} {out : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS)) :
    Spec E (createAt F τ4 sp n pp out) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  have h4 := h
  unfold createAt
  refine Spec.guard fun hn => ?_
  refine Spec.bind (knownDescs_spec hX hF h4 sp n) fun D hD => ?_
  obtain ⟨hal, buf, o0, hres, hDb⟩ := hD
  rw [desc_len (UInt64.le_trans hn (by decide))] at hDb
  refine Spec.bind (knownSeeds_spec hX hF h4 hDb n.toNat 0 _ (by omega)) fun sd hsd => ?_
  exact Spec.bind (knownSlice_spec hX hF h4 pp 32) fun pid hpid => createTo_spec hX hF hS h hch hr1 hr2 hr3 hr4 hi hn hal hres hsd hpid.2 rfl

theorem sysCreate_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS)) :
    Spec E (sysCreate F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysCreate
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc =>
    Spec.bind (pin_spec hX hc.2.1 4) fun d hd => ?_
  exact createAt_spec hX hF hS hd.2.1 (by rw [hd.2.2.1, hc.2.2.1, hb.2.2.1, ha.2.2.1]) ha.1 hb.1 hc.1 hd.1 hi

end

end Trjitt.Decompile.FissionCert
