import Trjitt.Decompile.FissionTapeSys

/-!
# Address derivation

Where the seeds, the program and the results lie is constant under the tape's guards. What the seeds hold is constant
too, and then the checker derives the address as the handler does; or the tape has a derivation of its own
(`CallSpec.derive`) whose words are the same expressions, and the address and its bump are that one's
values: `derived_spec`.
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

/-! ## Derivations of the tape -/

theorem wordsBytes_size (ws : Array UInt64) : (wordsBytes ws).size = 8 * ws.size := by
  show (Array.ofFn _).size = _
  simp

theorem wordsBytes_get (ws : Array UInt64) {i : Nat} (h : i < 8 * ws.size) : (wordsBytes ws).get! i = byteOf (ws.getD (i / 8) 0) (i % 8) := by
  rw [Contract.get!_eq]
  show ((Array.ofFn (n := 8 * ws.size) fun i => byteOf (ws.getD (i.val / 8) 0) (i.val % 8))[i]?).getD 0 = _
  rw [Array.getElem?_eq_getElem (by simpa using h)]
  simp

theorem hashWords_get (h : ByteArray) {q : Nat} (hq : q < 32) : byteOf ((hashWords h).getD (q / 8) 0) (q % 8) = h.get! q := by
  have e : (hashWords h).getD (q / 8) 0 = readM (fun j => h.get! j) (8 * (q / 8)) .b8 := by
    unfold hashWords
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega)]
    simp
  rw [e, readM_is _ _ _ _ (by omega), if_pos (by show q % 8 < 8; omega)]
  show h.get! (8 * (q / 8) + q % 8) = _
  rw [show 8 * (q / 8) + q % 8 = q by omega]

theorem sliceCells_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (ptr len : UInt64) :
    Spec E (sliceCells F τ ptr len) fun cs => cs.length = len.toNat ∧ ∃ b, readGuestSlice F.P.p.cfg s.mem ptr len = some b ∧ b.size = cs.length ∧ Says E F b.get! 0 cs := by
  unfold sliceCells
  split
  · rename_i hz
    subst hz
    exact Spec.pure ⟨rfl, ByteArray.empty, by simp [readGuestSlice, resolveReadSlice], rfl, fun i hi => absurd hi (by simp)⟩
  · rename_i hz
    split
    · rename_i r o hr
      obtain ⟨h1, h2⟩ := src_facts hF h.shape h.nregs hr hz
      have hsz := rgn_fit h.shape (ne_zero_pos hz) h2
      refine Spec.except fun cs hcs => ?_
      obtain ⟨Mc, m⟩ := h.mem
      obtain ⟨g1, g2⟩ := readCells_sound (len := len.toNat) (wr := false) hX m h.shape.roBytes (show PlaceAt F E _ false r o (.flat r o) from ⟨rfl, rfl⟩) h2 _ 0 cs (by omega) hcs
      refine ⟨g1, (rgnData s.mem r).extract o (o + len.toNat), ?_, by rw [ByteArray.size_extract, g1]; omega, fun i hi => ?_⟩
      · unfold readGuestSlice
        rw [h1]
        simp [hz]
      · rw [Nat.zero_add, Sym.svExtract_get! hsz (by omega)]
        simpa [bytesOf] using g2 i hi
    · exact Spec.fail

theorem get!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) : (a ++ b).get! i = a.get! i := by
  rw [Contract.get!_eq, Contract.get!_eq, ByteArray.data_append, Array.getElem?_append_left h]

theorem get!_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) : (a ++ b).get! i = b.get! (i - a.size) := by
  rw [Contract.get!_eq, Contract.get!_eq, ByteArray.data_append, Array.getElem?_append_right h]
  rfl

/-- Two runs of cells one after the other. -/
theorem Says.append {a b : ByteArray} {cs ds : List Cell} (ha : Says E F a.get! 0 cs) (hs : a.size = cs.length) (hb : Says E F b.get! 0 ds) :
    Says E F (a ++ b).get! 0 (cs ++ ds) := fun i hi => by
  rw [Nat.zero_add]
  by_cases g : i < cs.length
  · rw [List.getElem_append_left g, get!_append_left (by omega)]
    have := ha i g
    rwa [Nat.zero_add] at this
  · rw [List.getElem_append_right (by omega), get!_append_right (by omega), hs]
    have := hb (i - cs.length) (by simp only [List.length_append] at hi; omega)
    rwa [Nat.zero_add] at this

theorem seedCells_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) {buf D : ByteArray} {o n : Nat}
    (hD : ∀ i, i < n * 16 → buf.get! (o + i) = D.get! i) : ∀ (k idx : Nat), idx + k ≤ n →
    Spec E (seedCells F τ D k idx) fun cs => ∃ sd : ByteArray, sd.size = cs.length ∧ Says E F sd.get! 0 cs ∧
      ∀ acc, pdaSeedBytes F.P.p.cfg s.mem buf o k idx acc = some (acc ++ sd) := by
  intro k
  induction k with
  | zero => intro idx _; exact Spec.pure ⟨ByteArray.empty, rfl, fun i hi => absurd hi (by simp), fun acc => by simp [pdaSeedBytes]⟩
  | succ k ih =>
    intro idx hk
    have e1 : Sbpf.readU64LE buf (o + idx * 16) = Sbpf.readU64LE D (idx * 16) :=
      readU64LE_congr fun j hj => by rw [Nat.add_assoc]; exact hD _ (by omega)
    have e2 : Sbpf.readU64LE buf (o + idx * 16 + 8) = Sbpf.readU64LE D (idx * 16 + 8) :=
      readU64LE_congr fun j hj => by rw [show o + idx * 16 + 8 + j = o + (idx * 16 + 8 + j) by omega]; exact hD _ (by omega)
    unfold seedCells
    refine Spec.guard fun hl => Spec.bind (sliceCells_spec hX hF h _ _) fun cs hcs => Spec.bind (ih (idx + 1) (by omega)) fun ds hds => Spec.pure ?_
    obtain ⟨-, b, hb, hbs, hbc⟩ := hcs
    obtain ⟨sd, hs, hsc, hr⟩ := hds
    refine ⟨b ++ sd, by rw [ByteArray.size_append, List.length_append, hbs, hs], hbc.append hbs hsc, fun acc => ?_⟩
    rw [pdaSeedBytes]
    simp only [e1, e2]
    rw [if_neg (UInt64.not_lt.mpr hl), hb]
    simp only [hr, ByteArray.append_assoc]

theorem wordsOf_spec (hX : XOk E F.X δ) {A : Nat → UInt8} : ∀ (n k : Nat) (cs : List Cell), Says E F A k cs →
    Spec E (wordsOf F n cs) fun ws => cs.length ≤ 8 * ws.length ∧ ∀ i, i < cs.length → byteOf ((ws.map (Atom.val E)).getD (i / 8) 0) (i % 8) = A (k + i) := by
  intro n
  induction n with
  | zero => intro k cs _; exact Spec.fail
  | succ n ih =>
    intro k cs h
    cases cs with
    | nil => exact Spec.pure ⟨by simp, fun i hi => absurd hi (by simp)⟩
    | cons c cs =>
      unfold wordsOf
      generalize c :: cs = l at h ⊢
      refine Spec.bind ((h.take 8).word hX (by simp only [List.length_take]; omega)) fun x hx => Spec.bind (ih (k + 8) _ (h.drop 8)) fun ws hws => Spec.pure ?_
      simp only [List.length_take, List.length_drop] at hx hws
      refine ⟨by simp only [List.length_cons]; omega, fun i hi => ?_⟩
      by_cases g : i < 8
      · rw [show i / 8 = 0 by omega, show i % 8 = i by omega]
        have := hx i g
        rw [if_pos (by omega)] at this
        simpa using this
      · have := hws.2 (i - 8) (by omega)
        rw [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega, show k + i = k + 8 + (i - 8) by omega]
        simpa using this

/-- What derivation `j` of the tape came to, for the seeds `sd` and the program `p`. -/
structure Answer (E : World) (X : XEnv) (find : Bool) (sd p : ByteArray) (j k : Nat) (h : ByteArray) : Prop where
  size : h.size = 32
  is : if find = true then findAddress sd p = some (k, h) else addressHash sd p = h ∧ ed25519OnCurve h = false
  bump : find = true → E.T.getD X.calls[j]!.at' 0 = (255 - k).toUInt64
  units : find = true → E.T.getD (X.calls[j]!.at' + 5) 0 = (pdaUnits.toNat * (k + 1)).toUInt64 ∧ k < 255
  addr : ∀ q, q < 32 → byteOf (E.T.getD (X.calls[j]!.at' + 1 + q / 8) 0) (q % 8) = h.get! q

theorem findDerive_some {X : XEnv} {find : Bool} {n : Nat} {ws : List Atom} {j : Nat} (h : findDerive X find n ws = some j) :
    j < X.calls.size ∧ X.calls[j]!.spec.derive = some (find, n) ∧ X.calls[j]!.ins.toList = ws := by
  unfold findDerive at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [decide_eq_true_eq] at h1
  exact ⟨List.mem_range.mp h2, h1.1, h1.2⟩

theorem derived_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) {buf D : ByteArray} {o n : Nat}
    (hD : ∀ i, i < n * 16 → buf.get! (o + i) = D.get! i) (find : Bool) {pid : List Cell} {p : ByteArray} (hp : p.size = 32) (hpl : pid.length = 32) (hpc : Says E F p.get! 0 pid) :
    Spec E (derived F τ find D n pid) fun r => ∀ j, r = some j → ∃ sd k h, pdaSeedBytes F.P.p.cfg s.mem buf o n 0 ByteArray.empty = some sd ∧ Answer E F.X find sd p j k h := by
  unfold derived
  refine Spec.ite (fun _ => ?_) fun _ => Spec.pure fun j hj => by cases hj
  refine Spec.bind (seedCells_spec hX hF h hD n 0 (by omega)) fun cs hcs => ?_
  obtain ⟨sd, hs, hsc, hr⟩ := hcs
  refine Spec.bind (wordsOf_spec hX _ 0 _ (hsc.append hs hpc)) fun ws hws => Spec.pure fun j hj => ?_
  obtain ⟨j1, j2, j3⟩ := findDerive_some hj
  obtain ⟨k, b, aw, d1, d2, d3, d4⟩ := hX.derives j j1 _ _ j2
  have hins : (F.X.calls[j]!.ins.map (Atom.val E)) = (ws.map (Atom.val E)).toArray := by rw [← j3]; apply Array.ext'; simp
  rw [hins] at d1
  have hlen : cs.length + 32 ≤ 8 * ws.length := by have := hws.1; simp only [List.length_append, hpl] at this; exact this
  have hget : ∀ i, i < cs.length + 32 → (wordsBytes (ws.map (Atom.val E)).toArray).get! i = (sd ++ p).get! i := fun i hi => by
    rw [wordsBytes_get _ (by simp; omega)]
    have := hws.2 i (by simp only [List.length_append, hpl]; exact hi)
    rw [Nat.zero_add] at this
    rw [← this]
    simp [List.getD_eq_getElem?_getD]
  have hsz : (wordsBytes (ws.map (Atom.val E)).toArray).size = 8 * ws.length := by rw [wordsBytes_size]; simp
  have e1 : (wordsBytes (ws.map (Atom.val E)).toArray).extract 0 cs.length = sd := by
    refine bytes_ext (by rw [ByteArray.size_extract, hsz, hs]; omega) fun i hi => ?_
    rw [ByteArray.size_extract, hsz] at hi
    have := Sym.svExtract_get! (b := wordsBytes (ws.map (Atom.val E)).toArray) (a := 0) (n := cs.length) (i := i) (by rw [hsz]; omega) (by omega)
    rw [Nat.zero_add, Nat.zero_add] at this
    rw [this, hget i (by omega), get!_append_left (by omega)]
  have e2 : (wordsBytes (ws.map (Atom.val E)).toArray).extract cs.length (cs.length + 32) = p := by
    refine bytes_ext (by rw [ByteArray.size_extract, hsz, hp]; omega) fun i hi => ?_
    rw [ByteArray.size_extract, hsz] at hi
    rw [Sym.svExtract_get! (by rw [hsz]; omega) (by omega), hget _ (by omega), get!_append_right (by omega), hs]
    congr 1
    omega
  refine ⟨sd, ?_⟩
  have hsd : pdaSeedBytes F.P.p.cfg s.mem buf o n 0 ByteArray.empty = some sd := by rw [hr]; simp
  have haddr : ∀ {h : ByteArray}, aw = hashWords h → ∀ q, q < 32 → byteOf (E.T.getD (F.X.calls[j]!.at' + 1 + q / 8) 0) (q % 8) = h.get! q := fun he q hq => by
    rw [d3 _ (by omega), he, hashWords_get _ hq]
  unfold deriveWords at d1
  dsimp only at d1
  rw [e1, e2] at d1
  cases find with
  | true =>
    simp only [if_true] at d1
    split at d1
    · rename_i k' hh hf
      split at d1
      · rename_i hc
        cases d1
        exact ⟨k', hh, hsd, hc.1, by simpa using hf, fun _ => d2, fun _ => ⟨d4, hc.2⟩, haddr rfl⟩
      · cases d1
    · cases d1
  | false =>
    simp only [Bool.false_eq_true, if_false] at d1
    split at d1
    · rename_i hc
      cases d1
      exact ⟨0, _, hsd, hc.1, by simpa using hc.2, fun h => (by cases h), fun h => (by cases h), haddr rfl⟩
    · cases d1

theorem rawCells_spec (hX : XOk E F.X δ) : ∀ (n i : Nat), Spec E (rawCells F n i) fun cs => cs.length = 8 * n ∧
    ∀ q, (hq : q < cs.length) → cs[q].Good E F.X.wins (byteOf (E.T.getD (i + q / 8) 0) (q % 8)) := by
  intro n
  induction n with
  | zero => intro i; exact Spec.pure ⟨rfl, fun q hq => absurd hq (by simp)⟩
  | succ n ih =>
    intro i
    unfold rawCells
    refine Spec.bind (node_spec _) fun x hx => Spec.bind Spec.table fun t ok => Spec.bind (ih (i + 1)) fun l hl => Spec.pure ⟨by simp [hl.1]; omega, fun q hq => ?_⟩
    simp only [Node.val] at hx
    by_cases g : q < 8
    · rw [List.getElem_append_left (by simpa using g), show q / 8 = 0 by omega, show q % 8 = q by omega, Nat.add_zero, ← hx]
      simp only [List.getElem_map, List.getElem_range]
      exact storeCell_spec hX.wins ok x g
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range] at hq
      have := hl.2 (q - 8) (by omega)
      rw [show i + 1 + (q - 8) / 8 = i + q / 8 by omega, show (q - 8) % 8 = q % 8 by omega] at this
      simpa using this

/-- The cells of the address that derivation `j` gave. -/
theorem addrCells_spec (hX : XOk E F.X δ) {find : Bool} {sd p h : ByteArray} {j k : Nat} (ha : Answer E F.X find sd p j k h) :
    Spec E (rawCells F 4 (F.X.calls[j]!.at' + 1)) fun cs => cs.length = 32 ∧ ∀ q, (hq : q < cs.length) → cs[q].Good E F.X.wins (h.get! q) :=
  (rawCells_spec hX 4 _).mono fun cs hcs => ⟨hcs.1, fun q hq => by have := hcs.2 q hq; rw [ha.addr q (by have := hcs.1; omega)] at this; exact this⟩

/-! ## The system calls -/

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

/-- Units that are values, charged beside a cost that is known. -/
theorem charge_more {cost : Nat} {τ1 : XSt} (sr : SameRest (τ.charged cost) τ1) (more : List Atom) :
    charge E { τ1.put 0 (.k 0) with calls := more ++ τ1.calls } = charge E τ + 1 + (cost + (more.map fun c => (c.val E).toNat).sum) := by
  simp only [charge, XSt.put, sr.used, sr.hops, sr.calls, XSt.charged, List.map_append, List.sum_append]
  omega

theorem sys_more (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {cost total : Nat} {more : List Atom} (ht : cost + (more.map fun c => (c.val E).toNat).sum = total) {t' : VmState}
    (heq : t' = { Contract.args s with regs := (Contract.args s).regs.set! 0 0, cu := t'.cu, mem := t'.mem })
    (hcu : t'.cu.toInt = (Contract.args s).cu.toInt - total) (hshape : Shaped F t'.mem) {τ1 : XSt} (sr : SameRest (τ.charged cost) τ1)
    (hm : ∃ Mc, MemRel F E τ1 (bytesOf t'.mem) Mc) : Sim F E c0 { τ1.put 0 (.k 0) with calls := more ++ τ1.calls } t' := by
  have g := sys_sim (τ1 := { τ1 with used := τ.used + 1 + total }) h hc heq hcu hshape ⟨sr.pc, sr.regs, sr.frames, sr.stk0, rfl, sr.hops, sr.calls, sr.ret⟩
    (by obtain ⟨Mc, m⟩ := hm; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩)
  have e := g.cu
  rw [charge_sys (τ := τ) (τ1 := { τ1 with used := τ.used + 1 + total }) (cost := total) ⟨sr.pc, sr.regs, sr.frames, sr.stk0, rfl, sr.hops, sr.calls, sr.ret⟩] at e
  exact { pc := g.pc, nregs := g.nregs, nsym := g.nsym, regs := g.regs, nframes := g.nframes, frames := g.frames, shape := g.shape
          cu := by rw [charge_more sr, ht]; exact e
          mem := by obtain ⟨Mc, m⟩ := g.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
          ret := g.ret }

/-- A search that finds the address `hh` at the bump `255 - k`, for whatever cells say these. -/
theorem putFound_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ5 : XSt} (h : Sim F E c0 τ5 s) (hch : charge E τ5 = charge E τ) {sp : UInt64} {n : UInt64} {pp : UInt64} {out : UInt64} {bp : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hr5 : s.getReg 5 = bp) (hi : At F s (.callSyscall SYS_SOL_TRY_FIND_PROGRAM_ADDRESS))
    (hn : n ≤ 15) (hal : n * 16 ≠ 0 → ∃ off, fixedHostOffset F.P.p.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) {buf : ByteArray} {o0 : Nat}
    (hres : resolveReadSlice F.P.p.cfg s.mem sp (n * 16) = some (buf, o0)) {sd : ByteArray} (hsd : pdaSeedBytes F.P.p.cfg s.mem buf o0 n.toNat 0 ByteArray.empty = some sd)
    {pid : List UInt8} (hpid : readGuestSlice F.P.p.cfg s.mem pp 32 = some ⟨pid.toArray⟩) {k : Nat} {hh : ByteArray} (hfind : findAddress sd ⟨pid.toArray⟩ = some (k, hh)) (hsz : hh.size = 32)
    {cost : Nat} {more : List Atom} (hcost : cost + (more.map fun c => (c.val E).toNat).sum = pdaUnits.toNat * (k + 1)) {addr : List Cell} {bump : Cell} (hal2 : addr.length = 32)
    (hac : ∀ i, (hi : i < addr.length) → addr[i].Good E F.X.wins (hh.get! i)) (hbc : bump.Good E F.X.wins (255 - k).toUInt8) :
    Spec E (putFound F τ5 out bp cost more addr bump) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have h5 := h
  have hn16 : n ≤ 16 := UInt64.le_trans hn (by decide)
  unfold putFound
  generalize hu : pdaUnits.toNat = u at hcost
  split
  · rename_i r o hreg
    split
    · rename_i r' o' hreg'
      refine Spec.guard fun hap => ?_
      refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 addr (τ5.charged cost) = .ok τ6) fun _ hcs => hcs) fun τ6 hτ6 => ?_
      refine Spec.bind (Spec.except (P := fun τ7 => writeCells F (.flat r' o') 0 [bump] τ6 = .ok τ7) fun _ hcs => hcs) fun τ7 hτ7 => Spec.pure fun hch => ?_
      obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
      obtain ⟨hdr', hloc', hwr', hfitD'⟩ := dst_facts hF h.shape h.nregs hreg'
      obtain ⟨Mc, m⟩ := h5.mem
      have m0 : MemRel F E (τ5.charged cost) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
      have hpd : PlaceAt F E 32 true r o (.flat r o) := ⟨rfl, rfl⟩
      have hpd' : PlaceAt F E 1 true r' o' (.flat r' o') := ⟨rfl, rfl⟩
      have hbcell : ∀ i, (hi : i < [bump].length) → ([bump][i]).Good E F.X.wins ((255 - k).toUInt8) := fun i hi => by
        have : i = 0 := by simpa using hi
        subst this; exact hbc
      have sr1 := writeCells_same _ _ _ hτ6
      have sr2 := writeCells_same _ _ _ hτ7
      have sr : SameRest (τ5.charged cost) τ7 := ⟨sr2.pc.trans sr1.pc, sr2.regs.trans sr1.regs, sr2.frames.trans sr1.frames, sr2.stk0.trans sr1.stk0,
        sr2.used.trans sr1.used, sr2.hops.trans sr1.hops, sr2.calls.trans sr1.calls, sr2.ret.1.trans sr1.ret.1, sr2.ret.2.trans sr1.ret.2⟩
      rw [charge_more sr, hcost] at hch
      obtain ⟨hpos, hroom, hclean⟩ := room h5 hch
      have e1 : (Contract.args s).getReg 1 = sp := hr1
      have e2 : (Contract.args s).getReg 2 = n := hr2
      have e3 : (Contract.args s).getReg 3 = pp := hr3
      have e4 : (Contract.args s).getReg 4 = out := hr4
      have e5 : (Contract.args s).getReg 5 = bp := hr5
      obtain ⟨t', hcall, heq, hcu, tm, htm, hw1, ⟨d1, f1, hl1, hb1⟩, hw2, ⟨d2, f2, hl2, hb2⟩⟩ := find_ok hok (t := Contract.args s) hclean
        (fun g => by rw [e1, e2]; rw [e2] at g; exact hal (desc_ne (UInt64.le_trans hn16 (by decide)) g))
        (pdaRead_of e2 hn (by rw [e1]; exact hres) hsd (by rw [e3]; exact hpid)) hfind hsz hu hroom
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
      obtain ⟨⟨Mc1, m1⟩, -⟩ := write_mem hX hF hpd hal2 hac m0 hτ6 (B' := bytesOf tm.mem) (fun r2 j => by
        have := written (t := Contract.args s) (b := fun i => hh.get! i) hw1 hdr hloc (fun j hj => hb1 j hj) r2 j
        rw [show (32 : UInt64).toNat = 32 from rfl] at this
        exact this)
      obtain ⟨m2, -⟩ := write_mem hX hF hpd' (by simp) hbcell m1 hτ7 (B' := bytesOf t'.mem) (fun r2 j => by
        have := written (b := fun _ => (255 - k).toUInt8) hw2 hdr' hloc2 (fun j hj => by
          have : j = 0 := by have : j < 1 := hj; omega
          subst this; exact hb2) r2 j
        rw [show (1 : UInt64).toNat = 1 from rfl] at this
        exact this)
      exact Goes.call hi hpos hcall (sys_more h5 (by omega) hcost heq hcu (hstm.within hw2) sr m2) (by rw [charge_more sr]; omega)
    · exact Spec.fail
  · exact Spec.fail

theorem byteOf_nat (n : Nat) : byteOf n.toUInt64 0 = n.toUInt8 := by
  unfold byteOf
  apply UInt8.toNat.inj
  simp [Nat.mod_mod_of_dvd]

theorem list_of_bytes (b : ByteArray) : (⟨b.data.toList.toArray⟩ : ByteArray) = b := by simp

theorem findAt_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ5 : XSt} (h : Sim F E c0 τ5 s) (hch : charge E τ5 = charge E τ) {sp : UInt64} {n : UInt64} {pp : UInt64} {out : UInt64} {bp : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hr5 : s.getReg 5 = bp) (hi : At F s (.callSyscall SYS_SOL_TRY_FIND_PROGRAM_ADDRESS)) :
    Spec E (findAt F τ5 sp n pp out bp) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  have h5 := h
  unfold findAt
  refine Spec.guard fun hn => ?_
  have hn16 : n ≤ 16 := UInt64.le_trans hn (by decide)
  refine Spec.bind (knownDescs_spec hX hF h5 sp n) fun D hD => ?_
  obtain ⟨hal, buf, o0, hres, hDb⟩ := hD
  rw [desc_len (UInt64.le_trans hn16 (by decide))] at hDb
  refine Spec.bind (sliceCells_spec hX hF h5 pp 32) fun pc hpc => ?_
  obtain ⟨hpl, pb, hpb, hps, hpg⟩ := hpc
  refine Spec.bind (derived_spec hX hF h5 hDb true (hps.trans hpl) hpl hpg) fun r hr => ?_
  split
  · rename_i j
    obtain ⟨sd, k, hh, hsd, ha⟩ := hr j rfl
    refine Spec.bind (addrCells_spec hX ha) fun addr haddr => Spec.bind (rawCells_spec hX 1 _) fun b hb => Spec.bind (node_spec _) fun u hu => ?_
    simp only [Node.val] at hu
    obtain ⟨u1, u2⟩ := ha.units rfl
    refine putFound_spec (pid := pb.data.toList) hX hF hS h5 hch hr1 hr2 hr3 hr4 hr5 hi hn hal hres hsd (by rw [list_of_bytes]; exact hpb) (by rw [list_of_bytes]; simpa using ha.is) ha.size ?_ haddr.1 haddr.2 ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hu, u1]
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [show pdaUnits.toNat = 1500 from rfl]; omega)]
      omega
    · have := hb.2 0 (by rw [hb.1]; decide)
      rw [Nat.zero_div, Nat.zero_mod, Nat.add_zero, ha.bump rfl, byteOf_nat] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hb.1]; decide)]
      exact this
  · refine Spec.bind (knownSeeds_spec hX hF h5 hDb n.toNat 0 _ (by omega)) fun sd hsd => ?_
    refine Spec.bind (knownSlice_spec hX hF h5 pp 32) fun pid hpid => ?_
    generalize hfind : findAddress sd ⟨pid.toArray⟩ = fr
    split
    · rename_i k hh
      refine Spec.guard fun hsz => ?_
      exact putFound_spec hX hF hS h5 hch hr1 hr2 hr3 hr4 hr5 hi hn hal hres hsd hpid.2 hfind hsz (by simp) (by simp) (known_cells hh) ⟨rfl, trivial⟩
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

/-- The address `hh` of seeds that give one, for whatever cells say it. -/
theorem putCreated_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ4 : XSt} (h : Sim F E c0 τ4 s) (hch : charge E τ4 = charge E τ) {sp n pp out : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS))
    (hn : n ≤ 16) (hal : n * 16 ≠ 0 → ∃ off, fixedHostOffset F.P.p.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) {buf : ByteArray} {o0 : Nat}
    (hres : resolveReadSlice F.P.p.cfg s.mem sp (n * 16) = some (buf, o0)) {sd : ByteArray} (hsd : pdaSeedBytes F.P.p.cfg s.mem buf o0 n.toNat 0 ByteArray.empty = some sd)
    {pid : List UInt8} (hpid : readGuestSlice F.P.p.cfg s.mem pp 32 = some ⟨pid.toArray⟩) {hh : ByteArray} (hhh : addressHash sd ⟨pid.toArray⟩ = hh) (hsz : hh.size = 32)
    (hcv : ed25519OnCurve hh = false) {addr : List Cell} (hal2 : addr.length = 32) (hac : ∀ i, (hi : i < addr.length) → addr[i].Good E F.X.wins (hh.get! i)) :
    Spec E (putCreated F τ4 out addr) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have h4 := h
  unfold putCreated
  generalize hu : pdaUnits.toNat = u
  split
  · rename_i r o hreg
    refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 addr (τ4.charged u) = .ok τ6)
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
    obtain ⟨m1, -⟩ := write_mem hX hF hpd hal2 hac m0 hτ6 (B' := bytesOf t'.mem) (fun r2 j => by
      have := written (t := Contract.args s) (b := fun i => hh.get! i) hw hdr hloc (fun j hj => hbytes j hj) r2 j
      rw [show (32 : UInt64).toNat = 32 from rfl] at this
      exact this)
    exact Goes.call hi hpos hcall (sys_sim h4 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)
  · exact Spec.fail

theorem createTo_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ4 : XSt} (h : Sim F E c0 τ4 s) (hch : charge E τ4 = charge E τ) {sp n pp out : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS))
    (hn : n ≤ 16) (hal : n * 16 ≠ 0 → ∃ off, fixedHostOffset F.P.p.cfg s.mem sp (n * 16) = some off ∧ off % 8 = 0) {buf : ByteArray} {o0 : Nat}
    (hres : resolveReadSlice F.P.p.cfg s.mem sp (n * 16) = some (buf, o0)) {sd : ByteArray} (hsd : pdaSeedBytes F.P.p.cfg s.mem buf o0 n.toNat 0 ByteArray.empty = some sd)
    {pid : List UInt8} (hpid : readGuestSlice F.P.p.cfg s.mem pp 32 = some ⟨pid.toArray⟩) {hh : ByteArray} (hhh : addressHash sd ⟨pid.toArray⟩ = hh) :
    Spec E (createTo F τ4 hh out) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have h4 := h
  unfold createTo
  cases hcv : onCurve32 hh with
  | true =>
    rw [if_pos rfl]
    have hno := onCurve32_spec hcv
    generalize hu : pdaUnits.toNat = u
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
    refine Spec.guard fun hov => ?_
    exact putCreated_spec hX hF hS h ‹_› hr1 hr2 hr3 hr4 hi hn hal hres hsd hpid hhh hov.1 hov.2 (by simp) (known_cells hh)

theorem createAt_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) {τ4 : XSt} (h : Sim F E c0 τ4 s) (hch : charge E τ4 = charge E τ) {sp : UInt64} {n : UInt64} {pp : UInt64} {out : UInt64}
    (hr1 : s.getReg 1 = sp) (hr2 : s.getReg 2 = n) (hr3 : s.getReg 3 = pp) (hr4 : s.getReg 4 = out) (hi : At F s (.callSyscall SYS_SOL_CREATE_PROGRAM_ADDRESS)) :
    Spec E (createAt F τ4 sp n pp out) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  have h4 := h
  unfold createAt
  refine Spec.guard fun hn => ?_
  refine Spec.bind (knownDescs_spec hX hF h4 sp n) fun D hD => ?_
  obtain ⟨hal, buf, o0, hres, hDb⟩ := hD
  rw [desc_len (UInt64.le_trans hn (by decide))] at hDb
  refine Spec.bind (sliceCells_spec hX hF h4 pp 32) fun pc hpc => ?_
  obtain ⟨hpl, pb, hpb, hps, hpg⟩ := hpc
  refine Spec.bind (derived_spec hX hF h4 hDb false (hps.trans hpl) hpl hpg) fun r hr => ?_
  split
  · rename_i j
    obtain ⟨sd, k, hh, hsd, ha⟩ := hr j rfl
    have his := ha.is
    simp only [Bool.false_eq_true, if_false] at his
    refine Spec.bind (addrCells_spec hX ha) fun addr haddr => ?_
    exact putCreated_spec (pid := pb.data.toList) hX hF hS h hch hr1 hr2 hr3 hr4 hi hn hal hres hsd (by rw [list_of_bytes]; exact hpb) (by rw [list_of_bytes]; exact his.1) ha.size his.2 haddr.1 haddr.2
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
