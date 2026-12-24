import Trjitt.Decompile.FissionTapePda

/-!
# Sysvars, return data, and all system calls
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ τ' : XSt} {s s' : VmState} {sys : SyscallHandler}

/-- Known bytes as cells. -/
theorem const_cells {ws : Array Win} (n : Nat) (b : Nat → UInt8) : ∀ i, (hi : i < ((List.range n).map fun j => Cell.k (b j)).length) →
    (((List.range n).map fun j => Cell.k (b j))[i]).Good E ws (b i) := fun i hi => by
  simp only [List.getElem_map, List.getElem_range]
  exact ⟨rfl, trivial⟩

/-- A call that writes one slice and returns 0. -/
theorem write_goes (hX : XOk E F.X δ) (hF : FOk F) {τ0 : XSt} (h : Sim F E c0 τ0 s) (hch : charge E τ0 = charge E τ) {k : UInt32} (hi : At F s (.callSyscall k))
    {p len : UInt64} {r : Rgn} {o cost : Nat} (hreg : Sym.writeRegion F.cx p len = some (r, o)) {cs : List Cell} {b : Nat → UInt8} (hl : cs.length = len.toNat)
    (hcs : ∀ i, (hi : i < cs.length) → cs[i].Good E F.X.wins (b i)) {τ2 : XSt} (hw : writeCells F (.flat r o) 0 cs (τ0.charged cost) = .ok τ2)
    (hcall : ¬ s.cu ≤ 0 → (cost : Int) ≤ (Contract.args s).cu.toInt → Contract.Clean (Contract.args s) →
      ∃ t', sys k (Contract.args s) = .cont t' ∧ t' = { Contract.args s with regs := (Contract.args s).regs.set! 0 0, cu := t'.cu, mem := t'.mem } ∧
        t'.cu.toInt = (Contract.args s).cu.toInt - cost ∧ Contract.Within (Contract.writes F.P.p.cfg (Contract.args s) p len) (Contract.args s) t' ∧
        ∃ d o', locateWrite F.P.p.cfg s.mem p len = some (d, o') ∧ ∀ j, j < len.toNat → (d.region t'.mem).data.get! (o' + j) = b j) :
    (charge E (τ2.put 0 (.k 0)) : Int) ≤ c0 → Goes F E sys c0 τ (τ2.put 0 (.k 0)) s := by
  intro hc
  obtain ⟨hdr, hloc, -, -⟩ := dst_facts hF h.shape h.nregs hreg
  obtain ⟨Mc, m⟩ := h.mem
  have m0 : MemRel F E (τ0.charged cost) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
  have sr := writeCells_same _ _ _ hw
  rw [charge_sys sr] at hc
  obtain ⟨hpos, hroom, hclean⟩ := room h hc
  obtain ⟨t', h1, h2, h3, h4, d, o', h5, h6⟩ := hcall hpos hroom hclean
  rw [hloc] at h5
  cases h5
  obtain ⟨m1, -⟩ := write_mem hX hF (show PlaceAt F E len.toNat true r o (.flat r o) from ⟨rfl, rfl⟩) hl hcs m0 hw (B' := bytesOf t'.mem) (fun r2 j =>
    written (t := Contract.args s) h4 hdr hloc h6 r2 j)
  exact Goes.call hi hpos h1 (sys_sim h (by omega) h2 h3 (Shaped.within (t := Contract.args s) h.shape h4) sr m1) (by rw [charge_sys sr]; omega)

theorem sysRent_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_GET_RENT_SYSVAR)) :
    Spec E (sysRent F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, hrv, -⟩ := hS.rent
  unfold sysRent
  refine Spec.bind (pin_spec hX h 1) fun a ha => ?_
  refine Spec.guard fun hlt => ?_
  split
  · rename_i r o hreg
    refine Spec.guard fun hro => Spec.bind (Spec.except fun _ hc => hc) fun τ2 hτ2 => Spec.pure ?_
    refine write_goes hX hF ha.2.1 (by rw [ha.2.2.1]) hi hreg (by simp) (const_cells 24 fun j => (F.X.T.rentVar ++ zeroBytes 7).get! j) hτ2 fun hpos hroom hclean => ?_
    obtain ⟨hdr, hloc, hwr, -⟩ := dst_facts hF h.shape h.nregs hreg
    have e1 : (Contract.args s).getReg 1 = a.1 := ha.1
    obtain ⟨t', hcall, ⟨heq, hcu, hset⟩, hw⟩ := hok.typed SYS_SOL_GET_RENT_SYSVAR SYSVAR_RENT_ID 17 24 124 (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (by decide) _ hclean hroom
      (by rw [e1]; exact hlt.1) (by
        rw [e1]
        refine ⟨_, _, hloc, hwr, ?_, hro.2⟩
        rcases hro.1 with g | g <;> subst g <;> simp [Sym.Rgn.dst]) _ hrv hlt.2
    have hsz : (F.X.T.rentVar ++ zeroBytes (24 - 17)).size = 24 := by rw [ByteArray.size_append, hlt.2, Sym.zeroBytes_size]
    obtain ⟨d, o', g1, g2⟩ := hset (by rw [hsz]; decide)
    rw [hsz, e1] at g1
    rw [hsz] at g2
    rw [e1] at hw
    exact ⟨t', hcall, heq, hcu, hw, d, o', g1, g2⟩
  · exact Spec.fail

theorem sysGetSysvar_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_GET_SYSVAR)) :
    Spec E (sysGetSysvar F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, hrv, bc, hcv, hcs, hcb⟩ := hS.rent
  unfold sysGetSysvar
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc => Spec.bind (pin_spec hX hc.2.1 4) fun d hd => ?_
  refine Spec.bind (knownSlice_spec hX hF hd.2.1 _ _) fun id hid => ?_
  split
  · rename_i cs hcells
    refine Spec.guard fun hlt => ?_
    split
    · rename_i r o hreg
      refine Spec.bind (Spec.except fun _ hc => hc) fun τ2 hτ2 => Spec.pure ?_
      have table : ∃ v, sv.find ⟨id.toArray⟩ = some v ∧ v.size = cs.length ∧ ∀ i, (hi : i < cs.length) → cs[i].Good E F.X.wins (v.get! i) := by
        unfold sysvarCells at hcells
        split at hcells
        · rename_i e
          cases hcells
          refine ⟨bc, by rw [e]; exact hcv, by simp [hcs], fun i hi => ?_⟩
          simp only [List.getElem_map, List.getElem_range]
          exact ⟨hcb i (by simpa using hi), trivial⟩
        · split at hcells
          · rename_i e
            cases hcells
            refine ⟨_, by rw [e]; exact hrv, by simp, fun i hi => ?_⟩
            simp only [List.getElem_map, List.getElem_range]
            exact ⟨rfl, trivial⟩
          · cases hcells
      obtain ⟨v, v1, v2, v3⟩ := table
      have hl : ((cs.drop c.1.toNat).take d.1.toNat).length = d.1.toNat := by simp only [List.length_take, List.length_drop]; omega
      refine write_goes hX hF hd.2.1 (by rw [hd.2.2.1, hc.2.2.1, hb.2.2.1, ha.2.2.1]) hi hreg hl (b := fun i => v.get! (c.1.toNat + i)) (fun i hi => ?_) hτ2 fun hpos hroom hclean => ?_
      · rw [hl] at hi
        simp only [List.getElem_take, List.getElem_drop]
        exact v3 _ _
      · obtain ⟨hdr, hloc, hwr, -⟩ := dst_facts hF h.shape h.nregs hreg
        have e1 : (Contract.args s).getReg 1 = a.1 := ha.1
        have e2 : (Contract.args s).getReg 2 = b.1 := hb.1
        have e3 : (Contract.args s).getReg 3 = c.1 := hc.1
        have e4 : (Contract.args s).getReg 4 = d.1 := hd.1
        have hrd := hid.2
        unfold readGuestSlice at hrd
        split at hrd
        · cases hrd
        · rename_i buf o0 hres
          rw [if_neg (by decide)] at hrd
          have hidv : buf.extract o0 (o0 + 32) = ⟨id.toArray⟩ := Option.some.inj hrd
          obtain ⟨t', hcall, -, hthen⟩ := hok.getSysvar (by decide) _ hclean (by rw [e4]; exact hroom) (by rw [e2]; exact hlt.1)
            (fun _ => by rw [e2, e4]; exact ⟨_, _, hloc, hwr⟩) buf o0 (by rw [e1]; exact hres) (by rw [e3, e4]; have := hlt.2.2; omega) v (by rw [hidv]; exact v1)
          rw [e3, e4] at hthen
          obtain ⟨⟨heq, hcu, hset⟩, hw⟩ := hthen (by rw [v2]; have := hlt.2.2; omega)
          have hsz : (v.extract c.1.toNat (c.1.toNat + d.1.toNat)).size = d.1.toNat := by rw [ByteArray.size_extract, v2]; have := hlt.2.2; omega
          obtain ⟨d', o', g1, g2⟩ := hset (by rw [hsz]; have := ne_zero_pos hlt.2.1; omega)
          rw [hsz, e2] at g1
          rw [hsz] at g2
          rw [e2] at hw
          refine ⟨t', hcall, heq, hcu, hw, d', o', by rw [show d.1.toNat.toUInt64 = d.1 by simp] at g1; exact g1, fun j hj => ?_⟩
          rw [g2 j hj, Sym.svExtract_get! (by rw [v2]; exact hlt.2.2.1) hj]
    · exact Spec.fail
  · exact Spec.fail

theorem sysSetRet_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_SET_RETURN_DATA)) :
    Spec E (sysSetRet F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysSetRet
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => ?_
  refine Spec.guard fun hn => ?_
  split
  · rename_i r o hreg
    refine Spec.bind (Spec.except (P := fun cs => readCells F b.2 (.flat r o) 0 b.1.toNat = .ok cs) fun _ hc => hc) fun cs hcs => Spec.pure fun hch => ?_
    have h2 := hb.2.1
    obtain ⟨hres, hfit⟩ := src_facts hF h.shape h.nregs hreg hn.1
    obtain ⟨Mc, m⟩ := h2.mem
    obtain ⟨g1, g2⟩ := readCells_sound (len := b.1.toNat) (wr := false) hX m h2.shape.roBytes (show PlaceAt F E b.1.toNat false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
    have hce : charge E { (b.2.charged (b.1 / 250 + 100).toNat).put 0 (.k 0) with ret := some cs, retPid := F.self } = charge E b.2 + 1 + (b.1 / 250 + 100).toNat := by
      simp only [charge, XSt.put, XSt.charged]; omega
    rw [hce] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h2 hch
    have e1 : (Contract.args s).getReg 1 = a.1 := ha.1
    have e2 : (Contract.args s).getReg 2 = b.1 := hb.1
    have hsz : o + b.1.toNat ≤ (rgnData s.mem r).size := rgn_fit h.shape (ne_zero_pos hn.1) hfit
    have hrd : readGuestSlice F.P.p.cfg s.mem a.1 b.1 = some ((rgnData s.mem r).extract o (o + b.1.toNat)) := by
      unfold readGuestSlice
      rw [hres]
      simp [hn.1]
    obtain ⟨t', hcall, heq, hcu⟩ := hS.set (Contract.args s) hclean (by rw [e2]; exact hroom) (by rw [e2]; exact hn.2) _ (by rw [e1, e2]; exact hrd)
    have hself := hS.self _ _ hcall
    rw [e2] at hcu
    have hmem : t'.mem = s.mem := by rw [heq]; rfl
    refine Goes.call hi hpos hcall ?_ (by rw [hce, hb.2.2.1, ha.2.2.1]; omega)
    refine sys_simR h2 (by omega) (by rw [heq]) hcu (by rw [hmem]; exact h.shape) (same_refl _) (by rw [hmem]; exact memRel_charged h2) (fun cs' hc' => ?_)
    cases hc'
    have hrdd : t'.returnData = (rgnData s.mem r).extract o (o + b.1.toNat) := by rw [heq]
    refine ⟨by rw [hrdd, ByteArray.size_extract, g1]; omega, fun i hi' => ?_, hself⟩
    rw [hrdd, Sym.svExtract_get! hsz (by omega)]
    simpa [bytesOf] using g2 i hi'
  · exact Spec.fail

theorem sysGetRet_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_GET_RETURN_DATA)) :
    Spec E (sysGetRet F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysGetRet
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc => ?_
  have h3 := hc.2.1
  have e1 : (Contract.args s).getReg 1 = a.1 := ha.1
  have e2 : (Contract.args s).getReg 2 = b.1 := hb.1
  have e3 : (Contract.args s).getReg 3 = c.1 := hc.1
  have hch3 : charge E c.2 = charge E τ := by rw [hc.2.2.1, hb.2.2.1, ha.2.2.1]
  split
  · rename_i cs hret
    obtain ⟨r1, r2, r3⟩ := h3.ret cs hret
    refine Spec.guard fun hle => ?_
    have get := fun hcl => hS.get (Contract.args s) hcl (show s.returnData.size ≤ 1024 by omega)
    dsimp only at get
    rw [e1, e2, e3, show (Contract.args s).returnData = s.returnData from rfl, show (Contract.args s).returnProgramId = s.returnProgramId from rfl, r1] at get
    generalize hn : min cs.length b.1.toNat = n at get
    dsimp only
    refine Spec.ite (fun h0 => Spec.pure fun hch => ?_) fun h0 => ?_
    · have hce : charge E ((c.2.charged 100).put 0 (.k cs.length.toUInt64)) = charge E c.2 + 1 + 100 := by
        simp only [charge, XSt.put, XSt.charged]; omega
      rw [hce] at hch
      obtain ⟨hpos, hroom, hclean⟩ := room h3 hch
      obtain ⟨t', hcall, heq, hcu⟩ := (get hclean).1 h0 hroom
      have hmem : t'.mem = s.mem := by rw [heq]; rfl
      refine Goes.call hi hpos hcall ?_ (by rw [hce]; omega)
      exact sys_simR h3 (by omega) (by rw [heq]) hcu (by rw [hmem]; exact h.shape) (same_refl _) (by rw [hmem]; exact memRel_charged h3) (rt := c.2.ret) (rp := c.2.retPid)
        (by rw [heq]; exact h3.ret)
    · refine Spec.guard fun hsz => ?_
      split
      · rename_i r o hreg
        split
        · rename_i r' o' hreg'
          refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 (cs.take n) (c.2.charged (100 + (n + 32) / 250)) = .ok τ6) fun _ hcs => hcs) fun τ6 hτ6 => ?_
          refine Spec.bind (Spec.except (P := fun τ7 => writeCells F (.flat r' o') 0 ((List.range 32).map fun j => .k (c.2.retPid.get! j)) τ6 = .ok τ7) fun _ hcs => hcs) fun τ7 hτ7 =>
            Spec.pure fun hch => ?_
          have hn64 : n.toUInt64.toNat = n := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
          obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
          obtain ⟨hdr', hloc', hwr', hfitD'⟩ := dst_facts hF h.shape h.nregs hreg'
          obtain ⟨Mc, m⟩ := h3.mem
          have m0 : MemRel F E (c.2.charged (100 + (n + 32) / 250)) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
          have hl : (cs.take n).length = n := by simp only [List.length_take]; omega
          have sr1 := writeCells_same _ _ _ hτ6
          have sr2 := writeCells_same _ _ _ hτ7
          have sr : SameRest (c.2.charged (100 + (n + 32) / 250)) τ7 := ⟨sr2.pc.trans sr1.pc, sr2.regs.trans sr1.regs, sr2.frames.trans sr1.frames, sr2.stk0.trans sr1.stk0,
            sr2.used.trans sr1.used, sr2.hops.trans sr1.hops, sr2.calls.trans sr1.calls, sr2.ret.1.trans sr1.ret.1, sr2.ret.2.trans sr1.ret.2⟩
          have hce : charge E (τ7.put 0 (.k cs.length.toUInt64)) = charge E c.2 + 1 + (100 + (n + 32) / 250) := by
            simp only [charge, XSt.put, sr.used, sr.hops, sr.calls, XSt.charged]; omega
          rw [hce] at hch
          obtain ⟨hpos, hroom, hclean⟩ := room h3 hch
          obtain ⟨t', hcall, heq, hcu, tm, htm, hw1, ⟨d1, f1, hl1, hb1⟩, hw2, ⟨d2, f2, hl2, hb2⟩⟩ := (get hclean).2 h0 hroom (by rw [r3]; exact hsz)
            ⟨_, _, hloc, hwr⟩ ⟨_, _, hloc', hwr'⟩
          rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hl1
          cases hl1
          have hstm : Shaped F tm.mem := Shaped.within (t := Contract.args s) h.shape hw1
          obtain ⟨-, hloc2, -, -⟩ := dst_facts (s := tm) hF hstm (by rw [htm]; exact h.nregs) hreg'
          rw [hloc2] at hl2
          cases hl2
          obtain ⟨⟨Mc1, m1⟩, -⟩ := write_mem hX hF (show PlaceAt F E n true r o (.flat r o) from ⟨rfl, rfl⟩) hl (b := fun i => s.returnData.get! i) (fun i hi' => by
              rw [List.getElem_take]; exact r2 i (by omega)) m0 hτ6 (B' := bytesOf tm.mem) (fun q j => by
            have := written (t := Contract.args s) (b := fun i => s.returnData.get! i) hw1 hdr hloc (fun j hj => hb1 j (by omega)) q j
            rw [hn64] at this
            exact this)
          obtain ⟨m2, -⟩ := write_mem hX hF (show PlaceAt F E 32 true r' o' (.flat r' o') from ⟨rfl, rfl⟩) (by simp) (const_cells 32 fun j => c.2.retPid.get! j) m1 hτ7 (B' := bytesOf t'.mem) (fun q j => by
            have := written (b := fun i => c.2.retPid.get! i) hw2 hdr' hloc2 (fun j hj => by rw [hb2 j hj, r3]) q j
            rw [show (32 : UInt64).toNat = 32 from rfl] at this
            exact this)
          refine Goes.call hi hpos hcall ?_ (by rw [hce]; omega)
          exact sys_simR h3 (by omega) (by rw [heq]) hcu (hstm.within hw2) sr m2 (rt := τ7.ret) (rp := τ7.retPid)
            (by rw [heq]; exact fun cs hc => (RetIs.same (τ := c.2.charged (100 + (n + 32) / 250)) h3.ret sr) cs hc)
        · exact Spec.fail
      · exact Spec.fail
  · exact Spec.fail

/-! ## Hashes -/

theorem knownParts_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) {buf D : ByteArray} {o n : Nat} (hD : ∀ i, i < n * 16 → buf.get! (o + i) = D.get! i) :
    ∀ (k idx : Nat), idx + k ≤ n → Spec E (knownParts F τ D k idx) fun bs => bs.length = k ∧ PartsAre F.P.p.cfg s.mem buf o idx bs := by
  intro k
  induction k with
  | zero => intro idx _; exact Spec.pure ⟨rfl, trivial⟩
  | succ k ih =>
    intro idx hk
    have e1 : Sbpf.readU64LE buf (o + idx * 16) = Sbpf.readU64LE D (idx * 16) :=
      readU64LE_congr fun j hj => by rw [Nat.add_assoc]; exact hD _ (by omega)
    have e2 : Sbpf.readU64LE buf (o + idx * 16 + 8) = Sbpf.readU64LE D (idx * 16 + 8) :=
      readU64LE_congr fun j hj => by rw [show o + idx * 16 + 8 + j = o + (idx * 16 + 8 + j) by omega]; exact hD _ (by omega)
    unfold knownParts
    refine Spec.guard fun _ => Spec.bind (knownSlice_spec hX hF h _ _) fun b hb => Spec.bind (ih (idx + 1) (by omega)) fun bs hbs => Spec.pure ⟨by simp [hbs.1], ?_, ?_, hbs.2⟩
    · rw [e1, e2]; exact hb.2
    · rw [e2]; exact hb.1.symm

theorem hashTo_spec (hX : XOk E F.X δ) (hF : FOk F) {τ1 : XSt} (h : Sim F E c0 τ1 s) (hch : charge E τ1 = charge E τ) {cost : Nat} {hh : ByteArray} {out : UInt64}
    (hr3 : s.getReg 3 = out) (hi : At F s (.callSyscall SYS_SOL_SHA256))
    (hcall : (cost : Int) ≤ (Contract.args s).cu.toInt → Contract.Clean (Contract.args s) → hh.size = 32 →
      (∃ d off, locateWrite F.P.p.cfg s.mem out 32 = some (d, off) ∧ (d.region s.mem).writable = true) →
      ∃ t', sys SYS_SOL_SHA256 (Contract.args s) = .cont t' ∧ Sym.SvRes F.P.p.cfg (Contract.args s) t' cost out hh 0 ∧
        Contract.Within (Contract.writes F.P.p.cfg (Contract.args s) out 32) (Contract.args s) t') :
    Spec E (hashTo F τ1 cost hh out) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold hashTo
  split
  · rename_i r o hreg
    refine Spec.guard fun hsz => ?_
    refine Spec.bind (Spec.except (P := fun τ6 => writeCells F (.flat r o) 0 ((List.range 32).map fun j => .k (hh.get! j)) (τ1.charged cost) = .ok τ6)
      fun _ hcs => hcs) fun τ6 hτ6 => Spec.pure fun hc => ?_
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
    obtain ⟨Mc, m⟩ := h.mem
    have m0 : MemRel F E (τ1.charged cost) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    have sr := writeCells_same _ _ _ hτ6
    rw [charge_sys sr] at hc
    obtain ⟨hpos, hroom, hclean⟩ := room h hc
    obtain ⟨t', hcall, ⟨heq, hcu, hset⟩, hw⟩ := hcall hroom hclean hsz ⟨_, _, hloc, hwr⟩
    obtain ⟨rid, off, hloc', hbytes⟩ := hset (by rw [hsz]; decide)
    rw [hsz] at hloc' hbytes
    rw [show (Contract.args s).mem = s.mem from rfl, show ((32 : Nat).toUInt64) = 32 from rfl, hloc] at hloc'
    cases hloc'
    obtain ⟨m1, -⟩ := write_mem hX hF (show PlaceAt F E 32 true r o (.flat r o) from ⟨rfl, rfl⟩) (by simp) (known_cells hh) m0 hτ6 (B' := bytesOf t'.mem) (fun r2 j => by
      have := written (t := Contract.args s) (b := fun i => hh.get! i) hw hdr hloc (fun j hj => hbytes j hj) r2 j
      rw [show (32 : UInt64).toNat = 32 from rfl] at this
      exact this)
    exact Goes.call hi hpos hcall (sys_sim h (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)
  · exact Spec.fail

theorem sysSha_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_SHA256)) :
    Spec E (sysSha F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysSha
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.bind (pin_spec hX hb.2.1 3) fun c hc => Spec.guard fun hn => ?_
  have h3 := hc.2.1
  have hr1 : (Contract.args s).getReg 1 = a.1 := ha.1
  have hr2 : (Contract.args s).getReg 2 = b.1 := hb.1
  have hr3 : (Contract.args s).getReg 3 = c.1 := hc.1
  refine Spec.bind (knownDescs_spec hX hF h3 a.1 b.1) fun D hD => ?_
  obtain ⟨hal, buf, o, hres, hDb⟩ := hD
  rw [desc_len hn] at hDb
  refine Spec.bind (knownParts_spec hX hF h3 hDb b.1.toNat 0 (by omega)) fun bs hbs => ?_
  refine hashTo_spec hX hF h3 (by rw [hc.2.2.1, hb.2.2.1, ha.2.2.1]) hc.1 hi fun hroom hclean hsz hdst => ?_
  have := hS.sha (Contract.args s) hclean (by rw [hr2]; exact hn) (fun g => by rw [hr1, hr2]; rw [hr2] at g; exact hal (desc_ne hn g)) buf o (by rw [hr1, hr2]; exact hres)
    bs (by rw [hr2]; exact hbs.1) hbs.2 hroom hsz (by rw [hr3]; exact hdst)
  rw [hr3] at this
  exact this

/-! ## Logs of data -/

theorem logLens_spec (hF : FOk F) (h : Sim F E c0 τ s) {buf D : ByteArray} {o n : Nat} (hD : ∀ i, i < n * 16 → buf.get! (o + i) = D.get! i) :
    ∀ (k idx acc : Nat), idx + k ≤ n → Spec E (logLens F D k idx acc) fun t => t = acc + Sym.descLenSum buf o k idx ∧
      ∀ i, idx ≤ i → i < idx + k → Sym.descLen buf o i ≠ 0 → ∃ b q, resolveReadSlice F.P.p.cfg s.mem (Sym.descPtr buf o i) (Sym.descLen buf o i) = some (b, q) := by
  intro k
  induction k with
  | zero => intro idx acc _; exact Spec.pure ⟨rfl, fun i h1 h2 => absurd h2 (by omega)⟩
  | succ k ih =>
    intro idx acc hk
    have e1 : Sym.descPtr buf o idx = Sbpf.readU64LE D (idx * 16) :=
      readU64LE_congr fun j hj => by rw [Nat.add_assoc]; exact hD _ (by omega)
    have e2 : Sym.descLen buf o idx = Sbpf.readU64LE D (idx * 16 + 8) :=
      readU64LE_congr fun j hj => by rw [show o + idx * 16 + 8 + j = o + (idx * 16 + 8 + j) by omega]; exact hD _ (by omega)
    unfold logLens
    dsimp only
    refine Spec.guard fun hl => (ih (idx + 1) _ (by omega)).mono fun t ht => ⟨?_, fun i h1 h2 hz => ?_⟩
    · rw [ht.1, Sym.descLenSum, e2]; omega
    · by_cases e : i = idx
      · subst e
        rw [e1]
        rw [e2] at hz ⊢
        obtain ⟨⟨r, q⟩, hr⟩ := Option.isSome_iff_exists.mp (hl.resolve_left hz)
        exact ⟨_, _, (src_facts hF h.shape h.nregs hr hz).1⟩
      · exact ht.2 i (by omega) (by omega) hz

theorem sysLogData_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_LOG_DATA)) :
    Spec E (sysLogData F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysLogData
  refine Spec.bind (pin_spec hX h 1) fun a ha => Spec.bind (pin_spec hX ha.2.1 2) fun b hb => Spec.guard fun hn => ?_
  have h2 := hb.2.1
  have hr2 : (Contract.args s).getReg 2 = b.1 := hb.1
  have hr1 : (Contract.args s).getReg 1 = a.1 := ha.1
  refine Spec.bind (knownDescs_spec hX hF h2 a.1 b.1) fun D hD => ?_
  obtain ⟨hal, buf, o, hres, hDb⟩ := hD
  rw [desc_len hn] at hDb
  refine Spec.bind (logLens_spec hF h2 hDb b.1.toNat 0 0 (by omega)) fun n hlen => Spec.guard fun hbig => Spec.pure fun hc => ?_
  obtain ⟨hsum, hread⟩ := hlen
  rw [Nat.zero_add] at hsum
  subst hsum
  have hn' : b.1.toNat ≤ 64 := UInt64.le_iff_toNat_le.mp hn
  rw [charge_sys (same_refl _)] at hc
  obtain ⟨hpos, hroom, hclean⟩ := room h2 hc
  obtain ⟨sv, hok, -⟩ := hS.ok
  obtain ⟨t', hcall, heq, hcu⟩ := hok.logData (by decide) (Contract.args s) hclean (by rw [hr2]; exact UInt64.le_trans hn (by decide))
    (fun g => by rw [hr1, hr2]; rw [hr2] at g; exact hal (desc_ne hn g)) buf o (by rw [hr1, hr2]; exact hres)
    (by rw [hr2]; omega) (by rw [hr2]; exact hroom)
    (fun i hi' hz => by rw [hr2] at hi'; exact hread i (Nat.zero_le _) (by omega) hz)
  rw [hr2] at hcu
  refine Goes.call hi hpos hcall ?_ (by rw [charge_sys (same_refl _)]; have := hb.2.2.1; have := ha.2.2.1; omega)
  have hmem : t'.mem = s.mem := by rw [heq]; rfl
  exact sys_sim h2 (by omega) (by rw [hmem]; exact heq) hcu (by rw [hmem]; exact h.shape) (same_refl _) (by rw [hmem]; exact memRel_charged h2)

/-! ## How deep in calls the program is -/

theorem sysHeight_spec (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (hi : At F s (.callSyscall SYS_SOL_GET_STACK_HEIGHT)) :
    Spec E (pure (sysHeight F τ) : TM XSt) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  refine Spec.pure fun hc => ?_
  have hch : charge E (sysHeight F τ) = charge E τ + 1 + 100 := charge_sys (same_refl _)
  rw [hch] at hc
  obtain ⟨hpos, hroom, -⟩ := room h hc
  obtain ⟨t', hcall, heq, hcu⟩ := hS.height (Contract.args s) hroom
  refine Goes.call hi hpos hcall ?_ (by rw [hch]; omega)
  have hmem : t'.mem = s.mem := by rw [heq]; rfl
  exact sys_simR h (by omega) (v := F.height.toUInt64) (by rw [heq]) hcu (by rw [hmem]; exact h.shape) (same_refl _) (by rw [hmem]; exact memRel_charged h)
    (rt := τ.ret) (rp := τ.retPid) (by rw [heq]; exact fun cs hc => h.ret cs hc)

/-! ## All of them -/

theorem sysCall_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) {k : UInt32}
    (hi : At F s (.callSyscall k)) : Spec E (sysCall F τ k) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  delta sysCall
  exact Spec.ite (fun e => by subst e; exact sysCopy_spec hX hF hS h true hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysCopy_spec hX hF hS h false hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysSet_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysCmp_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysLog_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysLogPubkey_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysClock_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysFind_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysCreate_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysRent_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysGetSysvar_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysSetRet_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysGetRet_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysLogData_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysSha_spec hX hF hS h hi) fun _ =>
    Spec.ite (fun e => by subst e; exact sysHeight_spec hS h hi) fun _ => Spec.fail

end

end Trjitt.Decompile.FissionCert
