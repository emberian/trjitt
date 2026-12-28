import Trjitt.Backend.Arm64ExtFastSim

/-!
# Entering a lookup helper through its fast path

The driver puts `emitArm64ExtFast` in front of both region lookup helpers, and a slot's `BL` goes to
that prefix. `HelperAt` says that a call target holds the helper, alone or behind the prefix.
For the four-register `loadHelperWords` body, `loadHelperAt` relates a prefix hit to the
first-match answer. The current no-gap driver places `lazyLoadHelperWords` instead.
See `Fits.loadHelper` and `lazyLoadHelperAt` for that call target.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout Owner Regions Has regionOf guestDisjoint)
open Trjitt.Backend.X64StoreFaultGuest (Within)
open Trjitt.Backend.Arm64ColdStepper (measureArm64ExtFastWords)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}

/-- Word `J` starts the helper `words`, or the fast path in front of it. -/
def HelperAt (writable : Bool) (base : BitVec 64) (J : Nat) (s : ArmState) (words : List (BitVec 32)) : Prop :=
  HasWords base J s words ∨
    (HasWords base J s (fastWords writable) ∧ HasWords base (J + measureArm64ExtFastWords writable) s words)

theorem HelperAt.of_program {writable : Bool} {base : BitVec 64} {J : Nat} {s t : ArmState} {words : List (BitVec 32)}
    (h : HelperAt writable base J s words) (hp : t.program = s.program) : HelperAt writable base J t words := by
  have key : ∀ {i : Nat} {ws : List (BitVec 32)}, HasWords base i s ws → HasWords base i t ws :=
    fun h k hk => fetch_prog hp (h k hk)
  exact h.imp key (fun ⟨a, b⟩ => ⟨key a, key b⟩)

/-- **From the call's target**: the host is at the helper's first word as if it had been called there, or
    the fast path has already returned. -/
theorem HelperAt.enter {P : HostLayout → GuestMem → Prop} {writable : Bool} {base : BitVec 64} {J : Nat} {s : ArmState} {words : List (BitVec 32)}
    (h : HelperAt writable base J s words) (hpc : r .PC s = wordAddr base J) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hm : GuestMapped ver env L m s P) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len) :
    (∃ k t J', StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base J' ∧ HasWords base J' t words ∧
      Popped s (r (.GPR xTmp1) s) t) ∨ FastHit L m writable s s := by
  rcases h with h | ⟨hf, hw⟩
  · exact .inl ⟨0, s, J, .zero s, hpc, h, herr, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · refine (fastPath (tables := P) ⟨hf, hsp, hm, hwf, hx, room⟩ hpc herr).imp ?_ id
    rintro ⟨k, t, hk, hp, h⟩
    exact ⟨k, t, _, hk, hp, fun i hi => fetch_prog h.program (hw i hi), h⟩

/-! ## A hit is the helper's own answer -/

/-- **Whichever entry holds an access, it names the address that the search answers.** The search takes the first region that holds the access, and all
    of them show the same bytes. -/
theorem serve_ext {s : ArmState} (hm : GuestMapped ver env L m s) {i : Nat}
    (hi : i < L.count) {v : UInt64} {n : Nat} (hn : 1 ≤ n) (hn64 : n < 2 ^ 64)
    (hin : InRegion (L.ext i).vmAddr (L.ext i).len v.toBitVec (BitVec.ofNat 64 n)) :
    answer v.toBitVec (serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 n)) = (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr) := by
  have hR := GuestMapped.regions hm
  have he : (⟨(L.ext i).vmAddr, (L.ext i).len, (L.ext i).hostPtr⟩ : Entry) = entryOf (pieceRegion L m i, (L.ext i).hostPtr) := by
    unfold entryOf
    rw [piece_size hm hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hmem : (pieceRegion L m i, (L.ext i).hostPtr) ∈ placed L m := by
    simp only [placed, List.mem_cons, List.mem_map, List.mem_range]
    exact .inr (.inr (.inr (.inr ⟨i, hi, rfl⟩)))
  have hsz := placed_sized hm
  have hin' : InRegion (entryOf (pieceRegion L m i, (L.ext i).hostPtr)).vm (entryOf (pieceRegion L m i, (L.ext i).hostPtr)).len
      v.toBitVec (BitVec.ofNat 64 n) := by rw [← he]; exact hin
  -- the address an entry gives, in terms of the region it shows
  have addr : ∀ k, k < L.count → InRegion (L.ext k).vmAddr (L.ext k).len v.toBitVec (BitVec.ofNat 64 n) →
      (L.ext k).hostPtr + (v.toBitVec - (L.ext k).vmAddr) = L.base (L.home k) + BitVec.ofNat 64 (v.toNat - (regionOf m (L.home k)).vaddr.toNat) ∧
      Has (regionOf m (L.home k)) v.toNat := by
    intro k hk hin
    obtain ⟨a, b⟩ := inRegion_nat.mp hin
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at b
    have e2 : v.toBitVec.toNat = v.toNat := rfl
    rw [e2] at a b
    have p := hm.policy_ok.piece hm.ext_ok k hk
    have h1 := p.lo
    have h2 := p.hi
    refine ⟨Eq.trans ?_ (p.at_ a), by omega, by omega⟩
    refine congrArg ((L.ext k).hostPtr + ·) (BitVec.eq_of_toNat_eq ?_)
    have h3 := v.toBitVec.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2]
    omega
  obtain ⟨ai, bi⟩ := addr i hi hin
  unfold serve
  cases hf : ((placed L m).map entryOf).find? (fun e => decide (InRegion e.vm e.len v.toBitVec (BitVec.ofNat 64 n))) with
  | none =>
    have := List.find?_eq_none.mp hf _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    exact absurd (decide_eq_true hin') this
  | some e =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hq := List.find?_some hf
    have hpin := of_decide_eq_true hq
    show (entryOf p).host + (v.toBitVec - (entryOf p).vm) = _
    have flat : ∀ rid, p = (getRegion m rid, L.flatPtr rid) → (entryOf p).host + (v.toBitVec - (entryOf p).vm) = (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr) := by
      rintro rid rfl
      obtain ⟨b1, b2⟩ := (inRegion_iff (hsz _ hp) v hn64).mp hpin
      dsimp only at b1 b2
      have hb : Has (getRegion m rid) v.toNat := ⟨b1, by omega⟩
      have hr : rid ≠ .rodata := by
        rintro rfl
        have hh := hm.policy_ok.home hm.ext_ok i hi
        cases e : L.home i with
        | table => exact hh.2.1 e
        | ext j =>
          rw [e] at bi hh
          have hd := hm.ext_flat_disj j hh.1 .rodata
          unfold guestDisjoint at hd
          obtain ⟨c1, c2⟩ := bi
          obtain ⟨c3, c4⟩ := hb
          simp only [regionOf] at c1 c2
          omega
        | flat r =>
          have hr : r ≠ .rodata := fun x => hh.2.2 (by rw [e, x])
          rw [e] at bi
          have lo := hm.rodata_low
          have c1 := bi.1
          simp only [regionOf] at c1
          rw [hm.flat_vaddr r hr] at c1
          have h2 : 2 * 2 ^ 32 ≤ (X64HostOracle.flatBase r).toNat := by cases r <;> first | exact absurd rfl hr | decide
          have c4 : v.toNat < m.rodata.vaddr.toNat + m.rodata.data.size := hb.2
          omega
      have e := hR.unique (o := .flat rid) (o' := L.home i) ⟨trivial, by simp, by simpa using hr⟩ (hm.policy_ok.home hm.ext_ok i hi) hb bi
      rw [ai, ← e]
      show L.flatPtr rid + (v.toBitVec - (getRegion m rid).vaddr.toBitVec) = L.flatPtr rid + BitVec.ofNat 64 (v.toNat - (getRegion m rid).vaddr.toNat)
      refine congrArg (L.flatPtr rid + ·) (BitVec.eq_of_toNat_eq ?_)
      have h3 := v.toBitVec.isLt
      have e2 : v.toBitVec.toNat = v.toNat := rfl
      have e1 : (getRegion m rid).vaddr.toBitVec.toNat = (getRegion m rid).vaddr.toNat := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2, e1]
      omega
    have hp' := hp
    simp only [placed, List.mem_cons, List.mem_map, List.mem_range] at hp'
    rcases hp' with h | h | h | h | ⟨j, hj, rfl⟩
    · exact flat .stack h
    · exact flat .input h
    · exact flat .heap h
    · exact flat .rodata h
    · have hj' : InRegion (L.ext j).vmAddr (L.ext j).len v.toBitVec (BitVec.ofNat 64 n) := by
        have e : (entryOf (pieceRegion L m j, (L.ext j).hostPtr)).len = (L.ext j).len := by
          show BitVec.ofNat 64 (pieceRegion L m j).data.size = _
          rw [piece_size hm hj, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e] at hpin; exact hpin
      obtain ⟨aj, bj⟩ := addr j hj hj'
      have e := hR.unique (hm.policy_ok.home hm.ext_ok j hj) (hm.policy_ok.home hm.ext_ok i hi) bj bi
      show (L.ext j).hostPtr + (v.toBitVec - (L.ext j).vmAddr) = _
      rw [aj, ai, e]

/-- An access inside an ext region does not wrap. -/
theorem no_wrap {s : ArmState} (hm : GuestMapped ver env L m s) {i : Nat} (hi : i < L.count)
    {v : BitVec 64} {n : Nat} (hn64 : n < 2 ^ 64) (hin : InRegion (L.ext i).vmAddr (L.ext i).len v (BitVec.ofNat 64 n)) :
    ¬ 2 ^ 64 ≤ v.toNat + (n - 1) := by
  obtain ⟨h1, h2⟩ := inRegion_nat.mp hin
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h2
  have := region_nowrap hm (hm.policy_ok.home hm.ext_ok i hi).1
  have := (hm.policy_ok.piece hm.ext_ok i hi).hi
  omega

/-! ## The load helper -/

/-- The helper returned from the call entered at `s`: to `x30`, with the stack pointer, every register but
    `x13`, `x14`, `x15`, and all memory outside the 32 bytes below the stack pointer and the remembered
    index as they were. -/
structure Answered (s t : ArmState) : Prop where
  pc      : r .PC t = r (.GPR 30#5) s
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → r (.GPR rn) t = r (.GPR rn) s
  mem     : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t

/-- Execution of the four-register load helper at its call target, with or without
    the fast prefix. This body runs on the pure host machine. -/
theorem loadHelperAt (ver : Version) (base : BitVec 64) (j : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (hw : HelperAt false base j s (loadHelperWords ver)) (hm : GuestMapped ver env L m s) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (v : UInt64) (w : MemWidth)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 w.bytes.toNat) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Answered s t ∧
      r (.GPR xTmp1) t = answer v.toBitVec (if 2 ^ 64 ≤ v.toBitVec.toNat + (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat then none
        else serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) := by
  rcases hw.enter hpc herr hsp hm hwf hx room with ⟨k0, u, J, r0, p, wu, h⟩ | ⟨k, t, i, hk, p, hi, hin, _, h⟩
  · have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
    have xu : r (.GPR xCtx) u = r (.GPR xCtx) s := h.gpr _ (by decide) (by decide)
    have hmu := mapped_quieted hm hwf room (hx ▸ h.mem)
    obtain ⟨k, t, hk, ret, ans⟩ := loadHelper ver base J u p h.err (CheckSPAlignment_of_r_sp_eq sp hsp)
      (by rw [sp]; omega) wu (tables_after hmu hwf (xu.trans hx) (by rw [sp]; exact room))
    refine ⟨_, t, r0.trans hk, ⟨ret.pc.trans (h.gpr _ (by decide) (by decide)), ret.err, ret.program.trans h.program,
      fun rn h1 h2 h3 => (ret.gpr rn h1 h2 h3).trans (h.gpr rn h1 h3),
      fun a h1 h2 => (ret.mem a (by rw [sp]; exact h1)).trans (h.mem a h1 h2)⟩, ?_⟩
    rw [h.addr, hv, h.gpr xTmp2 (by decide) (by decide), hn, ← placed_entries] at ans
    exact ans
  · rw [hv, hn] at hin
    rw [hv] at h
    have hw64 : w.bytes.toNat < 2 ^ 64 := by cases w <;> decide
    have h1 : (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat = w.bytes.toNat - 1 := by cases w <;> rfl
    refine ⟨k, t, hk, ⟨p, h.err, h.program, fun rn a1 _ a3 => h.gpr rn a1 a3, h.mem⟩, h.addr.trans ?_⟩
    rw [h1, ite_eq_right (no_wrap hm hi hw64 hin), serve_ext hm hi (memWidth_bytes_pos w).1 hw64 hin]

#trjitt_verify_axioms HelperAt.enter
#trjitt_verify_axioms serve_ext
#trjitt_verify_axioms loadHelperAt

end Trjitt.Backend.Arm64SlowMem
