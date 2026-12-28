import Trjitt.Backend.Arm64StoreHelper
import Trjitt.Backend.Arm64FastEntry

/-!
# One call of the ARM64 store helper

`storeHelper`: called with a guest address in `xTmp1` and a width in `xTmp2`, the helper returns with
the host address of the guest's store in `xTmp1`, or with 0 there and the address in `xTmp3` when the
guest refuses the store. A pending copy-on-write entry goes through one host callback.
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
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

/-- The host serves every store fault that the guest accepts. -/
def ServesFaults {ver : Version} {env : HostEnv} {sys : SyscallHandler} (H : HostCallContract ver env sys) : Prop :=
  ∀ L m v width cu u, FaultEntry ver env L m v width cu u → H.canServe u

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}

/-- What a slow store or lazy-read load callback keeps: every register but `x13`, `x14`, `x15` and `x18`,
    and the native stack from the stack pointer up, except the region tables at `T`. -/
structure StoreKept (env : HostEnv) (T : Nat) (s t : ArmState) : Prop where
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 → r (.GPR rn) t = r (.GPR rn) s
  above   : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
              x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < T ∨ T + 160 ≤ x.toNat) → t.mem x = s.mem x

/-- The host side of the memory invariant for guest memory `m`. -/
structure HostMem (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (T : Nat) (t : ArmState) (P : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  mapped : GuestMapped ver env L m t P
  tables : RegionTables ver L m T t
  ready  : HostReady env t

theorem HostMem.congr {P : HostLayout → GuestMem → Prop} {T : Nat} {s t : ArmState} (h : HostMem ver env L m T s P) (hwf : EnvWf env)
    (hmem : t.mem = s.mem) : HostMem ver env L m T t P :=
  ⟨h.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
    h.tables.congr (fun x _ _ => congrFun hmem x), h.ready.congr hwf (fun x _ => congrFun hmem x)⟩

/-- What the caller finds: a host address for the store, or 0 and a store the guest refuses. -/
inductive StoreAnswer (L : HostLayout) (m : GuestMem) (v : UInt64) (w : MemWidth) (t : ArmState) : Prop
  | hit (ne : r (.GPR xTmp1) t ≠ 0#64) (to : WritesTo L m v w (r (.GPR xTmp1) t))
  | none (zero : r (.GPR xTmp1) t = 0#64) (addr : r (.GPR xTmp3) t = v.toBitVec)
      (guest : ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
        m.storeWithCfg cfg w v x = Option.none)

/-- The state after one call entered at `s`. The host may have moved ext regions, so the layout may
    be another one; the flat regions stay. -/
structure StoreOut (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (F : Nat) (v : UInt64)
    (w : MemWidth) (s t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  ret    : StoreReturned env F s t
  ready  : HostReady env t
  mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t ∧
             RegionTables ver L' m F t ∧ StoreAnswer L' m v w t

/-- What the helper maintains between its pushes and its pops. -/
structure Live (ver : Version) (env : HostEnv) (L L' : HostLayout) (m : GuestMem) (F : Nat) (v : UInt64)
    (s u : ArmState) (P : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  inside : InStore env F s u
  flat   : L'.flatPtr = L.flatPtr
  mapped : GuestMapped ver env L' m u P
  tables : RegionTables ver L' m F u
  ready  : HostReady env u
  addr   : r (.GPR xWin0) u = v.toBitVec

theorem Live.run {P : HostLayout → GuestMem → Prop} {base : BitVec 64} {mk : UInt32} {F i : Nat} {v : UInt64} {L' : HostLayout} {s u t : ArmState}
    (h : Live ver env L L' m F v s u P) (hwf : EnvWf env) (c : Cur base mk u i t)
    (hk : ((mk &&& restMask) == mk) = true) : Live ver env L L' m F v s t P := by
  have cw : Cur base restMask u i t := c.widen hk
  have hmem : t.mem = u.mem := cw.frame.mem_eq_of_pure
  exact ⟨h.inside.run cw (by decide), h.flat,
    h.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
    h.tables.congr (fun x _ _ => congrFun hmem x), h.ready.congr hwf (fun x _ => congrFun hmem x),
    (cw.frame.gpr _ (by decide)).trans h.addr⟩

/-- From the hit exit. -/
theorem exitHit {base : BitVec 64} {j F : Nat} {v : UInt64} {w : MemWidth} {L' : HostLayout} {s u : ArmState}
    (h : Live ver env L L' m F v s u) (hwf : EnvWf env) (hpc : r .PC u = wordAddr base (j + 79))
    (hsp : CheckSPAlignment s) (hw : HasWords base (j + 79) s storeLeaveWords)
    (hto : WritesTo L' m v w (r (.GPR xTmp1) u)) :
    ∃ k t, StepN arm64HostMachine k u t ∧ StoreOut ver env L m F v w s t := by
  obtain ⟨k, t, hk, ret, hmem, a1, _⟩ := storeLeave base (j + 79) F h.inside hpc hsp hw
  refine ⟨k, t, hk, ret, h.ready.congr hwf (fun x _ => congrFun hmem x), L', h.flat,
    h.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
    h.tables.congr (fun x _ _ => congrFun hmem x), .hit ?_ (by rw [a1]; exact hto)⟩
  rw [a1]; exact writesTo_ne_zero h.mapped hto

/-- From the failure exit. -/
theorem exitMiss {base : BitVec 64} {j F : Nat} {v : UInt64} {w : MemWidth} {L' : HostLayout} {s u : ArmState}
    (h : Live ver env L L' m F v s u) (hwf : EnvWf env) (hpc : r .PC u = wordAddr base (j + 72))
    (hsp : CheckSPAlignment s) (hw : HasWords base (j + 72) s (storeMissWords ++ storeLeaveWords))
    (hno : ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
      m.storeWithCfg cfg w v x = none) :
    ∃ k t, StepN arm64HostMachine k u t ∧ StoreOut ver env L m F v w s t := by
  obtain ⟨wm, wl⟩ := hw.append
  have wm : HasWords base (j + 72) u storeMissWords := fun k hk => fetch_prog h.inside.program (wm k hk)
  obtain ⟨u1, c1, _, _, _⟩ := (Cur.start hpc h.inside.err).step (j := j + 73)
    (stepSpec_movz64 _ (wordAddr base (j + 72)) xTmp2 _ 0#2 (by decide))
    ⟨hpc, wm 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨u2, c2, _, _, z2⟩ := c1.step (j := j + 74)
    (stepSpec_movz64 _ (wordAddr base (j + 73)) xTmp1 0#16 0#2 (by decide))
    ⟨c1.pc, c1.fetch (wm 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨u3, c3, g3, _, a3⟩ := c2.step (j := j + 75)
    (stepSpec_movReg64 _ (wordAddr base (j + 74)) xTmp3 xWin0 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (wm 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have h3 := h.run hwf c3 (by decide)
  obtain ⟨k, t, hk, ret, hmem, a1, a5⟩ := storeLeave base (j + 75) F h3.inside c3.pc hsp wl
  obtain ⟨km, hkm⟩ := c3.run
  refine ⟨_, t, hkm.trans hk, ret, h3.ready.congr hwf (fun x _ => congrFun hmem x), L', h.flat,
    h3.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
    h3.tables.congr (fun x _ _ => congrFun hmem x), .none ?_ ?_ hno⟩
  · rw [a1, g3.gpr _ (by decide), z2]
    exact (show BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 by decide)
  · rw [a5, a3, c2.frame.gpr _ (by decide)]; exact h.addr

theorem far_apart (base : BitVec 64) (j : Nat) : wordAddr base (j + 72) ≠ wordAddr base (j + 9) := by
  intro h
  unfold wordAddr at h
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

/-- **The store helper.** -/
theorem storeHelper (H : HostCallContract ver env sys) (hserve : ServesFaults H) (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HasWords base j s (storeHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (w : MemWidth) (hv : r (.GPR xTmp1) s = v.toBitVec)
    (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 w.bytes.toNat) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ StoreOut ver env L m F v w s t := by
  have hw' : HasWords base j s (storeEnterWords ++ (guardWords 64 ++ (storeLookupWords ++
      ((storeMissWords ++ storeLeaveWords) ++ (storeLeaveWords ++ cowWords ver))))) := by
    simpa only [storeHelperWords, List.append_assoc] using hw
  obtain ⟨we, hw'⟩ := hw'.append
  obtain ⟨wg, hw'⟩ := hw'.append
  obtain ⟨wl, hw'⟩ := hw'.append
  obtain ⟨wmiss, hw'⟩ := hw'.append
  obtain ⟨whit, wcow⟩ := hw'.append
  have wl : HasWords base (j + 9) s storeLookupWords := wl
  have wmiss : HasWords base (j + 72) s (storeMissWords ++ storeLeaveWords) := wmiss
  have whit : HasWords base (j + 79) s storeLeaveWords := whit
  have wcow : HasWords base (j + 83) s (cowWords ver) := wcow
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  -- the pushes and the wrap guard
  obtain ⟨k0, t0, r0, p0, in0, z0, a0, b0, mem0⟩ := storeEnter (env := env) base j F s hpc herr hsp we (by omega) (fun x h1 h2 => by
    have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this; unfold Below48; omega)
  have hm0 : GuestMapped ver env L m t0 := mapped_below48 hm hwf ⟨by omega, by omega⟩ (fun a h _ => mem0 a h)
  have off0 : ∀ x : BitVec 64, x.toNat < env.stack.base.toNat ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat →
      t0.mem x = s.mem x := fun x hx => mem0 x (by unfold Below48; omega)
  obtain ⟨t1, c1, v1, n1⟩ := guard base (j + 4) 64 (by decide) t0 p0 in0.err
    (fun k hk => fetch_prog in0.program (wg k hk))
  rw [a0, hv] at v1
  rw [b0, hn] at n1
  have hw1 : (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat = w.bytes.toNat - 1 := by cases w <;> rfl
  rw [a0, b0, hv, hn, hw1] at c1
  have m1 : t1.mem = t0.mem := c1.frame.mem_eq_of_pure
  have live1 : Live ver env L L m F v s t1 :=
    ⟨in0.run c1 (by decide), rfl, hm0.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _),
      (htab.congr (fun x h1 _ => off0 x (.inr (by omega)))).congr (fun x _ _ => congrFun m1 x),
      htr.congr hwf (fun x hx => (congrFun m1 x).trans (mem0 x (by have := hwf.ready_apart hx; unfold Below48; omega))), v1⟩
  obtain ⟨kg, rg⟩ := c1.run
  by_cases hov : 2 ^ 64 ≤ v.toBitVec.toNat + (w.bytes.toNat - 1)
  · obtain ⟨k, t, hk, out⟩ := exitMiss (j := j) live1 hwf (c1.pc.trans (by rw [ite_eq_left hov])) hsp wmiss
      (fun cfg x hg => store_wrap hm hov cfg x hg)
    exact ⟨_, t, stepN_oracle H g ((r0.trans rg).trans hk), out⟩
  have p1 : r .PC t1 = wordAddr base (j + 9) := c1.pc.trans (by rw [ite_eq_right hov])
  -- one search from a state at the lookup
  have search : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u → r .PC u = wordAddr base (j + 9) →
      r (.GPR xWin1) u = BitVec.ofNat 64 w.bytes.toNat →
      Ended base (j + 9) u (storeAll [viewOf L' m .stack, viewOf L' m .input, viewOf L' m .heap]
        (rawTable L' L'.count) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) := by
    intro L' u h hp hnu
    have h1 := storeLookup base (j + 9) u hp h.inside.err (fun k hk => fetch_prog h.inside.program (wl k hk))
      (storeTables_of_mapped h.mapped (h.inside.ctx.trans hx))
    rwa [h.addr, hnu] at h1
  have found := store_found live1.mapped w v
  have h1 := search live1 p1 n1
  have run1 := r0.trans rg
  revert found h1
  cases hs : storeAll [viewOf L m .stack, viewOf L m .input, viewOf L m .heap]
      (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) with
  | hit h0 =>
    rintro found ⟨u, cu, hu⟩
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, out⟩ := exitHit (j := j) (w := w) (live1.run hwf cu (by decide)) hwf cu.pc hsp whit (by rw [hu]; exact found)
    exact ⟨_, t, stepN_oracle H g ((run1.trans rl).trans hk), out⟩
  | refuse =>
    rintro found ⟨u, cu⟩
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, out⟩ := exitMiss (j := j) (w := w) (live1.run hwf cu (by decide)) hwf cu.pc hsp wmiss found
    exact ⟨_, t, stepN_oracle H g ((run1.trans rl).trans hk), out⟩
  | cow =>
    rintro - ⟨u, cu⟩
    have lu := live1.run hwf cu (by decide)
    have spu : (r (.GPR 31#5) u).toNat = (r (.GPR 31#5) s).toNat - 48 := by
      rw [lu.inside.sp]; exact sp_sub 48 (by omega)
    have cnt : r (.GPR 21#5) u = 0#64 :=
      (cu.frame.gpr _ (by decide)).trans ((c1.frame.gpr _ (by decide)).trans z0)
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨kc, t, rc, res, ok⟩ := cowBlock H base (j + 83) (by omega) u g ((r (.GPR 31#5) s).toNat - 48) F v w.bytes.toNat
      cu.pc lu.inside.err (fun k hk => fetch_prog lu.inside.program (wcow k hk))
      (aligned_sub s hsp u (-3) (lu.inside.sp.trans (sub_ofInt 3 (by decide)))) (lu.inside.ctx.trans hx) spu
      ((congrArg BitVec.toNat (lu.inside.high _ (by decide) (by decide))).trans hF) (by omega) (by omega) hhi hwf
      lu.mapped lu.ready (by rw [cnt]; decide) (by cases w <;> decide) lu.addr ((cu.frame.gpr _ (by decide)).trans n1)
    rw [show j + 83 - 74 = j + 9 by omega] at ok
    have run2 := (stepN_oracle H g (run1.trans rl)).trans rc
    have flatEq : ∀ rid, (getRegion m rid).vaddr = (getRegion m rid).vaddr ∧
        (getRegion m rid).data.size = (getRegion m rid).data.size ∧
        (getRegion m rid).writable = (getRegion m rid).writable := fun _ => ⟨rfl, rfl, rfl⟩
    cases res with
    | refused kept pc code mapped tables =>
      obtain ⟨L2, hp2, ho2, hm2⟩ := mapped
      rw [show j + 83 - 11 = j + 72 by omega] at pc
      have l2 : Live ver env L L2 m F v s t :=
        ⟨lu.inside.cow rfl (by omega) hSF hhi hx kept, hp2, hm2,
          (lu.tables.congr tables).relayout hp2 ho2 flatEq, kept.ready, kept.addr⟩
      obtain ⟨k, t', hk, out⟩ := exitMiss (j := j) (w := w) l2 hwf pc hsp wmiss (fun cfg x hg => by
        cases hst : m.storeWithCfg cfg w v x with
        | none => rfl
        | some m' =>
          have hok := (GuestStore.store_isSome_iff (GuestMapped.regions hm) hg w v x).mp (by rw [hst]; rfl)
          exact absurd (pc.symm.trans (ok hok (fun cu u hu => hserve _ _ _ _ _ _ hu))) (far_apart base j))
      exact ⟨_, t', run2.trans (stepN_oracle H g hk), out⟩
    | served kept pc len count mapped tables =>
      obtain ⟨L2, hp2, hm2, hhit⟩ := mapped
      obtain ⟨W, hW, cells⟩ := tables
      rw [show j + 83 - 74 = j + 9 by omega] at pc
      have l2 : Live ver env L L2 m F v s t :=
        ⟨lu.inside.cow rfl (by omega) hSF hhi hx kept, hp2, hm2,
          regionTables_of_fields hm2 hW cells, kept.ready, kept.addr⟩
      have h2 := search l2 pc len
      have found := store_found l2.mapped w v
      obtain ⟨h0, he⟩ := storeAll_of_storeHit hm2 hhit
      rw [he] at h2 found
      obtain ⟨u3, c3, hu3⟩ := h2
      obtain ⟨kl3, rl3⟩ := c3.run
      obtain ⟨k, t', hk, out⟩ := exitHit (j := j) (w := w) (l2.run hwf c3 (by decide)) hwf c3.pc hsp whit
        (by rw [hu3]; exact found)
      exact ⟨_, t', run2.trans (stepN_oracle H g (rl3.trans hk)), out⟩

/-- An entry of the table that holds the store and takes it directly is where the guest's store goes. -/
theorem writesTo_ext {s : ArmState} (hm : GuestMapped ver env L m s) {i : Nat} (hi : i < L.count)
    (hfl : (L.ext i).flags &&& 3 = 1) {v : UInt64} {w : MemWidth}
    (hin : InRegion (L.ext i).vmAddr (L.ext i).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) :
    WritesTo L m v w ((L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr)) := by
  obtain ⟨a, b⟩ := inRegion_nat.mp hin
  rw [width_toNat] at b
  exact .entry hm hi hfl a b

/-- **The store helper from a slot's call target.** -/
theorem storeHelperAt (H : HostCallContract ver env sys) (hserve : ServesFaults H) (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HelperAt true base j s (storeHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (w : MemWidth) (hv : r (.GPR xTmp1) s = v.toBitVec)
    (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 w.bytes.toNat) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ StoreOut ver env L m F v w s t := by
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len := ⟨by omega, by omega⟩
  -- the fast path writes only below the stack pointer and the remembered index
  have ready' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → HostReady env t := fun h =>
    htr.congr hwf (fun x hb => by
      have := hwf.ready_apart hb
      exact h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have tables' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegionTables ver L m F t := fun h =>
    htab.congr (fun x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have above' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → ∀ x : BitVec 64,
      (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  have held' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegsHeld env s t :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  rcases hw.enter hpc herr hsp hm hwf hx room with ⟨k0, u, J, r0, p, wu, h⟩ | ⟨k, t, i, hk, p, hi, hin, hfl, h⟩
  · have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
    obtain ⟨k, t, hk, out⟩ := storeHelper H hserve base J F u g p h.err (CheckSPAlignment_of_r_sp_eq sp hsp) wu hwf
      (mapped_quieted hm hwf room (hx ▸ h.mem)) (ready' h.mem) (tables' h.mem)
      ((h.gpr _ (by decide) (by decide)).trans hx) ((congrArg BitVec.toNat (h.gpr 29#5 (by decide) (by decide))).trans hF)
      (by rw [sp]; exact hlo) (by rw [sp]; exact hSF) hhi v w (h.addr.trans hv) ((h.gpr _ (by decide) (by decide)).trans hn)
    exact ⟨_, t, (stepN_oracle H g r0).trans hk, ⟨⟨out.ret.pc.trans (h.gpr _ (by decide) (by decide)), out.ret.err,
      out.ret.program.trans h.program, fun rn h1 h2 h3 h4 => (out.ret.gpr rn h1 h2 h3 h4).trans (h.gpr rn h1 h3),
      fun x h1 h2 h3 => (out.ret.above x (by rw [sp]; exact h1) h2 h3).trans (above' h.mem x h1 h2),
      fun _ x h1 h2 => (out.ret.held ((h.gpr _ (by decide) (by decide)).trans hx) x h1 h2).trans (held' h.mem x h1 h2)⟩, out.ready, out.mapped⟩⟩
  · rw [hv, hn] at hin
    rw [hv] at h
    have hm' := mapped_quieted hm hwf room (hx ▸ h.mem)
    have to := writesTo_ext hm hi (hfl rfl) hin
    exact ⟨k, t, stepN_oracle H g hk, ⟨p, h.err, h.program, fun rn h1 _ h3 _ => h.gpr rn h1 h3, fun x h1 h2 _ => above' h.mem x h1 h2, fun _ x h1 h2 => held' h.mem x h1 h2⟩,
      ready' h.mem, L, rfl, hm', tables' h.mem, .hit (by rw [h.addr]; exact writesTo_ne_zero hm to) (by rw [h.addr]; exact to)⟩

#trjitt_verify_axioms writesTo_ext
#trjitt_verify_axioms storeHelperAt
#trjitt_verify_axioms storeHelper

end Trjitt.Backend.Arm64SlowMem
