-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewReadSlot
import Trjitt.Backend.SkewReadWitness

/-! Concrete SysV entry to the translation helper on two shut accounts.
The block has prepaid one unit too many. The guess, the last-candidate
lookup, the host and the refresh all execute in the same invocation. -/
namespace Trjitt.Backend.X64ServingHost.LazyReader.FirstExample
open ZellicX86 Sbpf Ir
open Tactics Tactics.ZellicX86Sim Tactics.FrameSpec Emit.MemAndCallSim
open Emit.X64Encoder Emit.X64Stepper X64CodeBuf X64EmitOps X64Proofs
open X64HostOracle X64StoreFault X64StoreFaultLayout
open SkewImageWitness (cfg shape initial account header)
open SkewReadTrace.Example (cap load)
open Arm64SlowMem (chargeOne_admitted)
open X64Target (arch)
open X64SlowSite X64IsaLemmas X64Rel X64OpSimMem X64OpSimSlow X64SliceSim
open X64Lazy (memLoadWidth)
open Arm64SliceSim (wrote)

set_option maxRecDepth 20000

def pre := CodeBuf.pushBytes ByteArray.empty (extFastBytes false)
def raw := CodeBuf.pushBytes pre (loadHelperBytes true)
def fix := pre.size + loadHelperCallSlot true
def disp := rel32Disp (pre.size + (loadExtOff true + 485)) raw.size
def linked := CodeBuf.patchI32LE raw fix disp
def refresh := (X64Adequacy.tableInsns .v3 cfg).flatten.map byteToU8
def helpers := CodeBuf.pushBytes linked refresh
def head := headBytes .b8 2 0
def tail := memLoadWidth .b8 (hostReg 3) rax 0
def siteCall : List UInt8 :=
  [0xE8] ++ CodeBuf.i32LEBytes (relDisp (helpers.size + head.length + 5) 0)
def siteJmp : List UInt8 :=
  [0xE9] ++ CodeBuf.i32LEBytes (relDisp (helpers.size + head.length + 28) 0)
def siteBytesLinked : List UInt8 :=
  head.map byteToU8 ++ (siteCall ++ (missBytes.map byteToU8 ++ (siteJmp ++ (hitBytes tail).map byteToU8)))
def image := CodeBuf.pushBytes helpers siteBytesLinked

theorem layout :
    LoadTargetAt true image 0 (rel32Disp (0 + (extFastBytes false).length + (loadExtOff true + 485)) raw.size) ∧
    EmittedAt {} (emitRet (emitX64InitRegionTables .v3 cfg {} rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) image raw.size := by
  have eq : 0 + (extFastBytes false).length = pre.size :=
    (CodeBuf.pushBytes_size ByteArray.empty _).symm
  have off : linked.size = raw.size := CodeBuf.patchU32LE_size raw fix disp.toUInt32
  have bound : fix + 4 ≤ raw.size := by
    unfold raw fix loadHelperCallSlot
    rw [CodeBuf.pushBytes_size, loadHelperBytes_length]
    omega
  have grow : CodeBuf.IsPrefix helpers image := CodeBuf.isPrefix_pushBytes _ _
  have pref : CodeBuf.IsPrefix linked image := (CodeBuf.isPrefix_pushBytes linked refresh).trans grow
  have bytes : CodeBuf.SliceAt raw pre.size (loadHelperBytes true) := CodeBuf.sliceAt_pushBytes _ _
  constructor
  · unfold LoadTargetAt
    rw [eq]
    refine ⟨CodeBuf.sliceAt_mono pref ?_, Nat.le_trans bytes.1 (Nat.le_trans (Nat.le_of_eq off.symm) pref.1), ?_,
      CodeBuf.sliceAt_mono pref (CodeBuf.sliceAt_patchI32LE_self raw fix disp bound)⟩
    · refine CodeBuf.sliceAt_patchI32LE_disjoint (patchPos := fix) disp (.inl ?_) ?_
      · unfold fix; omega
      · exact CodeBuf.sliceAt_mono (CodeBuf.isPrefix_pushBytes pre _) (CodeBuf.sliceAt_pushBytes ByteArray.empty _)
    · intro k hk apart
      rw [pref.2 _ (by have := bytes.1; omega)]
      unfold linked CodeBuf.patchI32LE
      rw [CodeBuf.byteArray_get!_patchU32LE_ne _ _ _ _ (by unfold fix; omega)]
      exact bytes.2 k hk
  · have slice : CodeBuf.SliceAt image linked.size refresh := CodeBuf.sliceAt_mono grow (CodeBuf.sliceAt_pushBytes _ _)
    rw [off] at slice
    exact EmittedAt.of_sliceAt_eq (X64Adequacy.refreshHelper_bytes _ _ _) slice

theorem fits : raw.size < image.size ∧ image.size ≤ 4096 := by
  have hpre : pre.size = (extFastBytes false).length := CodeBuf.pushBytes_size ByteArray.empty _
  have hraw : raw.size = pre.size + (loadHelperBytes true).length := CodeBuf.pushBytes_size pre _
  have hlnk : linked.size = raw.size := CodeBuf.patchU32LE_size raw fix disp.toUInt32
  have hhlp : helpers.size = linked.size + refresh.length := CodeBuf.pushBytes_size linked _
  have himg : image.size = helpers.size + siteBytesLinked.length := CodeBuf.pushBytes_size helpers _
  have lpre : (extFastBytes false).length ≤ 600 := by decide
  have lraw : (loadHelperBytes true).length = 818 := by rw [loadHelperBytes_length]; decide
  have lref : refresh.length ≤ 1500 := by decide
  have lsite : siteBytesLinked.length = head.length + 28 + (hitBytes tail).length := by
    simp only [siteBytesLinked, siteCall, siteJmp, CodeBuf.i32LEBytes, CodeBuf.u32LEBytes,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    have hm : missBytes.length = 18 := by decide
    omega
  have lhd : head.length ≤ 40 := by decide
  have ltl : (hitBytes tail).length ≤ 40 := by decide
  omega

def ctxAt : Nat → BitVec 64
  | 0x78 | 0xc8 => 0x4000c0
  | 0x80 | 0xd0 => 16
  | 0xb0 => 0x500000
  | 0x108 => 0x400000
  | 0x110 => 2
  | _ => 0

/-- One page holds the table, two accounts, their spare space, the
guest stack and a disjoint slice for the native stack. -/
def pageAt : Nat → BitVec 64
  | 0 => header.toBitVec
  | 16 => 0x400040
  | 24 => 8
  | 32 => account.toBitVec
  | 48 => 0x400050
  | 56 => 10
  | 64 => 7
  | 80 => 11
  | 0x1f0 => 0x10f000
  | 0x208 => 0x200000
  | 0x230 => 0x400200
  | 0x238 => 0x200000
  | 0x250 => 0x200000010
  | 0x260 => 0x400230
  | 0x288 | 0x2d8 => 0x4000c0 - 0x200000000
  | 0x290 | 0x2e0 => 16
  | 0x298 | 0x2e8 => 0 - 0x300000000
  | 0x2a8 | 0x2f8 => 0 - 0x400000000
  | _ => 0

def frame (f : Nat → BitVec 64) : ZellicX86.Frame := fun i =>
  (f (i.toNat / 8 * 8) >>> (8 * (i.toNat % 8))).setWidth 8

def baseState : State := X64Machine.loadImage ByteArray.empty ByteArray.empty ByteArray.empty

def backing (i : Nat) : ZellicX86.Backing :=
  match i with
  | 0 => .priv (fun off =>
      if off.toNat < image.size then BitVec.ofNat 8 (image.get! off.toNat).toNat else 0#8)
  | 1 => .priv (frame ctxAt)
  | 3 => .priv (frame pageAt)
  | _ => baseState.proc.mm.mem.backings i

theorem private_page (i : Nat) : ∃ f, backing i = .priv f := by
  unfold backing
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · simp only [baseState, X64Machine.loadImage]
    split <;> exact ⟨_,rfl⟩

def env : HostEnv := ⟨0x200000, ⟨0x100000,4096⟩, ⟨0x400100,576⟩, false⟩

def state : State :=
  let s := baseState.withMem { baseState.proc.mm.mem with backings := backing }
  { s with cpu := { s.cpu with gpr := { s.cpu.gpr with
      rsp := 0x4001f0, rax := account.toBitVec, rcx := 8, r15 := -1 } } }

def rows : HostLayout where
  flatPtr rid := if rid = .stack then 0x4000c0 else 0
  opened rid := if rid = .stack then 16 else 0
  acct i := if i = 0 then 0x400040 else 0x400050
  extPtr := 0x400000
  count := 2
  ext i := if i = 0 then ⟨header.toBitVec, 0, 0x400040, 8⟩ else ⟨account.toBitVec, 0, 0x400050, 10⟩
  home i := .ext i

private theorem page_perm {s : State} {sp : HostSpan} {pg : BitVec 52} {acc : Access}
    (hc : sp.canonicalLa48)
    (hlo : pg.toNat * 4096 ≤ sp.base.toNat) (hhi : sp.base.toNat + sp.len ≤ (pg.toNat + 1) * 4096)
    (hmem : s.proc.mm.mem = state.proc.mm.mem) (hpk : s.cpu.pkru = 0#32)
    (hchk : state.proc.mm.mem.check arch.profile.feat 0#32 acc (BitVec.ofNat 64 (pg.toNat * 4096)) = none) :
    X86SpanPerm arch.profile.feat s sp acc := by
  intro i hi
  have hc' := hc
  unfold HostSpan.canonicalLa48 la48UserLimit at hc'
  have val : (Addr.add sp.base i).toNat = sp.base.toNat + i :=
    X64Adequacy.addr_add_toNat _ _ (by omega)
  have hpg : pageOf (Addr.add sp.base i) = pg := by
    apply BitVec.eq_of_toNat_eq
    rw [X64Adequacy.pageOf_toNat, val]
    omega
  have hpg0 : pageOf (BitVec.ofNat 64 (pg.toNat * 4096)) = pg := by
    apply BitVec.eq_of_toNat_eq
    rw [X64Adequacy.pageOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨HostSpan.canonicalLa48_implies_x86_canonical hc _ hi, ?_⟩
  unfold ZellicX86.Memory.check at hchk ⊢
  rw [hmem, hpk, hpg]
  rwa [hpg0] at hchk

theorem env_ok : EnvOk arch.profile.feat env state := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    page_perm (pg := 0x200#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
    page_perm (pg := 0x200#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
    page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
    page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
    ⟨fun _ m _ => private_page m.backing, (X64Rel.loadImage_noAlias ByteArray.empty ByteArray.empty ByteArray.empty).2⟩⟩
  all_goals first
    | (unfold HostSpan.canonicalLa48; decide)
    | (unfold HostSpan.disjoint; decide)

theorem loaded : CodeBuf.LoadedX64 arch.profile.feat state env.code.base image := by
  intro i hi
  have h := fits.2
  have val : (Addr.add env.code.base i).toNat = 0x100000 + i :=
    X64Adequacy.addr_add_toNat _ _ (by change 0x100000 + i < 2^64; omega)
  have pg : pageOf (Addr.add env.code.base i) = 0x100#52 := by
    apply BitVec.eq_of_toNat_eq
    rw [X64Adequacy.pageOf_toNat, val]
    change _ = 256
    omega
  have off : (pageOffset (Addr.add env.code.base i)).toNat = i := by
    rw [X64Adequacy.pageOffset_toNat, val]; omega
  refine ⟨HostSpan.canonicalLa48_implies_x86_canonical env_ok.code_canon _ (i := i)
    (by change i < 4096; omega), ?_, ?_⟩
  · unfold ZellicX86.Memory.check
    rw [pg]
    rfl
  · unfold ZellicX86.Memory.readByte
    rw [pg]
    change (if (pageOffset (Addr.add env.code.base i)).toNat < image.size then
      BitVec.ofNat 8 (image.get! (pageOffset (Addr.add env.code.base i)).toNat).toNat else 0#8) = _
    rw [off, ite_eq_left hi]
    change BitVec.ofNat 8 (image.get! i).toBitVec.toNat = (image.get! i).toBitVec
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem owns {P : HostSpan → Prop} (z : P ⟨0,0⟩) (stk : P ⟨0x4000c0,16⟩)
    (tab : P ⟨0x400000,64⟩) (h : P ⟨0x400040,8⟩) (a : P ⟨0x400050,8⟩) :
    ∀ sp, rows.Owns initial.mem sp → P sp := by
  intro sp ho
  cases ho with
  | flat r => cases r <;> first | exact z | exact stk
  | table => exact tab
  | ext i hi =>
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h
    · exact a

set_option maxHeartbeats 800000 in
theorem mapped : GuestMapped .v3 arch.profile.feat env rows initial.mem state (ReadMap cap) := by
  have region := SkewReadTrace.Example.ready.2
  have desc : shape.Of initial.mem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have table : ReadMap cap rows initial.mem := by
    refine ⟨(skewTableB_sound (C := cap) (L := rows) desc (by decide +kernel)).1, fun i _ f => ?_⟩
    unfold rows at f
    dsimp only at f
    split at f <;> exact absurd f (by decide)
  refine
    { flat_vaddr := region.flat_vaddr
      flat_size := region.flat_size
      rodata_vaddr := by decide +kernel
      rodata_ro := rfl
      rodata_nowrap := by decide +kernel
      rodata_low := by decide +kernel
      rodata_size := by decide +kernel
      leave := by decide +kernel
      flat_ptr := fun r => by cases r <;> decide +kernel
      flat_len := fun r => by cases r <;> decide +kernel
      flat_wptr := fun r _ => by cases r <;> decide +kernel
      flat_wlen := fun r _ => by cases r <;> decide +kernel
      flat_sync := fun r => by cases r <;> unfold X86RegionBytesSynced <;> decide +kernel
      flat_write := fun r _ => by
        cases r with
        | stack => exact page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl
        | rodata | heap | input => exact fun _ h => absurd h (Nat.not_lt_zero _)
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := by decide +kernel
      ext_at := fun k hk => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals unfold ExtEntry.At; decide +kernel
      ext_ok := table
      ext_write := fun k hk f => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals exact absurd f (by decide)
      ext_sync := fun i hi => by
        change i < 2 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals unfold X86RegionBytesSynced; decide +kernel
      ext_sorted := region.ext_sorted
      ext_nowrap := region.ext_nowrap
      ext_flat_disj := region.ext_flat_disj
      owned_canon := owns ?_ ?_ ?_ ?_ ?_
      owned_read := owns (fun _ h => absurd h (Nat.not_lt_zero _))
        (page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl)
        (page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl)
        (page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl)
        (page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl)
      owned_sep := owns ?_ ?_ ?_ ?_ ?_
      owned_nonnull := owns ?_ ?_ ?_ ?_ ?_
      apart := ?_ }
  any_goals (unfold HostSpan.canonicalLa48; decide +kernel)
  any_goals (unfold HostSpan.disjoint; decide +kernel)
  any_goals decide +kernel
  intro o p ho hp ne
  have casesO : ∀ q : Owner, q.Valid initial.mem →
      (∃ r, q = .flat r) ∨ q = .table ∨ q = .ext 0 ∨ q = .ext 1 := by
    intro q hq
    cases q with
    | flat r => exact .inl ⟨r, rfl⟩
    | table => exact .inr (.inl rfl)
    | ext i =>
      change i < 2 at hq
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  unfold HostSpan.disjoint
  rcases casesO o ho with ⟨r, rfl⟩ | rfl | rfl | rfl <;>
    rcases casesO p hp with ⟨r', rfl⟩ | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl ne
    | (cases r <;> cases r' <;> first | exact absurd rfl ne | decide +kernel)
    | (cases r <;> decide +kernel)
    | (cases r' <;> decide +kernel)
    | decide +kernel

theorem entry : Entry arch.profile.feat env state 240 load.width :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide +kernel,
    by decide, by decide, by decide, by decide +kernel, env_ok⟩

theorem callback : CallbackReady arch.profile.feat env 240 256 state :=
  ⟨by decide, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Both rows start shut. The call returns the full word from row one
under a negative prepaid meter. Row zero's physical length is still zero. -/
theorem translated (pos : Nat) (g : HostSide) :
    (state.cpu.gpr.get r15).toInt < 0 ∧
    (rows.ext 0).len = 0 ∧ (rows.ext 1).len = 0 ∧
    ∃ t, First arch .v3 cfg env cap chargeOne_admitted.1.memory g rows initial.mem load 1
        240 256 (state,pos) t ∧
      (∃ n, 1 ≤ n ∧ StepN (arch.oracleMachine (full cap .v3 arch.profile env chargeOne_admitted.1.memory))
        n ((state,pos),g) (t,g)) ∧
      (rows.openRow cap 1).LoadHit initial.mem account 8 ∧
      rd64 t.1.proc.mm.mem ((rows.extPtr.add 0).add 8) = 0 ∧
      rd64 t.1.proc.mm.mem ((rows.extPtr.add 32).add 8) = 8 ∧
      (ofBytesLE 64 (readBytes t.1.proc.mm.mem (t.1.cpu.gpr.get rax) 8)) = 11 := by
  have valid : load.Valid initial.mem := by decide +kernel
  have closed : Closed rows load := by
    intro i hi _
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals unfold SkewReadTrace.Short; decide +kernel
  obtain ⟨j,t,own,h⟩ := first_label (x := load) (off := 0) (ver := .v3) (cfg := cfg) (refOff := raw.size) (bRef := {}) arch chargeOne_admitted.1.memory g pos
    loaded fits.2 (by have := fits.2; omega) layout.1 fits.1 layout.2 (by decide) entry callback
    rfl rfl mapped valid closed
  have hj : j = 1 := Owner.ext.inj own
  subst j
  have run := (h.steps valid).1
  have tr := h.translated valid (w := .b8) rfl rfl
  have hit := tr.hit 11 (by decide +kernel)
  have len0 := (tr.mapped.ext_at 0 (by decide)).2.1
  have len1 := (tr.mapped.ext_at 1 (by decide)).2.1
  have visible : (rows.openRow cap 1).LoadHit initial.mem account 8 := by
    obtain ⟨_, _, _, _, _, cb, _⟩ := h.1
    exact ((probes cap initial.mem .v3 arch env chargeOne_admitted.1.memory).sound cb valid).2.2.1.hit _
  refine ⟨by decide, rfl, rfl, t, h, run, visible, len0, len1, ?_⟩
  have value : (ofBytesLE 64 (readBytes t.1.proc.mm.mem (t.1.cpu.gpr.get rax) 8)).setWidth 64 = 11 := hit.2.2
  rwa [BitVec.setWidth_eq] at value

#trjitt_verify_axioms layout
#trjitt_verify_axioms env_ok
#trjitt_verify_axioms loaded
#trjitt_verify_axioms mapped
#trjitt_verify_axioms translated

/-! A caller of the same code starting one slot earlier, before the call
instruction and the saved address. This independently tests the register
and memory invariant used by the compiled site. -/
def arena : NativeArena :=
  { codeBase := 0x100000, codeBytes := 4096, ctxBase := 0x200000, spBase := 0x400100, spSize := 576,
    rodataPtr := 0, rodataLen := 0, stackPtr := 0x4000c0, stackLen := 16, heapPtr := 0,
    heapLen := 0, inputPtr := 0, inputLen := 0 }

def site : X64Site :=
  { arena := arena, bias := 0, entryRsp := 0x400230, caller := fun _ => 0,
    ret := fun _ _ => False, thunk := fun _ _ => False }

def callerGpr : ZellicX86.Gprs :=
  { state.cpu.gpr with
    rsp := 0x400230, rbp := 0x4000d0, rdi := header.toBitVec, rsi := account.toBitVec }

def caller : State :=
  { state with cpu := { state.cpu with rip := Addr.add env.code.base helpers.size, gpr := callerGpr } }

def st : PackedIrState := {vm := initial}
def ir := liftVerifiedProgramWithRaw SkewReadTrace.Example.prog SkewReadTrace.Example.text

theorem site_at : Placed env image helpers.size head.length 0 0 .b8 2 0 tail := by
  have hall : CodeSep.X64BytesAt image helpers.size siteBytesLinked :=
    CodeBuf.sliceAt_pushBytes helpers siteBytesLinked
  rw [siteBytesLinked, CodeSep.x64BytesAt_append_iff, CodeSep.x64BytesAt_append_iff,
    CodeSep.x64BytesAt_append_iff, CodeSep.x64BytesAt_append_iff] at hall
  obtain ⟨hHead, hCall, hMiss, hJmp, hHit⟩ := hall
  have lHead : (head.map byteToU8).length = head.length := by simp
  have lCall : siteCall.length = 5 := rfl
  have lMiss : (missBytes.map byteToU8).length = 18 := by decide
  have lJmp : siteJmp.length = 5 := rfl
  rw [lHead] at hCall hMiss hJmp hHit
  rw [lCall] at hMiss hJmp hHit
  rw [lMiss] at hJmp hHit
  rw [lJmp] at hHit
  rw [show helpers.size + head.length + 5 + 18 = helpers.size + head.length + 23 by omega] at hJmp
  rw [show helpers.size + head.length + 5 + 18 + 5 = helpers.size + head.length + 28 by omega] at hHit
  exact ⟨⟨rfl, hHead, hCall, hMiss, hJmp, hHit⟩, fits.2, by have := fits.2; omega,
    by have := fits.1; omega, by have := fits.1; omega⟩

theorem spare : rows.Servable arch.profile.feat env initial.mem caller := by
  have one : ∀ i, rows.Pending i → i = 1 := by
    rintro i ⟨k, lt, home, cow⟩
    have e : k = i := Owner.ext.inj home
    change k < 2 at lt
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact absurd cow (by decide)
    · exact e.symm
  refine ⟨fun _ => ⟨0x400060,8⟩, ?_, ?_⟩
  · intro i hi h
    obtain rfl := one i h
    refine ⟨rfl, ?_, by decide,
      page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
      page_perm (pg := 0x400#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl,
      ?_, owns ?_ ?_ ?_ ?_ ?_⟩
    all_goals first
      | (unfold HostSpan.canonicalLa48; decide)
      | (unfold HostSpan.disjoint; decide)
  · intro i j _ _ ne p q
    exact absurd ((one i p).trans (one j q).symm) ne

set_option maxHeartbeats 800000 in
theorem caller_inv :
    MemInv .v3 cfg arch.profile.feat env rows site 304 st caller (ReadMap cap) := by
  have flat : rows.flatPtr = arena.regionPtr := by funext r; cases r <;> rfl
  have gm : X86GuestMemMapped arena initial.mem caller.proc.mm.mem :=
    ⟨rfl,rfl,mapped.flat_sync .rodata,rfl,rfl,mapped.flat_sync .stack,
      rfl,rfl,mapped.flat_sync .heap,rfl,rfl,mapped.flat_sync .input⟩
  have hm : GuestMapped .v3 arch.profile.feat env rows initial.mem caller (ReadMap cap) :=
    mapped.frame env_ok rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  have ok : EnvOk arch.profile.feat env caller :=
    ⟨env_ok.ctx_canon, env_ok.stack_canon, env_ok.code_canon, env_ok.ctx_stack, env_ok.ctx_code,
      env_ok.stack_code, env_ok.ctx_read, env_ok.ctx_write, env_ok.stack_read, env_ok.stack_write,
      env_ok.noalias⟩
  refine
    { inv := ⟨by decide +kernel, .entry ⟨by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel⟩, gm, ctxMeta_of_mapped (L := site) rfl flat hm gm,
            perms_of_mapped (L := site) rfl rfl ok flat hm gm, ⟨rfl, rfl, ok.noalias⟩⟩
      ctx := rfl
      code := rfl
      stack := rfl
      env_ok := ok
      df := rfl
      entry := by decide +kernel
      topIn := by decide
      rsp := ⟨304, by decide +kernel, by decide, by decide, by decide +kernel⟩
      depth := by decide
      flat := flat
      serv := spare
      mapped := hm
      tables := ?_
      tramp := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      saved := by decide +kernel
      codeR := page_perm (pg := 0x100#52) (by unfold HostSpan.canonicalLa48; decide) (by decide) (by decide) rfl rfl rfl
      calls := Nat.zero_le _ }
  unfold TablesHold X64Adequacy.tblWords X64Adequacy.tblOver
  decide +kernel

/-- The machine writes eleven into guest r3 and keeps both the unused
row and the CoW reserve. The only host transition serves row one. -/
theorem first_write (g : HostSide) (pos : Nat) :
    (rows.ext 0).len = 0 ∧ (rows.ext 1).len = 0 ∧
    stepPackedIr ir Arm64SlowMem.chargeOne st = .cont (wrote st 3 11 1) ∧
    ∃ t, (∃ k, 0 < k ∧ StepN (arch.oracleMachine (full cap .v3 arch.profile env
      chargeOne_admitted.1.memory)) k ((caller,pos),g) (t,g)) ∧
      (∃ k b c r, StepN arch.machine k (caller,pos) b ∧
        (probes cap initial.mem .v3 arch env chargeOne_admitted.1.memory).callback
          rows load 1 (b,g) (c,g) ∧ StepN arch.machine r c t) ∧
      t.1.cpu.gpr.get (hostReg 3) = 11 ∧ t.1.cpu.gpr.get r15 = -1 ∧
      rd64 t.1.proc.mm.mem ((rows.extPtr.add 0).add 8) = 0 ∧
      rd64 t.1.proc.mm.mem ((rows.extPtr.add 32).add 8) = 8 ∧
      MemInv .v3 cfg arch.profile.feat env (rows.openRow cap 1) site 304 (wrote st 3 11 1) t.1 (ReadMap cap) := by
  have here : X64At arch.profile.feat env.code.base image helpers.size caller :=
    ⟨rfl, loaded_kept loaded fits.2 rfl (fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩)⟩
  have rel : X64Boundary caller st (7+1) := by refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> decide +kernel
  have closed : ∀ i, i < rows.count → rows.home i = .ext 1 → (rows.ext i).len = 0 := by
    intro i _ own
    obtain rfl : i = 1 := Owner.ext.inj own
    rfl
  obtain ⟨step,j,t,home,_,run,interval,boundary,_,next,_⟩ :=
    first_placed (img := image) (env := env) (C := cap) (L := rows) (site := site) (top := 304) (ir := ir) (st := st) (target := 0) (refOff := raw.size) (bRef := {}) (a := arch) (ms := (caller,pos)) (dst := 3) (delta := 0)
      (src := 2) (w := .b8) (acct := 1) (n := 7) (v := 11) (ver := .v3) (cfg := cfg)
      chargeOne_admitted.1.memory g (by decide +kernel) (by decide +kernel) rfl layout.1 fits.1 layout.2
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl caller_inv
      rel here site_at (by decide +kernel) (by decide +kernel) closed
  obtain rfl : j = 1 := Owner.ext.inj home
  refine ⟨rfl,rfl,step,t,run,interval,?_,?_,(next.mapped.ext_at 0 (by decide)).2.1,
    (next.mapped.ext_at 1 (by decide)).2.1,next⟩
  · exact (X64Rel.boundaryReg boundary 3).trans (by decide +kernel)
  · exact boundary.2.trans (by decide +kernel)

#trjitt_verify_axioms site_at
#trjitt_verify_axioms spare
#trjitt_verify_axioms caller_inv
#trjitt_verify_axioms first_write
end Trjitt.Backend.X64ServingHost.LazyReader.FirstExample
