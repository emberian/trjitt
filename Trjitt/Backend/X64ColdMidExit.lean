import Trjitt.Backend.X64ColdMidSim

/-!
# `exit` in the middle of a block

A word that ends an activation leaves the stepper: it puts the guest registers back, drops the mode word and goes on in the state
between slots. `reload_live` is that way out, shared with the calls (`X64ColdMidCalls`). `exit_mid` is the `exit` word: at depth 0
the C caller, deeper the `ret` into the pop tail of the call (`ret_live`), wherever that call was made.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract)
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 200000
set_option maxRecDepth 8192

attribute [local irreducible] LAt

/-! ## A return from the state between slots -/

section
variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {st : PackedIrState} {off : UInt32 → Nat}

/-- **The unwind + `ret` of a callee**, from the joint state to the joint state. -/
theorem ret_live {n kX : Nat} {step : Int32} {s0 : State} (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hsites : RetSites a img off ret thunk) (h : Live arch.profile a img ver cfg vmE bias ret thunk kX st 1 s0)
    (hfr : st.vm.frames.size > 0) (hstep : n < 5 → step.toBitVec.signExtend 64 = (callFrameBump ver cfg).toBitVec)
    (hleft : LeftAlone thunk (callFrameBump ver cfg) st.vm n) (hcode : ItemsAt img off kX (exitPopRetItems n step)) :
    ExecReach arch.profile s0 (fun s => ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
      Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := returnedVm st st.vm.frames.back! } 0 s) :=
  (ret_returns hwf hroom (h.placed hwf) himg hsites (h.between hwf) hfr hstep hleft hcode).mono fun _ ⟨kR, h1, h2, h3⟩ =>
    ⟨kR, h1, Live.of_wrote hwf hroom himg h h2 rfl (Nat.zero_le _) h3⟩

end

section
variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi k : Nat} {c : Bool} {s0 s : State} {g : Gprs} {F : List Fact}

/-- A run may take up a word it has not written. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.learn (h : CS a lo hi c s0 k g F s) {l : Loc} {v : BitVec 64} (hf : l.Fits a 8)
    (hv : (Fact.w64 l v).Holds a s.proc.mm.mem) : CS a lo hi c s0 k g (.w64 l v :: F) s := by
  have hF := h.held
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  refine ⟨mem, vec, cf, zf, is, fr, ?_⟩
  rw [is.mem] at hF hv
  intro f hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨hf, hv⟩
  · exact hF f hm

end

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState}

/-! ## Out of the stepper -/

/-- What a tracked run knows by heart. -/
abbrev midF (a : X64Abi) (E : State) (HL' : HostLayout) (q : Nat) (st : PackedIrState) : List Fact :=
  coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)

/-- The guest registers back, the mode word dropped. -/
def backItems (bias : Nat) : List Item := reloadItems bias ++ [.ins (alu64ri32 .add rsp 8)]

/-- **The guest registers back, the mode word dropped**: the state between slots, with this word's unit still to be paid. Scratch
    registers and words of the frame pass. -/
theorem reload_live (hwf : AbiWf a) (hb : bias < 2 ^ 31) {E s0 : State} {HL HL' : HostLayout} {q k0 : Nat} {st0 : PackedIrState}
    {rd : BitVec 64} (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} {k : Nat} {F : List Fact}
    (h : CS a 0 (q + 16 + 40) true s0 k g F s) (hF : ∀ f ∈ midF a E HL' q st, f ∈ F) (hrbx : g.rbx = a.ctx)
    (hrsp : g.rsp = a.stackBase.add (q + 8)) (h15 : g.r15 = st.vm.cu.toBitVec - 1#64)
    (hc : ItemsAt img off k (backItems bias)) :
    ExecReach arch.profile s (fun t => ∃ g', CS a 0 (q + 16 + 40) true s0 (k + itemsLen (backItems bias)) g'
        (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: OffS (q + 48) F) t ∧
      g'.rax = g.rax ∧ g'.rcx = g.rcx ∧ g'.rsp = a.stackBase.add (q + 16) ∧
      Live arch.profile a img ver cfg vmE bias ret thunk (k + itemsLen (backItems bias)) st 1 t) := by
  have P := T.start.place
  have htop := P.top
  have z := P.runIn T.cold.env
  obtain ⟨c1, c2, -⟩ := itemsAt_append.mp hc
  have hR : RegFacts (regOf st.vm) F := fun i hi => hF _ (coldF_regs HL' _ (regOf st.vm) i hi)
  refine ExecReach.trans (reload_run z h (bias := bias) (q := q + 8) hb hR (hF _ List.mem_cons_self) hrbx hrsp
    (Nat.zero_le _) (by omega) c1) fun s1 h1 => ?_
  krun h1.addri z rsp 8 c2 => s2 h2
  have ersp : (reloaded g (regOf st.vm) (HL'.flatPtr .stack) bias).rsp + (8 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 16) := by
    show g.rsp + _ = _
    rw [hrsp]; exact addr_add_add _ _ _
  rw [ersp] at h2
  have h3 := h2.cast (k' := k + itemsLen (backItems bias)) (by unfold backItems; rw [itemsLen_append]; klen) rfl fun _ hf => hf
  have hG := frameG_stack a q 1#64 (wordAt a E q)
  have hG' : ∀ f ∈ frameG a q 1#64 (wordAt a E q), f ∈ Fact.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: OffS (q + 48) F := fun f hf => by
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf)), ?_⟩)
    obtain ⟨o, v, rfl, h1, h2⟩ := hG f hf
    exact decide_eq_true (Or.inl (by show o + 8 ≤ _; omega))
  refine ExecReach.refl ⟨_, h3, rfl, rfl, rfl, live_of_reload hwf T.start T.size T.kept T.flat T.cold h3 rfl rfl ?_ ?_
    (hG' _ (by unfold frameG; kmem)) (hG' _ (by unfold frameG; kmem)) List.mem_cons_self⟩
  · intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · exact h15

/-- The call depth, which the stepper reads and never writes. -/
theorem Tracked.depth {E s0 : State} {HL HL' : HostLayout} {q k0 : Nat} {st0 : PackedIrState}
    {rd : BitVec 64} (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} {k : Nat} {F : List Fact}
    (h : CS a 0 (q + 16 + 40) true s0 k g F s) :
    CS a 0 (q + 16 + 40) true s0 k g (.w64 (.stk (q + 56)) (BitVec.ofNat 64 st.vm.frames.size) :: F) s := by
  have P := T.start.place
  have htop := P.top
  refine h.learn (show q + 56 + 8 ≤ a.stackDepth + 8 by omega) ?_
  show load64 s.proc.mm.mem (a.stackBase.add (q + 56)) = _
  rw [zone_stack P.wf h.wrote (by omega) (by omega), show q + 56 = q + 16 + 40 by omega,
    T.cold.word P (by omega) (by omega) (by omega)]
  have hd := T.start.inv.inv.header.depth
  rw [show E.cpu.gpr.get rsp = a.stackBase.add (q + 16) from T.start.rsp, addr_add_add] at hd
  rw [T.kept.frames]
  exact hd

/-- **From the state between slots to the epilogue**, one jump away, with the exit code in `eax` and the halt pc in `rcx`. -/
theorem jmp_haltRel (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) {k : Nat} {t : State}
    (h : Live arch.profile a img ver cfg vmE bias ret thunk k st 1 t) {ec : ExitCode} (hax : ExitWord ec (t.cpu.gpr.rax.setWidth 32))
    (hcx : t.cpu.gpr.rcx = BitVec.ofNat 64 st.vm.pc) (hcu : ¬ st.vm.cu ≤ 0)
    (hc : CodeBuf.SliceAt img k ((jmpRel32 (rel32Disp (k + 5) (off epi))).map byteToU8)) {bE : CodeBuf} {ooc com : UInt32}
    (hT : TestedEpiAt img off epi ooc com bE) :
    ExecReach arch.profile t (fun u => HaltRel a ec { st.vm with cu := st.vm.cu - 1 } u ∧ X64ProgramMem.HostReads a st.vm.mem u) := by
  have hB := h.between hwf
  obtain ⟨p, p1, p2, x⟩ := Between.exitSite (refund := 0) hroom himg hB
  have z : RunIn arch.profile a img 0 t := ⟨hwf, x.env, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  refine ExecReach.step (h0.jmp z _ hT.testedIn hc) fun s1 h1 => ?_
  refine (epilogueTested_pos hwf x (Nat.zero_le _) h1 (fun _ => rfl) rfl (v := (st.vm.cu - 1).toInt)
    (x.cu.trans (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact BitVec.ofInt_toInt.symm)) (units_left hcu).2 (Int64.toInt_lt _) hax hcx hT).mono fun u hu =>
      ⟨?_, h.reads hwf (hu.2 rfl)⟩
  have h2 := hu.1
  rw [Int64.ofInt_toInt] at h2
  exact h2

/-! ## The dispatch, for the last cases -/

/-- A branch case with another tag is passed. -/
theorem jccCase_pass {lo hi k : Nat} {c' : Bool} {s0 : State} {g : Gprs} {F : List Fact} {prof : Profile} (z : RunIn prof a img hi s0)
    (h : CS a lo hi c' s0 k g F s) {t tg : UInt8} (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hne : (t != tg) = true) {m : Nat} {b : Bool}
    {t1 t2 : UInt32} (hl : LAt img off n k (jccCaseL n m tg b t1 t2)) (hr : k + codeLen (jccCaseL n m tg b t1 t2) < img.size) :
    ExecReach prof s (CS a lo hi c' s0 (k + codeLen (jccCaseL n m tg b t1 t2)) g F) := by
  have e : jccCaseL n m tg b t1 t2 = .al :: (([.ins (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)), jc .ne (lid n m)] : List Item).map L.i ++
      (jccL n (m + 1) b t1 t2 ++ [.lab m])) := by simp [jccCaseL]
  have e4 : itemsLen [Item.ins (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)), jc .ne (lid n m)] = (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6 := by
    simp [itemsLen, Item.len]
  have e0 : codeLen (jccCaseL n m tg b t1 t2) = (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6 + codeLen (jccL n (m + 1) b t1 t2) := by
    rw [e, show ∀ r : List L, codeLen (.al :: r) = codeLen r from fun _ => rfl, codeLen_append, codeLen_append, codeLen_items, e4, codeLen_lab, Nat.add_zero]
    omega
  rw [e0] at hr ⊢
  rw [e] at hl
  obtain ⟨i1, i2⟩ := seg (lat_al hl)
  rw [e4] at i2
  obtain ⟨i2, i3⟩ := lat_append.mp i2
  have hlab : off (lid n m) = k + ((alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6) + codeLen (jccL n (m + 1) b t1 t2) := (segl i3).1
  refine ExecReach.of_steps ((h.testJcc z (flag_tag hg) (by rw [hlab]; omega) i1).mono fun t' h' => ?_)
  rw [hne, ite_eq_left rfl, hlab] at h'
  exact h'.cast (by omega) rfl fun _ hf => hf

/-- The last cases of the dispatch: what a mid-block word that is no branch passes. -/
def midTailL (n bias : Nat) (mc : X64ColdMidConfig) : List L :=
  casesL n (lid n 20) 112 [(coldOpcCallImm, callImmItems bias mc (lid n 23) (lid n 24))] ++
    ((if mc.hasSyscalls then casesL n (lid n 21) 113 [(coldOpcCallSys, callSysItems bias mc.syscallTrampTgt)] else []) ++
    (casesL n (lid n 20) (113 + sysN mc) [(coldOpcCallReg, callRegItems bias mc (lid n 24) (lid n 25))] ++
    exitCaseL n (114 + sysN mc) bias (lid n 22)))

/-- **From a word that leaves its activation to the last cases of the dispatch.** -/
theorem to_tail (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {f : Fields} (hW : WordAt img w f) (h1 : 25 < (f.opc &&& coldOpcMask).toNat)
    (h2 : (f.opc &&& coldOpcMask).toNat < 30) (hd : f.dst.toNat < 11) (hsr : f.opc &&& coldFlagReg ≠ 0 → f.src.toNat < 11)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun s' => ∃ (E : State) (HL HL' : HostLayout) (q : Nat) (st0 : PackedIrState) (rd : BitVec 64) (g : Gprs) (k : Nat),
      Tracked arch ver cfg a img vmE bias ret thunk st E s HL HL' q st0 rd (off (lid n 26)) ∧ Hand a q st rd f (decoded g (regOf st.vm) f) ∧
      LAt img off n k (midTailL n bias mc) ∧ k + codeLen (midTailL n bias mc) < img.size ∧
      CS a 0 (q + 16 + 40) true s k (decoded g (regOf st.vm) f) (midF a E HL' q st) s') := by
  refine ExecReach.trans (to_case I hMC hm hcu hW (by omega) h2 hd hsr h) fun s1 h1' => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, -, lat, room, -, hc⟩ := h1'
  have z := T.start.place.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) f).get rax = BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat := rfl
  have e : midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24) (lid n 25) =
      casesL n (lid n 23) 86 [(coldOpcEmpty, [])] ++ (casesL n (lid n 18) 87 [(coldOpcJa, [])] ++
      (jccCaseL n 88 coldOpcJcc64 false (lid n 18) (lid n 19) ++ (jccCaseL n 100 coldOpcJcc32 true (lid n 18) (lid n 19) ++ midTailL n bias mc))) := by
    simp only [midL, midTailL, List.append_assoc]
  rw [e] at lat room
  simp only [codeLen_append] at room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, lat⟩ := lat_append.mp lat
  obtain ⟨l3, lat⟩ := lat_append.mp lat
  obtain ⟨l4, l5⟩ := lat_append.mp lat
  have ne : ∀ {tg : UInt8}, tg.toNat ≤ 25 → ((f.opc &&& coldOpcMask) != tg) = true := fun {tg} ht => by
    rw [bne_iff_ne]; intro hx; rw [hx] at h1; omega
  refine ExecReach.trans (cases_miss z hc hrax (find_none 22 22 rfl (.inr (by omega))) l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (cases_miss z h2 hrax (find_none 23 23 rfl (.inr (by omega))) l2 (by omega)) fun s3 h3 => ?_
  refine ExecReach.trans (jccCase_pass z h3 hrax (ne (by decide)) l3 (by omega)) fun s4 h4 => ?_
  refine (jccCase_pass z h4 hrax (ne (by decide)) l4 (by omega)).mono fun s5 h5 => ?_
  exact ⟨E, HL, HL', q, st0, rd, g, _, T, La, l5, by omega, h5⟩

/-- The syscall case, if there is one, is passed by any other tag. -/
theorem sys_pass {lo hi k : Nat} {c' : Bool} {s0 : State} {g : Gprs} {F : List Fact} {prof : Profile} (z : RunIn prof a img hi s0)
    (h : CS a lo hi c' s0 k g F s) {t : UInt8} (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hne : 27 < t.toNat) {b : Bool} {d : UInt32}
    {is : List Item} (hl : LAt img off n k (if b then casesL n d 113 [(coldOpcCallSys, is)] else []))
    (hr : k + codeLen (if b then casesL n d 113 [(coldOpcCallSys, is)] else []) < img.size) :
    ExecReach prof s (CS a lo hi c' s0 (k + codeLen (if b then casesL n d 113 [(coldOpcCallSys, is)] else [])) g F) := by
  cases b with
  | false => exact ExecReach.refl h
  | true => exact cases_miss z h hg (find_none 27 27 rfl (.inr hne)) hl hr

/-- **`exit` in the middle of a block.** At depth 0 the host is back in the C caller; deeper it stands where the caller goes on. -/
theorem exit_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (MH : MidHalt img off n bias epi)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hsites : RetSites a img off ret thunk)
    (hleft : st.vm.frames.size > 0 → LeftAlone thunk (callFrameBump ver cfg) st.vm 5) (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} (hW : WordAt img w ⟨coldOpcExit, 0, 0, 0, 0⟩)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun t => (st.vm.frames.size = 0 ∧ HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ X64ProgramMem.HostReads a st.vm.mem t) ∨
      (st.vm.frames.size > 0 ∧ ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR t ∧
        Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := returnedVm st st.vm.frames.back! } 0 t)) := by
  refine ExecReach.trans (to_tail I hMC hm hcu hW (show 25 < (coldOpcExit &&& coldOpcMask).toNat by decide)
    (show (coldOpcExit &&& coldOpcMask).toNat < 30 by decide) (show (0 : UInt8).toNat < 11 by decide)
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, lat, room, hc⟩ := h1
  have P := T.start.place
  have htop := P.top
  have hstk := P.wf.stack_lt
  have z := P.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) ⟨coldOpcExit, 0, 0, 0, 0⟩).get rax = BitVec.ofNat 64 coldOpcExit.toNat := rfl
  unfold midTailL at lat room
  simp only [codeLen_append] at room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, lat⟩ := lat_append.mp lat
  obtain ⟨l3, l4⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_miss z hc hrax (find_none 26 26 rfl (.inr (by decide))) l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (sys_pass z h2 hrax (by decide) l2 (by omega)) fun s3 h3 => ?_
  refine ExecReach.trans (cases_miss z h3 hrax (find_none 28 28 rfl (.inr (by decide))) l3 (by omega)) fun s4 h4 => ?_
  have e : exitCaseL n (114 + sysN mc) bias (lid n 22) = .al :: (([.ins (alu32ri32 .cmp rax (Int32.ofInt coldOpcExit.toNat)), jc .ne (lid n (114 + sysN mc))] : List Item).map L.i ++
      (([.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (test64rr rax rax), jc .e (lid n 22)] : List Item).map L.i ++
      ((backItems bias).map L.i ++ (exitFullItems.map L.i ++ [.lab (114 + sysN mc)])))) := by
    simp [exitCaseL, backItems]
  rw [e] at l4 room
  have e5 : itemsLen [Item.ins (alu32ri32 .cmp rax (Int32.ofInt coldOpcExit.toNat)), jc .ne (lid n (114 + sysN mc))] =
      (alu32ri32 .cmp rax (Int32.ofInt coldOpcExit.toNat)).length + 6 := by simp [itemsLen, Item.len]
  have e6 : itemsLen [Item.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (test64rr rax rax), jc .e (lid n 22)] =
      (mov64rm rax rsp (frameOffCallDepth + 8)).length + (test64rr rax rax).length + 6 := by simp [itemsLen, Item.len, Nat.add_assoc]
  obtain ⟨i1, l5⟩ := seg (lat_al l4)
  rw [e5, ← Nat.add_assoc] at l5
  obtain ⟨i2, l6⟩ := seg l5
  rw [e6, ← Nat.add_assoc, ← Nat.add_assoc] at l6
  obtain ⟨i3, l7⟩ := seg l6
  obtain ⟨i4, l8⟩ := seg l7
  have hlab := (segl l8).1
  have hroom' : off (lid n (114 + sysN mc)) < img.size := by
    rw [hlab]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) room
    rw [show ∀ r : List L, codeLen (.al :: r) = codeLen r from fun _ => rfl]
    simp only [codeLen_append, codeLen_items, codeLen_lab, e5, e6]
    omega
  refine ExecReach.trans (ExecReach.of_steps (h4.testJcc z (flag_tag hrax) hroom' i1)) fun s5 h5 => ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h5
  have h5' := T.depth h5
  have hrsp : (decoded g (regOf st.vm) ⟨coldOpcExit, 0, 0, 0, 0⟩).rsp = a.stackBase.add (q + 8) := La.1.rsp
  obtain ⟨j1, j2, j3, -⟩ := i2
  krun h5'.load z rax rsp (frameOffCallDepth + 8) (.stk (q + 56)) _ List.mem_cons_self
    (by show (decoded g (regOf st.vm) ⟨coldOpcExit, 0, 0, 0, 0⟩).rsp + _ = _
        rw [hrsp]; exact addr_add_add _ _ _) j1 => s6 h6
  have hfs := T.start.inv.calls
  have hbig : st.vm.frames.size < 2 ^ 64 := by
    have hr := hroom
    unfold StackRoom at hr
    rw [T.kept.frames]
    have : st0.vm.frames.size ≤ cfg.maxCallDepth := hfs
    omega
  rcases Nat.eq_zero_or_pos st.vm.frames.size with h0 | h0
  · kruns ExecReach.of_steps (h6.testJe_t z rax (off (lid n 22)) (MH.inside 22 (by decide) (by decide)) j2 j3 (by rw [h0]; rfl)) => s7 h7
    obtain ⟨t1, t2⟩ := itemsAt_append.mp MH.top
    obtain ⟨t3, t4, -⟩ := t1
    obtain ⟨kD, Rd⟩ := InMid.ready I T.start
    obtain ⟨bE, ooc, com, hem⟩ := Rd.epil
    rw [show reloadItems bias ++ [Item.ins (alu64ri32 .add rsp 8), jm epi] = backItems bias ++ [jm epi] by simp [backItems]] at t2
    obtain ⟨t5, t6, -⟩ := itemsAt_append.mp t2
    krun h7.mov64rr z rcx rsi t3 => s8 h8
    krun h8.xorSelf z rax t4 => s9 h9
    have h9' := h9.cast (k' := off (lid n 22) + itemsLen [Item.ins (mov64rr rcx rsi), .ins (alu32rr .xor rax rax)])
      (by simp [itemsLen, Item.len, Nat.add_assoc]) rfl fun _ hf => hf
    refine ExecReach.trans (reload_live P.wf I.biasLt T h9' (fun f hf => List.mem_cons_of_mem _ hf) La.1.rbx hrsp La.1.r15 t5) fun s10 h10 => ?_
    obtain ⟨g', hc', e1, e2, -, hL⟩ := h10
    refine (jmp_haltRel P.wf hroom himg hL (ec := .ok) ?_ ?_ hcu t6 hem).mono fun t ht => .inl ⟨h0, ht⟩
    · rw [hc'.gpr, e1]; exact ⟨fun _ => rfl, fun he => by cases he⟩
    · rw [hc'.gpr, e2]; exact La.1.rsi
  · refine ExecReach.trans (ExecReach.of_steps (h6.testJe_f z rax (off (lid n 22)) (MH.inside 22 (by decide) (by decide)) j2 j3 (by
      intro hz
      have := congrArg BitVec.toNat hz
      rw [show (Gprs.get _ rax) = BitVec.ofNat 64 st.vm.frames.size from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig] at this
      have h0' : (0#64).toNat = 0 := rfl
      omega))) fun s7 h7 => ?_
    refine ExecReach.trans (reload_live P.wf I.biasLt T h7 (fun f hf => List.mem_cons_of_mem _ hf) La.1.rbx hrsp La.1.r15 i3) fun s8 h8 => ?_
    obtain ⟨g', -, -, -, -, h8⟩ := h8
    exact (ret_live P.wf hroom himg hsites h8 h0 (fun h => absurd h (by decide)) (hleft h0) (step := 0) (exitPopRetItems_five 0 ▸ i4)).mono fun t ht => .inr ⟨h0, ht⟩

end

#trjitt_verify_axioms ret_live
#trjitt_verify_axioms reload_live
#trjitt_verify_axioms to_tail
#trjitt_verify_axioms exit_mid

end Trjitt.Backend.X64ColdSim
