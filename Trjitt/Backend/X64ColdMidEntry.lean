import Trjitt.Backend.X64ColdMidCode

/-!
# Into and out of a mid-block run

`enter_mid` takes the host from the shared mid-block entry, where an indirect call to the middle of a block lands, to the word label
of the stepper. `live_of_reload` is the way back: a tracked run that reloaded the guest registers stands between slots.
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

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The shared mid-block entry: the word's address and the slot out of the frame, mode 1, no refund. -/
def midEntryItems (core : UInt32) : List Item :=
  [.ins (mov64rm rax rsp frameOffWin0Spill), .ins (mov64rm rdx rsp frameOffWin1Spill), .ins (Trjitt.Emit.X64Encoder.mov32ri rcx 1),
   .ins (Trjitt.Emit.X64Encoder.push64 rcx), .ins (alu32rr .xor rcx rcx), jm core]

section
variable {prof : Profile} {a : X64Abi} {img : ByteArray} {s0 s : State} {off : UInt32 → Nat} {n : Nat}
  {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias k0 kD : Nat} {R : Nat → UInt64} {rf cu : BitVec 64}

/-- From the stepper's label to its word label, for a run that holds the address of a word. -/
theorem enter_word {q : Nat} (z : RunIn prof a img (q + 56) s0) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    (hpool : off pool < img.size) {g : Gprs} {v0 sp : BitVec 64} {x pc : Nat}
    (h : CS a 0 (q + 56) true s0 k0 g (.w64 (.stk (q + 48)) (R 10).toBitVec :: .w64 (.ctx 0x78) sp :: frameG a q 1#64 v0) s)
    (A : AtCore a q g R x pc rf cu) :
    ExecReach prof s (fun s' => ∃ g', CS a 0 (q + 56) true s0 (off (lid n 26)) g'
        (.w64 (.ctx 0x78) sp :: (frameG a q 1#64 v0 ++ ctxRegs R)) s' ∧
      LoopRegs a (q + 8) g' pc 1#64 rf cu (a.codeBase.add (off pool + x)) ∧ g'.rdx = a.codeBase.add (off pool + x)) := by
  obtain ⟨hregs, h1, h2, h3, h4, h5⟩ := A
  have hS := C.spill
  have hE := C.entry
  rw [spill_split] at hS hE
  obtain ⟨hS1, hS2⟩ := itemsAt_append.mp hS
  unfold entryItems at hE
  unfold spillB at hS2
  obtain ⟨c15, c16, c17, c18, c19, c20, c21, -⟩ := hS2
  obtain ⟨d1, d2, d3, -⟩ := hE
  refine ExecReach.trans (spillA_run z hS1 hregs h1 h) fun s14 h14 => ?_
  have mp : Fact.w64 (.stk q) g.rax ∈ spillF a q R 1#64 v0 sp g.rax := List.mem_cons_self
  have mm : Fact.w64 (.stk (q + 8)) 1#64 ∈ spillF a q R 1#64 v0 sp g.rax :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
  have sub : ∀ f ∈ Fact.w64 (.ctx 0x78) sp :: (frameG a q 1#64 v0 ++ ctxRegs R), f ∈ spillF a q R 1#64 v0 sp g.rax := fun f hf =>
    List.mem_cons_of_mem _ hf
  generalize spillF a q R 1#64 v0 sp g.rax = F at h14 mp mm sub
  krun h14.mov64rr z rbx rax c15 => s15 h15
  krun h15.pop z rdi q _ mp rfl c16 => s16 h16
  krun h16.leaRax z (off pool) hpool c17 => s17 h17
  krun h17.addrr z rdi rax c18 => s18 h18
  krun h18.mov64rr z rsi rdx c19 => s19 h19
  krun h19.mov64rr z r9 rcx c20 => s20 h20
  krun h20.load z r8 rsp 0 (.stk (q + 8)) 1#64 mm (eas 0) c21 => s21 h21
  have h21' := h21.cast (k' := k0 + itemsLen (spillA ++ spillB pool))
    (by rw [itemsLen_append]; generalize itemsLen spillA = A; unfold spillB; klen) rfl fun _ hf => hf
  krun h21'.mov64rr z rdx rdi d1 => s22 h22
  have f : ∀ g' : Gprs, g'.get r8 = 1#64 → FlagInsn prof (alu64ri32 .cmp r8 1) g' .e true := fun g' hg => flag_mode_e (prof := prof) hg
  kruns ExecReach.of_steps (h22.testT z (f _ rfl) (C.inside 26 (by decide) (by decide)) ⟨d2, d3, trivial⟩) => s23 h23
  have ew : g.rax + a.codeBase.add (off pool) = a.codeBase.add (off pool + x) := by
    rw [h2, BitVec.add_comm (BitVec.ofNat 64 x)]
    exact addr_add_add _ _ _
  exact ExecReach.refl ⟨_, h23.cast rfl rfl sub, ⟨rfl, rfl, h3, rfl, h4, h5, ew⟩, ew⟩

end

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State}

/-- The word of the frame a mid-block run keeps under its mode. -/
abbrev wordAt (a : X64Abi) (s : State) (q : Nat) : BitVec 64 := load64 s.proc.mm.mem (a.stackBase.add (q + 16))

/-- **An indirect call into the middle of a block, up to its first word.** -/
theorem enter_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {HL : HostLayout} {q x : Nat}
    {st : PackedIrState} (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st s) (hb : X64Boundary s st 0) {k : Nat}
    (hrip : s.cpu.rip = a.codeBase.add k) (hc : ItemsAt img off k (midEntryItems core))
    (hx : load64 s.proc.mm.mem (a.stackBase.add (q + 32)) = BitVec.ofNat 64 x)
    (hpc : load64 s.proc.mm.mem (a.stackBase.add (q + 40)) = BitVec.ofNat 64 st.vm.pc) :
    ExecReach arch.profile s (fun s' => Cold ver cfg arch.profile a img (q + 16) (frameG a q 1#64 (wordAt a s q)) s HL st.vm.mem
      (regOf st.vm) st.vm.pc 1#64 0#64 st.vm.cu.toBitVec (a.codeBase.add (off pool + x)) (off (lid n 26)) s' ∧
      s'.cpu.gpr.rdx = a.codeBase.add (off pool + x)) := by
  obtain ⟨kD, C⟩ := I.at_
  have P := S.place
  have htop := P.top
  have z : RunIn arch.profile a img (q + 56) s := P.runIn S.env
  have hheld : Held a s.proc.mm.mem (.w64 (.stk (q + 32)) (BitVec.ofNat 64 x) :: .w64 (.stk (q + 40)) (BitVec.ofNat 64 st.vm.pc) ::
      .w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
        [.w64 (.stk (q + 16)) (wordAt a s q), .w64 (.stk (q + 24)) a.ctx]) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨show q + 32 + 8 ≤ a.stackDepth + 8 by omega, hx⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨show q + 40 + 8 ≤ a.stackDepth + 8 by omega, hpc⟩
    exact S.held f hf
  have h0 := CS.start (lo := 0) (c := true) z hrip hheld
  unfold midEntryItems at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hc
  have hrsp : s.cpu.gpr.rsp = a.stackBase.add (q + 16) := S.rsp
  have ent : ExecReach arch.profile s (fun s2 => ∃ g', CS a 0 (q + 56) true s (off core) g'
      (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) :: frameG a q 1#64 (wordAt a s q)) s2 ∧
      AtCore a q g' (regOf st.vm) x st.vm.pc 0#64 st.vm.cu.toBitVec) := by
    krun h0.load z rax rsp frameOffWin0Spill (.stk (q + 32)) _ List.mem_cons_self
      (by rw [show s.cpu.gpr.get rsp = _ from hrsp]; exact addr_add_add _ _ _) c1 => s1 h1
    krun h1.load z rdx rsp frameOffWin1Spill (.stk (q + 40)) _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (by show s.cpu.gpr.rsp + _ = _; rw [hrsp]; exact addr_add_add _ _ _) c2 => s2 h2
    krun h2.mov32ri z rcx 1 c3 => s3 h3
    krun h3.push z rcx (q + 8) hrsp (Nat.zero_le _) (by omega) (by kclear) c4 => s4 h4
    krun h4.xorSelf z rcx c5 => s5 h5
    krun h5.jmp z (off core) I.coreIn c6 => s6 h6
    refine ExecReach.refl ⟨_, h6.cast rfl rfl fun f hf => ?_,
      ⟨hostRegs_same (boundary_regs hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩⟩
    · unfold frameG at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> kmem
    · have := hb.2
      show s.cpu.gpr.r15 = _
      rw [show s.cpu.gpr.r15 = _ from this]; simp
  refine ExecReach.trans ent fun s2 h2 => ?_
  obtain ⟨g', h2, A⟩ := h2
  refine (enter_word z C I.poolIn h2 A).mono fun s3 h3 => ?_
  obtain ⟨g3, h3, L, e3⟩ := h3
  exact ⟨Cold.enter P S.env S.inv.codeR S.inv.df S.mem h3 L fun _ hf => hf, by rw [h3.gpr]; exact e3⟩

/-- What the words of a mid-block run leave alone in the guest. -/
structure Kept (st st' : PackedIrState) : Prop where
  size   : st'.vm.regs.size = st.vm.regs.size
  frames : st'.vm.frames = st.vm.frames
  layout : ExtMemLayoutEq st.vm.mem st'.vm.mem

theorem Kept.refl (st : PackedIrState) : Kept st st := ⟨rfl, rfl, extMemLayoutEq_refl _⟩

theorem Kept.trans {s t u : PackedIrState} (h1 : Kept s t) (h2 : Kept t u) : Kept s u :=
  ⟨h2.size.trans h1.size, h2.frames.trans h1.frames, extMemLayoutEq_trans h1.layout h2.layout⟩

/-- **From a tracked run that has the guest registers back, to the state between slots.** `s1` is the stepper's state the run started
    in; `F` still knows the frame. -/
theorem live_of_reload (hwf : AbiWf a) {HL HL' : HostLayout} {q K : Nat} {st st' : PackedIrState}
    (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st s) (hsz : 11 ≤ st.vm.regs.size) (hk : Kept st st')
    (hflat : HL'.flatPtr = HL.flatPtr) {G : List Fact} {R : Nat → UInt64} {pc kk : Nat} {md rf cu rd : BitVec 64} {rest : Nat}
    {s1 t : State} (h : Cold ver cfg arch.profile a img (q + 16) G s HL' st'.vm.mem R pc md rf cu rd kk s1) {g : Gprs} {F : List Fact}
    (hc : CS a 0 (q + 56) true s1 K g F t) (hrsp : g.rsp = a.stackBase.add (q + 16)) (hrbp : g.rbp = topOf (HL'.flatPtr .stack) bias (regOf st'.vm 10))
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = (regOf st'.vm i.val).toBitVec) (h15 : g.r15 = st'.vm.cu.toBitVec - BitVec.ofNat 64 rest)
    (f16 : Fact.w64 (.stk (q + 16)) (wordAt a s q) ∈ F) (f24 : Fact.w64 (.stk (q + 24)) a.ctx ∈ F)
    (f48 : Fact.w64 (.stk (q + 48)) (regOf st'.vm 10).toBitVec ∈ F) :
    Live arch.profile a img ver cfg vmE bias ret thunk K st' rest t := by
  have P := S.place
  have htop := P.top
  have z := P.runIn h.env
  have hw := hc.wrote
  have he := hc.env z
  have hg := hc.gpr
  have hM := h.mem.of_wrote P h.env hw
  have hI := S.inv
  have hHF : HL'.flatPtr = (a.site vmE bias ret thunk).arena.regionPtr := hflat.trans hI.flat
  have hst := hwf.stack_lt
  have hrs : s.cpu.gpr.get rsp = a.stackBase.add (q + 16) := S.rsp
  have w : ∀ d, (a.stackBase.add (q + 16)).add d = a.stackBase.add (q + 16 + d) := fun d => addr_add_add _ _ _
  have hdD := hwf.stackRoom
  have fact : ∀ {o : Nat} {v : BitVec 64}, Fact.w64 (.stk o) v ∈ F → load64 t.proc.mm.mem (a.stackBase.add o) = v :=
    fun hf => (hc.held _ hf).2
  have s8 : load64 s.proc.mm.mem (a.stackBase.add (q + 24)) = a.ctx := (S.held (.w64 (.stk (q + 24)) a.ctx) (by kmem)).2
  have hMI : MemInv ver cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE bias ret thunk) (entryTop a) st' t := by
    refine hI.reframe (by rw [hg]; exact hrsp.trans hrs.symm) ?_ he.ac (hc.df.trans h.df) he.shstk (envOk_of_hostEnv hwf he) hk.frames
      ?_ ?_ ?_ ?_ (hw.perm h.codeR) (fun rid => (extLayout_flat hk.layout rid).2) hHF hM.serv hM.mapped hM.tables hM.tramp
    · rw [hg]
      show g.rbp = _
      rw [hrbp, hHF]; rfl
    · rw [hrs]; exact fact f16
    · rw [hrs, w]; exact (fact f24).trans s8.symm
    · rw [hrs, w]; exact fact f48
    · intro x h1 h2 h3
      rw [hrs, addr_add_toNat _ _ (by omega)] at h1
      have h2' : x.toNat < a.stackBase.toNat + (a.stackDepth - 264) + 272 := h2
      refine (hw.frame.read x fun hz => ?_).trans (h.keep x (by omega) (by omega) h3)
      have hcs := hwf.ctx_stack_nat
      unfold Zone at hz
      omega
  refine ⟨⟨⟨he.tf, by rw [hk.size]; exact hsz, fun i => ?_⟩, ?_⟩, ⟨hc.rip, he.loaded⟩, HL', hMI⟩
  · rw [hg, regOf_num st'.vm (by omega)]; exact hregs i
  · rw [hg]; exact h15

end

#trjitt_verify_axioms enter_mid
#trjitt_verify_axioms live_of_reload

end Trjitt.Backend.X64ColdSim
