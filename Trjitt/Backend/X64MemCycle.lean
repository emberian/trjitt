import Trjitt.Backend.X64MemFront
import Trjitt.Backend.X64SyscallFar
import Trjitt.Backend.X64WinTableWords

/-!
# A memory call without the host, between slots

`probeEntry_of_arrival`: the trampoline's entry is one the lookup can start from.
`served_done`: after an answer the program is between slots again, at the call's return address,
in the guest state of the handler and with every guest region where it was.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64MemFill (InBuf)
open Trjitt.Backend.X64MemRoutine
open Trjitt.SvmSyscalls (SyscallCfg solanaBuiltinSyscallHandler solanaBuiltin_invariants)

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {sys : SyscallHandler} {HL : HostLayout} {s0 sT s : State} {kS kR q n : Nat} {hash : UInt32}

/-- The routine's first instruction: the return address pushed, hash and pc in `rax` and `rcx`, the
    block's debit refunded, and everything but `rdx` as at the call site. -/
structure Arrived (a : X64Abi) (hash : UInt32) (st : PackedIrState) (q k kR : Nat) (s0 sT : State) : Prop where
  cs   : ∃ g, CS a q (q + 24) true s0 k g (.w64 (.stk (q + 16)) (a.codeBase.add kR) ::
    callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase) sT
  keep : Keep [rax, rcx, rdx, rsp, r15] s0.cpu.gpr sT.cpu.gpr
  rax  : sT.cpu.gpr.get rax = hash.toBitVec.setWidth 64
  cu   : sT.cpu.gpr.get r15 = (syscallVm st).cu.toBitVec
  rsp  : sT.cpu.gpr.get rsp = a.stackBase.add (q + 16)

/-- What the call site leaves of host memory. -/
theorem Arrived.wrote (h : Arrived a hash st q n kR s0 sT) : Wrote (Zone a q (q + 24) true) s0 sT := h.cs.choose_spec.wrote

theorem mapped_wrote {t : State} {lo hi : Nat} {m : GuestMem} (hwf : AbiWf a) (hhi : hi ≤ a.stackDepth + 8) (henv : HostEnv arch.profile a img s0)
    (hw : Wrote (Zone a lo hi true) s0 t) (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL m s0) :
    GuestMapped ver arch.profile.feat (oracleEnv a) HL m t := by
  refine hgm.frame (envOk_of_hostEnv hwf henv) hw.pkru hw.frame.check fun x hx => hw.frame.read x fun hz => ?_
  obtain ⟨n1, n2, n3⟩ := X64HostOracle.mappedBytes_not_scratch hgm (envOk_of_hostEnv hwf henv) hx
  have n1' : ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x68) := n1
  have n2' : ¬ (a.ctx.toNat + 0xF8 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x108) := n2
  have n3' : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) := n3
  unfold Zone at hz
  omega

theorem probeEntry_of_arrival (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hkR : kR < img.size)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st n s0) (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) {k : Nat} (A : Arrived a hash st q k kR s0 sT) :
    ProbeEntry ver cfg arch.profile.feat (oracleEnv a) HL st.vm.mem sT (q + 16) (a.stackDepth - 264) := by
  obtain ⟨P, hsp', hp1, hp2, -⟩ := h.sp hwf hroom
  have hst := hwf.stack_lt
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
  have hP : P = q + 24 := by
    have := congrArg BitVec.toNat (hsp'.symm.trans hsp)
    have h1 : P < 2 ^ 64 := by omega
    by_cases hq : q + 24 ≤ a.stackDepth + 8
    · rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at this; omega
    · exfalso
      obtain ⟨g, c⟩ := A.cs
      have := (c.held (.w64 (.stk (q + 16)) (a.codeBase.add kR)) (by kmem)).1
      exact hq (by show q + 24 ≤ a.stackDepth + 8; exact this)
  subst hP
  have henv := h.env himg
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hw := A.wrote
  obtain ⟨g, c⟩ := A.cs
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s0 := h.rel.2
  have fact : ∀ f ∈ (Fact.w64 (.stk (q + 16)) (a.codeBase.add kR) :: callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
      (st.vm.getReg 10).toBitVec a.frameBase), f.Holds a sT.proc.mm.mem := fun f hf => (c.held f hf).2
  unfold callerHeader at fact
  have he := c.env z
  have hgT := mapped_wrote hwf (by omega) henv hw hgm
  have htab : WinTables a ver cfg st.vm sT.proc.mm.mem := by
    have h0 : WinTables a ver cfg st.vm s0.proc.mm.mem := by
      obtain ⟨g1, _, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hi.gmem
      refine winTables_congr h.tables ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun rid => ?_) (Or.inr h.rodata)
      cases rid with
      | rodata => exact ⟨g1, fun hn => absurd rfl hn⟩
      | stack => exact ⟨g4, fun _ => g5⟩
      | heap => exact ⟨g7, fun _ => g8⟩
      | input => exact ⟨g10, fun _ => g11⟩
    have tz : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 sT.proc.mm.mem (a.frameBase.add o) = load64 s0.proc.mm.mem (a.frameBase.add o) := by
      intro o h5 h6
      have e : a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) := addr_add_add _ _ _
      rw [e]
      exact zone_stack hwf hw (by omega) (by omega)
    exact ⟨fun tag ht => by rw [tz _ (by omega) (by omega), tz _ (by omega) (by omega)]; exact h0.ro tag ht,
      fun tag ht => by rw [tz _ (by omega) (by omega), tz _ (by omega) (by omega)]; exact h0.wr tag ht⟩
  exact {
    tf := he.tf, ac := he.ac, df := c.df.trans h.df, shstk := he.shstk
    rsp := A.rsp
    room := by omega
    below := by omega
    topIn := by show a.stackDepth - 264 + 272 ≤ a.stackDepth + 8; omega
    ctx := fact (.w64 (.stk (q + 24 + 8)) a.ctx) (by kmem)
    entry := fact (.w64 (.stk (q + 24 + 48)) a.frameBase) (by kmem)
    ret := by
      rw [show rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 16)) = a.codeBase.add kR from fact (.w64 (.stk (q + 16)) (a.codeBase.add kR)) (by kmem)]
      exact code_canon z hkR
    env_ok := envOk_of_hostEnv hwf he
    mapped := hgT
    tables := fun j hj => by
      rw [show X64Adequacy.tblWords ver cfg (fun k => (oracleEnv a).field64 sT.proc.mm.mem (8 * k)) j = _ from
        congrFun (X64MemBetween.tblWords_of_mapped (cfg := cfg) hHL hgT) j]
      exact X64MemBetween.tbl_of_winTables hwf htab j hj }

theorem kept_reg : ∀ i : Fin 10, i.val ≠ 0 → hostReg i ∉ [rax, rcx, rdx, rbx, rsp, r15] := by decide
theorem kept_no : ∀ i : Fin 10, i.val ≠ 0 → i.val.toUInt8 ≠ (0 : Sbpf.Reg) := by decide

/-- Everything an answered call wrote, from the call site on: the call's own places, the buffer, and the guess
    table that a region lookup learns into. -/
def CallW (a : X64Abi) (q : Nat) (D : Addr) (n : Nat) (x : Addr) : Prop :=
  Zone a 0 (q + 24) true x ∨ InBuf D n x ∨ (a.ctx.toNat + 0x118 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918)

theorem served_done {c : SyscallCfg} {refund : Nat} (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0) (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hP : q + 24 + 264 ≤ a.stackDepth) {k : Nat} (A : Arrived a hash st q k kR s0 sT)
    (hsys : sys hash (syscallVm st) = solanaBuiltinSyscallHandler c hash (syscallVm st))
    (S : Served arch.profile ver (oracleEnv a) HL c hash (syscallVm st) sT (q + 16) s) :
    SyscallDone arch a img ver cfg bias ret thunk HL st kR (sys hash (syscallVm st)) s0 s (.of st.vm) := by
  obtain ⟨-, m', sC, D, nD, va, hH, hm', hEC, hmC, wD, frC, hpk, g', mem, vec, cf, zf, is, fr, hv, kg, sp', b0, cu'⟩ := S
  have hinv := solanaBuiltin_invariants _ _ _ _ hH
  rw [hH] at hsys
  rw [hsys]
  obtain ⟨k1, -, k3, k4, k5⟩ := hkeeps.cont (vm := syscallVm st) h.rel.1.1.2.1 hsys
  have hst := hwf.stack_lt
  have hct := hwf.ctx_lt
  have hcs := hwf.ctx_stack_nat
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have henv := h.env himg
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hw1 := A.wrote
  obtain ⟨gA, cA⟩ := A.cs
  have hret : rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 16)) = a.codeBase.add kR := (cA.held (.w64 (.stk (q + 16)) (a.codeBase.add kR)) (by kmem)).2
  rw [hret] at is
  obtain ⟨w, o, lD, -⟩ := lies_of_winPtr wD hmC
  have hsep := hmC.owned_sep _ (owns_of_valid lD.valid)
  have offStk : ∀ x : Addr, a.stackBase.toNat ≤ x.toNat → x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ InBuf D nD x := fun x h1 h2 => by
    have := lD.off hmC (sp := a.stackSpan) hEC.stack_canon hsep.2.1 (q := x.toNat - a.stackBase.toNat) (by show _ < a.stackDepth + 8; omega)
    rwa [show Addr.add a.stackSpan.base (x.toNat - a.stackBase.toNat) = x from BitVec.eq_of_toNat_eq (by
      show (a.stackBase.add _).toNat = _; rw [addr_add_toNat _ _ (by omega)]; omega)] at this
  -- the frame of the whole call
  have F : MemFrame (CallW a q D nD) s0.proc.mm.mem s.proc.mm.mem := by
    rw [is.mem]
    refine (hw1.frame.mono fun x hx => ?_).trans ((frC.mono fun x hx => ?_).trans (fr.mono fun x hx => .inr (.inl hx)))
    · left; exact hx.imp (fun h => ⟨by omega, h.2⟩) id
    · unfold FastW StackBelow at hx
      have hx' : (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (q + 16)) ∨ (a.ctx.toNat + 0x118 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918) := hx
      exact hx'.imp (fun h => .inl ⟨by omega, by omega⟩) .inr
  have hpk' : s.cpu.pkru = s0.cpu.pkru := is.pkru.trans hw1.pkru
  have wr : Wrote (CallW a q D nD) s0 s := ⟨hpk', F⟩
  have above : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat → x.toNat < a.stackBase.toNat + (a.stackDepth + 8) →
      s.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := fun x h1 h2 => F.read x (by
    have hcs := hwf.ctx_stack_nat
    rintro (hz | hz | hz)
    · unfold Zone at hz; omega
    · exact offStk x (by omega) h2 hz
    · omega)
  have codeOff : ∀ i, i < img.size → ¬ CallW a q D nD (a.codeBase.add i) := fun i hi => by
    rintro (hz | hz | hz)
    · exact zone_outside_code z hi hz
    · exact lD.off hmC (sp := a.codeSpan) hEC.code_canon hsep.2.2 (by show i < a.codeLen; omega) hz
    · have hn : (a.codeBase.add i).toNat = a.codeBase.toNat + i :=
        span_add_toNat (sp := a.codeSpan) hwf.codeCanon (show i ≤ a.codeLen by omega)
      have hd := hwf.ctx_code
      unfold HostSpan.disjoint at hd
      dsimp only [X64Abi.codeSpan, X64Abi.ctxSpan] at hd
      rw [hn] at hz
      omega
  have hCtx : ∀ d, 0x68 ≤ d → d + 8 ≤ 0xF8 ∨ (0x108 ≤ d ∧ d + 8 ≤ 0x118) → load64 s.proc.mm.mem (a.ctx.add d) = load64 s0.proc.mm.mem (a.ctx.add d) := fun d h1 h2 => by
    refine wr.load64 fun i hi hx => ?_
    have e : ((a.ctx.add d).add i).toNat = a.ctx.toNat + (d + i) := by rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · unfold Zone at hx; rw [e] at hx; omega
    · refine lD.off hmC (sp := a.ctxSpan) hEC.ctx_canon hsep.1 (q := d + i) (by show _ < 0x918; omega) ?_
      rw [show Addr.add a.ctxSpan.base (d + i) = (a.ctx.add d).add i from (addr_add_add _ _ _).symm]; exact hx
    · rw [e] at hx; omega
  have hT : (oracleEnv a).tramp s.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem := hCtx 0xB0 (by omega) (by omega)
  have hE : HostEnv arch.profile a img s :=
    { imgFits := himg
      loaded := fun i hi => by
        obtain ⟨h1, h2, h3⟩ := henv.loaded i hi
        exact ⟨h1, by rw [hpk', F.check]; exact h2, by rw [F.read _ (codeOff i hi)]; exact h3⟩
      noAlias := F.noalias
      ctxR := wr.perm henv.ctxR, ctxW := wr.perm henv.ctxW, stackR := wr.perm henv.stackR, stackW := wr.perm henv.stackW
      tf := is.tf, ac := is.ac, shstk := is.shstk }
  have hdf : s.cpu.rflags.df = s0.cpu.rflags.df := is.df.trans cA.df
  -- registers
  have gr : ∀ r : X64Reg, r ∉ [rax, rcx, rdx, rbx, rsp, r15] → s.cpu.gpr.get r = s0.cpu.gpr.get r := fun r hr => by
    rw [is.gpr]
    refine (kg r hr).trans (A.keep r ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr ⊢
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s0 := h.rel.2
  -- sizes
  obtain ⟨⟨v1, z1, w1, v2, z2, w2, v3, z3, w3, v4, z4, w4⟩, -⟩ := hinv
  have hsz : ∀ rid, (getRegion m' rid).data.size = (getRegion st.vm.mem rid).data.size := fun rid => by
    cases rid <;> first | exact z1.symm | exact z2.symm | exact z3.symm | exact z4.symm
  have hext : m'.extRegions.size = st.vm.mem.extRegions.size := by
    have e1 : load64 s.proc.mm.mem (a.ctx.add 0x110) = BitVec.ofNat 64 m'.extRegions.size := hm'.ext_count
    have e2 : load64 s0.proc.mm.mem (a.ctx.add 0x110) = BitVec.ofNat 64 st.vm.mem.extRegions.size := hgm.ext_count
    rw [hCtx 0x110 (by omega) (by omega), e2] at e1
    have b1 := hm'.owned_canon _ .table
    have b2 := hgm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at b1 b2
    dsimp only at b1 b2
    have := congrArg BitVec.toNat e1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  have hfar : FarSide arch a img ver HL (answer (syscallVm st) m') q s0 s :=
    { env := hE
      mapped := hm'
      keep := fun x h1 h2 _ => above x h1 h2
      codeR := wr.perm h.codeR
      df := hdf
      tramp := ⟨by rw [hT]; exact htr.ne, by rw [hT]; exact htr.canon, by rw [hT]; exact htr.out⟩
      serve := fun hs => hs.frame hpk' F.check (fun _ => rfl) rfl }
  have hspS : s.cpu.gpr.get rsp = a.stackBase.add (q + 24) := by rw [is.gpr]; exact sp'
  refine ⟨rfl, HL, between_of_farSide hwf hroom h hsp hP hfar (fun x h1 h2 _ => above x h1 h2) hHL.2.1 ⟨k1, k3, k4⟩ is.rip ?_ ?_ ?_ hspS h.df ?_,
    movedAbi_wf hwf hm', placed_of_mapped hwf hm', hm', fun hs => hs.frame hpk' F.check hsz hext, hHL.2.1, hfar.tramp, fun d hd => ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ =>
      show s.cpu.gpr.get rbx = _
      rw [is.gpr, b0]
      show (0 : BitVec 64) = ((answer (syscallVm st) m').getReg 0).toBitVec
      unfold answer
      rw [vmState_getReg_setReg_self _ _ _ (by have := h.rel.1.1.2.1; unfold RegsWf at this; show (0 : Nat) < st.vm.regs.size; omega)]
      rfl
    | ⟨j + 1, hj⟩ =>
      have e1 : s.cpu.gpr.get (hostReg ⟨j + 1, hj⟩) = s0.cpu.gpr.get (hostReg ⟨j + 1, hj⟩) := by
        exact gr _ (kept_reg _ (by simp))
      rw [e1, h.rel.1.1.2.2 ⟨j + 1, hj⟩]
      unfold answer
      rw [vmState_getReg_setReg_ne _ _ _ _ (kept_no ⟨j + 1, hj⟩ (by simp))]
      rfl
  · show s.cpu.gpr.get r15 = _
    rw [is.gpr, cu', A.cu]; rfl
  · show s.cpu.gpr.get rbp = _
    rw [gr rbp (by decide)]
    have ht := hi.top
    unfold x64HostFrameTop at ht
    rw [show s0.cpu.gpr.get rbp = _ from ht, stackOff_eq, hHL.2.1]
    exact congrArg (· - BitVec.ofNat 64 bias) (BitVec.add_comm _ _)
  · -- the window tables
    have tz : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 s.proc.mm.mem (a.frameBase.add o) = load64 s0.proc.mm.mem (a.frameBase.add o) := fun o h5 h6 => by
      refine load64_congr fun i hi' => above _ ?_ ?_ <;> (rw [show a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) from addr_add_add _ _ _, addr_add_add, addr_add_toNat _ _ (by omega)]; omega)
    have h1 : WinTables a ver cfg vmE s.proc.mm.mem := ⟨fun tag ht => by rw [tz _ (by omega) (by omega), tz _ (by omega) (by omega)]; exact h.tables.ro tag ht,
      fun tag ht => by rw [tz _ (by omega) (by omega), tz _ (by omega) (by omega)]; exact h.tables.wr tag ht⟩
    obtain ⟨g1, _, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hi.gmem
    refine winTables_congr h1 ⟨rfl, rfl⟩ hHL (fun rid => ?_) (Or.inr (k5.trans h.rodata))
    cases rid with
    | rodata => exact ⟨z4.symm.trans g1, fun hn => absurd rfl hn⟩
    | stack => exact ⟨z1.symm.trans g4, fun _ => w1.symm.trans g5⟩
    | heap => exact ⟨z3.symm.trans g7, fun _ => w3.symm.trans g8⟩
    | input => exact ⟨z2.symm.trans g10, fun _ => w2.symm.trans g11⟩
  · rw [hspS, hsp]
    refine load64_congr fun i hi' => above _ ?_ ?_ <;> (rw [addr_add_add, addr_add_add, addr_add_toNat _ _ (by omega)]; omega)

end

#trjitt_verify_axioms probeEntry_of_arrival
#trjitt_verify_axioms served_done

end Trjitt.Backend.X64OpSimCall
